Require Import Stdlib.ZArith.ZArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Math.OrderTheory.
Require Import PnV.Math.DomainTheory.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.IntegerFol.

Import IntegerFol.
Import FolHilbert.
Import ListNotations.

Module SmallLang.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Definition state : Type :=
  ivar -> Z.

Definition update : ivar -> Z -> state -> state :=
  @upd_env L_Z Z_structure.

Corollary update_same (z : ivar) (n : Z) (rho : state)
  : update z n rho z = n.
Proof.
  unfold update, upd_env. destruct (B.decide (z = z)); congruence.
Qed.

Corollary update_other (z : ivar) (n : Z) (rho : state) (x : ivar)
  (NE : x ≠ z)
  : update z n rho x = rho x.
Proof.
  unfold update, upd_env. destruct (B.decide (x = z)); congruence.
Qed.

Inductive aexp : Set :=
  | AAdd (e : aexp) (e' : aexp)
  | ASub (e : aexp) (e' : aexp)
  | AMul (e : aexp) (e' : aexp)
  | ALit (n : Z)
  | AVar (x : ivar).

Variant bexp : Set :=
  | BLt (e : aexp) (e' : aexp)
  | BLe (e : aexp) (e' : aexp)
  | BEq (e : aexp) (e' : aexp)
  | BGe (e : aexp) (e' : aexp)
  | BGt (e : aexp) (e' : aexp).

Inductive cmd : Set :=
  | CSeq (C : cmd) (C' : cmd)
  | CAssign (x : ivar) (e : aexp)
  | CIf (b : bexp) (C : cmd) (C' : cmd)
  | CWhile (b : bexp) (C : cmd)
  | CSkip.

Definition aeval (rho : state) : aexp -> Z :=
  fix go (e : aexp) {struct e} : Z :=
    match e with
    | AAdd e1 e2 => (go e1 + go e2)%Z
    | ASub e1 e2 => (go e1 - go e2)%Z
    | AMul e1 e2 => (go e1 * go e2)%Z
    | ALit n => n
    | AVar x => rho x
    end.

Definition beval (rho : state) (b : bexp) : Prop :=
  match b with
  | BLt e e' => (aeval rho e < aeval rho e')%Z
  | BLe e e' => (aeval rho e <= aeval rho e')%Z
  | BEq e e' => aeval rho e = aeval rho e'
  | BGe e e' => (aeval rho e' <= aeval rho e)%Z
  | BGt e e' => (aeval rho e' < aeval rho e)%Z
  end.

Definition beval_dec (rho : state) (b : bexp)
  : {beval rho b} + {~ beval rho b}.
Proof.
  destruct b; simpl; auto using Z_lt_dec, Z_le_dec, Z.eq_dec.
Defined.

Fixpoint tr_aexp (e : aexp) {struct e} : trm L_Z :=
  match e with
  | AAdd e1 e2 => ZAdd (tr_aexp e1) (tr_aexp e2)
  | ASub e1 e2 => ZSub (tr_aexp e1) (tr_aexp e2)
  | AMul e1 e2 => ZMul (tr_aexp e1) (tr_aexp e2)
  | ALit n => ZLit n
  | AVar x => Var_trm x
  end.

Definition tr_bexp (b : bexp) : frm L_Z :=
  match b with
  | BLt e e' => ZLt (tr_aexp e) (tr_aexp e')
  | BLe e e' => ZLe (tr_aexp e) (tr_aexp e')
  | BEq e e' => Eqn_frm (tr_aexp e) (tr_aexp e')
  | BGe e e' => ZLe (tr_aexp e') (tr_aexp e)
  | BGt e e' => ZLt (tr_aexp e') (tr_aexp e)
  end.

Corollary interpret_tr_aexp (rho : state) (e : aexp)
  : interpret_trm Z_structure rho (tr_aexp e) = aeval rho e.
Proof.
  induction e; simpl; try reflexivity; unfold Z_fun; simpl; now rewrite IHe1, IHe2.
Qed.

Corollary holds_tr_bexp (rho : state) (b : bexp)
  : holds rho (tr_bexp b) <-> beval rho b.
Proof.
  destruct b; unfold holds, satisfies_frm; simpl; unfold Z_rel; simpl; now rewrite !interpret_tr_aexp.
Qed.

Fixpoint read_trm (t : trm L_Z) {struct t} : aexp :=
  match t with
  | Var_trm x => AVar x
  | Con_trm c => ALit c
  | Fun_trm f ts =>
    let es := read_trms ts in
    let op := match f with add_sym => AAdd | sub_sym => ASub | mul_sym => AMul end in
    op (V.head es) (V.head (V.tail es))
  end
with read_trms {n : nat} (ts : trms L_Z n) {struct ts} : Vector.t aexp n :=
  match ts with
  | O_trms => VNil
  | S_trms n' t ts' => VCons n' (read_trm t) (read_trms ts')
  end.

Corollary _read_binary (es : Vector.t aexp 2)
  : binary_trms (tr_aexp (V.head es)) (tr_aexp (V.head (V.tail es))) = vec_to_trms (V.map tr_aexp es).
Proof.
  revert es. introVCons e es. revert es. introVCons e' es'. revert es'. introVNil. reflexivity.
Qed.

Lemma tr_read_trm (t : trm L_Z)
  : tr_aexp (read_trm t) = t
with tr_read_trms (n : nat) (ts : trms L_Z n)
  : vec_to_trms (V.map tr_aexp (read_trms ts)) = ts.
Proof.
  - destruct t as [x | f ts | c]; try reflexivity.
    destruct f; simpl; unfold ZAdd, ZSub, ZMul; now rewrite _read_binary, tr_read_trms.
  - induction ts as [ | n t ts IH]; simpl; [reflexivity | ]. now rewrite tr_read_trm, IH.
Qed.

Corollary read_tr_aexp (e : aexp)
  : read_trm (tr_aexp e) = e.
Proof.
  induction e; simpl; congruence.
Qed.

Definition read_atom (phi : frm L_Z) : option bexp :=
  match phi with
  | Rel_frm R ts =>
    let es := read_trms ts in
    let cmp := match R with le_sym => BLe | lt_sym => BLt end in
    Some (cmp (V.head es) (V.head (V.tail es)))
  | Eqn_frm t t' => Some (BEq (read_trm t) (read_trm t'))
  | _ => None
  end.

Lemma tr_read_atom (phi : frm L_Z) (b : bexp)
  (READ : read_atom phi = Some b)
  : tr_bexp b = phi.
Proof.
  destruct phi as [R ts | t t' | | | ]; try discriminate.
  - destruct R; inv READ; simpl; unfold ZLe, ZLt; now rewrite _read_binary, tr_read_trms.
  - inv READ. simpl. now rewrite !tr_read_trm.
Qed.

Definition normalize_bexp (b : bexp) : bexp :=
  match b with
  | BGe e e' => BLe e' e
  | BGt e e' => BLt e' e
  | _ => b
  end.

Corollary read_tr_bexp (b : bexp)
  : read_atom (tr_bexp b) = Some (normalize_bexp b).
Proof.
  destruct b; simpl; now rewrite !read_tr_aexp.
Qed.

Lemma read_atom_total (phi : frm L_Z)
  (ATOMIC : is_atomic_frm phi = true)
  : exists b, read_atom phi = Some b /\ tr_bexp b = phi.
Proof.
  destruct (read_atom phi) as [b | ] eqn: READ.
  - exists b. split; [reflexivity | now apply tr_read_atom].
  - destruct phi; discriminate.
Qed.

Corollary holds_imp (rho : state) (phi : frm L_Z) (psi : frm L_Z)
  : holds rho (Imp_frm phi psi) <-> (holds rho phi -> holds rho psi).
Proof.
  reflexivity.
Qed.

Corollary holds_neg (rho : state) (phi : frm L_Z)
  : holds rho (Neg_frm phi) <-> ~ holds rho phi.
Proof.
  reflexivity.
Qed.

Lemma holds_con (rho : state) (phi : frm L_Z) (psi : frm L_Z)
  : holds rho (Con_frm phi psi) <-> (holds rho phi /\ holds rho psi).
Proof.
  change (~ (holds rho phi -> ~ holds rho psi) <-> (holds rho phi /\ holds rho psi)).
  split.
  - intros NEG. split; apply holds_stable; tauto.
  - tauto.
Qed.

Corollary holds_bot_false (rho : state)
  : holds rho (@Bot_frm L_Z) <-> False.
Proof.
  split; [ | contradiction]. intros H. apply H. intros d. reflexivity.
Qed.

Lemma holds_fresh_update (z : ivar) (n : Z) (rho : state) (phi : frm L_Z)
  (FRESH : ~ List.In z (fvs_frm phi))
  : holds (update z n rho) phi <-> holds rho phi.
Proof.
  rewrite fv_is_free_in_frm in FRESH.
  symmetry. apply not_free_no_effect_on_interpret_frm. now destruct (is_free_in_frm z phi).
Qed.

Corollary beval_fresh_update (z : ivar) (n : Z) (rho : state) (b : bexp)
  (FRESH : ~ List.In z (fvs_frm (tr_bexp b)))
  : beval (update z n rho) b <-> beval rho b.
Proof.
  rewrite <- !holds_tr_bexp. now apply holds_fresh_update.
Qed.

Definition assign_subst (x : ivar) (e : aexp) : frm L_Z -> frm L_Z :=
  subst_frm (one_subst x (tr_aexp e)).

Lemma holds_assign_subst (rho : state) (x : ivar) (e : aexp) (phi : frm L_Z)
  : holds rho (assign_subst x e phi) <-> holds (update x (aeval rho e) rho) phi.
Proof.
  unfold holds, satisfies_frm, assign_subst. rewrite <- substitution_lemma_frm.
  apply interpret_frm_ext. intros y _. unfold update, upd_env, compose, one_subst, cons_subst.
  destruct (B.decide (y = x)); [apply interpret_tr_aexp | reflexivity].
Qed.

Lemma ground_eval (rho : state) (e : aexp)
  : FolTheory.ofTheory T_Z ⊢ Eqn_frm (subst_trm (ZLit_subst rho) (tr_aexp e)) (ZLit (aeval rho e)).
Proof.
  rewrite T_Z_proves_iff. intros rho'. change (interpret_trm Z_structure rho' (subst_trm (ZLit_subst rho) (tr_aexp e)) = aeval rho e).
  rewrite <- substitution_lemma_trm. apply interpret_tr_aexp.
Qed.

Lemma ground_assign_iff (rho : state) (x : ivar) (e : aexp) (phi : frm L_Z)
  : FolTheory.ofTheory T_Z ⊢ Iff_frm (proj1_sig (Z_sentence_at rho (assign_subst x e phi))) (proj1_sig (Z_sentence_at (update x (aeval rho e) rho) phi)).
Proof.
  rewrite T_Z_proves_iff. intros rho'. unfold Iff_frm. rewrite holds_con, !holds_imp.
  unfold Z_sentence_at. simpl. rewrite !satisfies_ZLit_subst, holds_assign_subst. tauto.
Qed.

Inductive exec : cmd -> state -> state -> Prop :=
  | exec_seq (C : cmd) (C' : cmd) (rho : state) (sigma : state) (rho' : state)
    (FIRST : exec C rho sigma)
    (SECOND : exec C' sigma rho')
    : exec (CSeq C C') rho rho'
  | exec_assign (x : ivar) (e : aexp) (rho : state)
    : exec (CAssign x e) rho (update x (aeval rho e) rho)
  | exec_if_true (b : bexp) (C : cmd) (C' : cmd) (rho : state) (rho' : state)
    (GUARD : beval rho b)
    (RUN : exec C rho rho')
    : exec (CIf b C C') rho rho'
  | exec_if_false (b : bexp) (C : cmd) (C' : cmd) (rho : state) (rho' : state)
    (GUARD : ~ beval rho b)
    (RUN : exec C' rho rho')
    : exec (CIf b C C') rho rho'
  | exec_while_true (b : bexp) (C : cmd) (rho : state) (sigma : state) (rho' : state)
    (GUARD : beval rho b)
    (BODY : exec C rho sigma)
    (REST : exec (CWhile b C) sigma rho')
    : exec (CWhile b C) rho rho'
  | exec_while_false (b : bexp) (C : cmd) (rho : state)
    (GUARD : ~ beval rho b)
    : exec (CWhile b C) rho rho
  | exec_skip (rho : state)
    : exec CSkip rho rho.

Fixpoint vars (C : cmd) {struct C} : list ivar :=
  match C with
  | CSeq C1 C2 => vars C1 ++ vars C2
  | CAssign x e => x :: fvs_trm (tr_aexp e)
  | CIf b C1 C2 => fvs_frm (tr_bexp b) ++ vars C1 ++ vars C2
  | CWhile b C1 => fvs_frm (tr_bexp b) ++ vars C1
  | CSkip => []
  end.

Fixpoint writes (C : cmd) {struct C} : list ivar :=
  match C with
  | CSeq C1 C2 | CIf _ C1 C2 => writes C1 ++ writes C2
  | CAssign x _ => [x]
  | CWhile _ C1 => writes C1
  | CSkip => []
  end.

Lemma writes_in_vars (C : cmd)
  : List.incl (writes C) (vars C).
Proof.
  induction C; simpl; intros y IN.
  - rewrite List.in_app_iff in *. destruct IN as [LEFT | RIGHT].
    + left. now apply IHC1.
    + right. now apply IHC2.
  - simpl in IN. destruct IN as [EQ | []]. now subst y; left.
  - rewrite List.in_app_iff in IN. apply List.in_or_app. right. apply List.in_or_app.
    destruct IN as [LEFT | RIGHT].
    + left. now apply IHC1.
    + right. now apply IHC2.
  - apply List.in_or_app. right. now apply IHC.
  - contradiction.
Qed.

Corollary not_in_writes (z : ivar) (C : cmd)
  (FC : ~ List.In z (vars C))
  : ~ List.In z (writes C).
Proof.
  intros IN. now apply FC, writes_in_vars.
Qed.

Definition agree (xs : list ivar) (rho : state) (rho' : state) : Prop :=
  forall x, List.In x xs -> rho x = rho' x.

Lemma beval_agree (xs : list ivar) (rho : state) (rho' : state) (b : bexp)
  (INCL : List.incl (fvs_frm (tr_bexp b)) xs)
  (AGREE : agree xs rho rho')
  : beval rho b <-> beval rho' b.
Proof.
  rewrite <- !holds_tr_bexp. apply interpret_frm_ext.
  intros x FREE. apply AGREE, INCL. now rewrite fv_is_free_in_frm.
Qed.

Theorem exec_deterministic (C : cmd) (rho : state) (rho' : state) (rho'' : state)
  (RUN : exec C rho rho')
  (RUN' : exec C rho rho'')
  : rho' = rho''.
Proof.
  revert rho'' RUN'. induction RUN; intros rho'' RUN'; inv RUN'; try contradiction; auto.
  - assert (EQ : sigma = sigma0) by now apply IHRUN1. subst sigma0. now apply IHRUN2.
  - assert (EQ : sigma = sigma0) by now apply IHRUN1. subst sigma0. now apply IHRUN2.
Qed.

Theorem exec_frame (C : cmd) (rho : state) (rho' : state) (x : ivar)
  (RUN : exec C rho rho')
  (OUT : ~ List.In x (writes C))
  : rho x = rho' x.
Proof.
  induction RUN; simpl in OUT; try rewrite List.in_app_iff in OUT; try reflexivity.
  - transitivity (sigma x); tauto.
  - unfold update, upd_env. destruct (B.decide (x = x0)); intuition congruence.
  - tauto.
  - tauto.
  - transitivity (sigma x); auto.
Qed.

Theorem exec_agree (xs : list ivar) (C : cmd) (rho : state) (rho' : state) (sigma : state)
  (INCL : List.incl (vars C) xs)
  (AGREE : agree xs rho sigma)
  (RUN : exec C rho rho')
  : exists sigma', exec C sigma sigma' /\ agree xs rho' sigma'.
Proof.
  revert sigma INCL AGREE. induction RUN; intros tau INCL AGREE; simpl in INCL.
  - obtain (LEFT & RIGHT) with INCL by List.incl_app_inv.
    obtain (tau' & STEP & EQ) with LEFT AGREE by IHRUN1.
    obtain (tau'' & STEP' & EQ') with RIGHT EQ by IHRUN2.
    exists tau''. split; [now apply exec_seq with (sigma := tau') | exact EQ'].
  - assert (EQ : aeval rho e = aeval tau e).
    { rewrite <- !interpret_tr_aexp. apply interpret_trm_ext with (STRUCTURE := Z_structure). intros y FREE. apply AGREE, INCL.
      right. now rewrite fv_is_free_in_trm.
    }
    exists (update x (aeval tau e) tau). split; [econs | ].
    intros y IN. unfold update, upd_env. destruct (B.decide (y = x)); auto.
  - obtain (FV & CMDS) with INCL by List.incl_app_inv.
    obtain (LEFT & _) with CMDS by List.incl_app_inv.
    obtain (tau' & STEP & EQ) with LEFT AGREE by IHRUN.
    exists tau'. split; [apply exec_if_true | exact EQ]; [ | exact STEP].
    now rewrite <- beval_agree with (rho := rho) (xs := xs).
  - obtain (FV & CMDS) with INCL by List.incl_app_inv.
    obtain (_ & RIGHT) with CMDS by List.incl_app_inv.
    obtain (tau' & STEP & EQ) with RIGHT AGREE by IHRUN.
    exists tau'. split; [apply exec_if_false | exact EQ]; [ | exact STEP].
    now rewrite <- beval_agree with (rho := rho) (xs := xs).
  - obtain (FV & BODY') with INCL by List.incl_app_inv.
    obtain (tau' & STEP & EQ) with BODY' AGREE by IHRUN1.
    obtain (tau'' & STEP' & EQ') with INCL EQ by IHRUN2.
    exists tau''. split; [ | exact EQ'].
    apply exec_while_true with (sigma := tau'); [ | exact STEP | exact STEP'].
    now rewrite <- beval_agree with (rho := rho) (xs := xs).
  - obtain (FV & _) with INCL by List.incl_app_inv. exists tau. split; [ | exact AGREE].
    apply exec_while_false. now rewrite <- beval_agree with (rho := rho) (xs := xs).
  - exists tau. split; [econs | exact AGREE].
Qed.

Definition denote (phi : frm L_Z) : ensemble state :=
  fun rho => holds rho phi.

Definition Wp (C : cmd) (X : ensemble state) : ensemble state :=
  fun rho => forall rho' : state, exec C rho rho' -> rho' \in X.

Corollary Wp_mono (C : cmd)
  : isMonotonic1 (Wp C).
Proof.
  intros X X' SUB rho PRE rho' RUN. apply SUB. now apply PRE.
Qed.

Lemma Wp_seq (C : cmd) (C' : cmd) (X : ensemble state)
  : Wp (CSeq C C') X == Wp C (Wp C' X).
Proof.
  intros rho. split.
  - intros PRE sigma FIRST rho' SECOND. apply PRE. now apply exec_seq with (sigma := sigma).
  - intros PRE rho' RUN. inv RUN. now apply PRE with (rho' := sigma).
Qed.

Lemma Wp_assign (x : ivar) (e : aexp) (X : ensemble state)
  : Wp (CAssign x e) X == (fun rho => update x (aeval rho e) rho \in X).
Proof.
  intros rho. split.
  - intros PRE. apply PRE. econs.
  - intros POST rho' RUN. inv RUN. exact POST.
Qed.

Lemma Wp_if (b : bexp) (C : cmd) (C' : cmd) (X : ensemble state)
  : Wp (CIf b C C') X == (fun rho => (beval rho b -> rho \in Wp C X) /\ (~ beval rho b -> rho \in Wp C' X)).
Proof.
  intros rho. split.
  - intros PRE. split; intros GUARD rho' RUN; apply PRE.
    + now apply exec_if_true.
    + now apply exec_if_false.
  - intros (YES & NO) rho' RUN. inv RUN.
    + now apply YES.
    + now apply NO.
Qed.

Lemma Wp_skip (X : ensemble state)
  : Wp CSkip X == X.
Proof.
  intros rho. split.
  - intros PRE. apply PRE. econs.
  - intros IN rho' RUN. inv RUN. exact IN.
Qed.

Section WHILE.

Context (b : bexp) (C : cmd) (X : ensemble state).

Definition loop_step (Y : ensemble state) : ensemble state :=
  fun rho => (~ beval rho b -> rho \in X) /\ (beval rho b -> rho \in Wp C Y).

Lemma loop_step_mono
  : isMonotonic1 loop_step.
Proof.
  intros Y Y' SUB rho (EXIT & STEP). split; [exact EXIT | ].
  intros GUARD. exact (Wp_mono C Y Y' SUB rho (STEP GUARD)).
Qed.

Lemma Wp_while_unfold
  : Wp (CWhile b C) X == loop_step (Wp (CWhile b C) X).
Proof.
  intros rho. split.
  - intros PRE. split.
    + intros GUARD. apply PRE. now apply exec_while_false.
    + intros GUARD sigma BODY rho' REST. apply PRE. now apply exec_while_true with (sigma := sigma).
  - intros (EXIT & STEP) rho' RUN. inv RUN.
    + exact (STEP GUARD sigma BODY rho' REST).
    + now apply EXIT.
Qed.

Lemma Wp_while_postfixed (Y : ensemble state)
  (POST : Y \subseteq loop_step Y)
  : Y \subseteq Wp (CWhile b C) X.
Proof.
  intros rho IN rho' RUN. remember (CWhile b C) as W eqn: EQ.
  revert IN EQ. induction RUN; intros IN EQ; inv EQ.
  - obtain (_ & STEP) with IN by POST.
    apply IHRUN2; [exact (STEP GUARD sigma RUN1) | reflexivity].
  - obtain (EXIT & _) with IN by POST. now apply EXIT.
Qed.

Definition loop_function : { f : ensemble state -> ensemble state | isMonotonic1 f } :=
  @exist _ _ loop_step loop_step_mono.

Theorem Wp_while
  : Wp (CWhile b C) X == proj1_sig (nu loop_function).
Proof.
  apply antisymmetry.
  - apply postfixedpoint_le_gfpOf. apply eqProp_implies_leProp. exact Wp_while_unfold.
  - apply Wp_while_postfixed. exact (eqProp_implies_leProp _ _ (proj1 (nu_f_is_gfpOf_f loop_function))).
Qed.

End WHILE.

Inductive hoare : frm L_Z -> cmd -> frm L_Z -> Prop :=
  | HSeq (P : frm L_Z) (R : frm L_Z) (Q : frm L_Z) (C : cmd) (C' : cmd)
    (FIRST : hoare P C R)
    (SECOND : hoare R C' Q)
    : hoare P (CSeq C C') Q
  | HAssign (Q : frm L_Z) (x : ivar) (e : aexp)
    : hoare (assign_subst x e Q) (CAssign x e) Q
  | HIf (P : frm L_Z) (Q : frm L_Z) (b : bexp) (C : cmd) (C' : cmd)
    (YES : hoare (Con_frm P (tr_bexp b)) C Q)
    (NO : hoare (Con_frm P (Neg_frm (tr_bexp b))) C' Q)
    : hoare P (CIf b C C') Q
  | HWhile (I : frm L_Z) (b : bexp) (C : cmd)
    (BODY : hoare (Con_frm I (tr_bexp b)) C I)
    : hoare I (CWhile b C) (Con_frm (Neg_frm (tr_bexp b)) I)
  | HSkip (Q : frm L_Z)
    : hoare Q CSkip Q
  | HConsequence (P : frm L_Z) (P' : frm L_Z) (Q' : frm L_Z) (Q : frm L_Z) (C : cmd)
    (PRE : FolTheory.ofTheory T_Z ⊢ Imp_frm P P')
    (BODY : hoare P' C Q')
    (POST : FolTheory.ofTheory T_Z ⊢ Imp_frm Q' Q)
    : hoare P C Q.

Definition is_wp (C : cmd) (Q : frm L_Z) (W : frm L_Z) : Prop :=
  forall P : frm L_Z, hoare P C Q <-> FolTheory.ofTheory T_Z ⊢ Imp_frm P W.

Corollary hoare_consequence_valid (P : frm L_Z) (P' : frm L_Z) (Q' : frm L_Z) (Q : frm L_Z) (C : cmd)
  (PRE : forall rho, holds rho P -> holds rho P')
  (BODY : hoare P' C Q')
  (POST : forall rho, holds rho Q' -> holds rho Q)
  : hoare P C Q.
Proof.
  eapply HConsequence; [ | exact BODY | ]; rewrite T_Z_proves_iff; auto.
Qed.

Lemma hoare_Wp (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (DER : hoare P C Q)
  : denote P \subseteq Wp C (denote Q).
Proof.
  induction DER.
  - intros rho PRE. rewrite Wp_seq. exact (Wp_mono C _ _ IHDER2 rho (IHDER1 rho PRE)).
  - intros rho PRE. rewrite Wp_assign. change (holds rho (assign_subst x e Q)) in PRE. now rewrite holds_assign_subst in PRE.
  - intros rho PRE. rewrite Wp_if. split; intros GUARD.
    + apply IHDER1. unfold E.In, denote. rewrite holds_con, holds_tr_bexp. now split.
    + apply IHDER2. unfold E.In, denote. rewrite holds_con, holds_neg, holds_tr_bexp. now split.
  - apply Wp_while_postfixed. intros rho INV. split; intros GUARD.
    + unfold E.In, denote. rewrite holds_con, holds_neg, holds_tr_bexp. now split.
    + apply IHDER. unfold E.In, denote. rewrite holds_con, holds_tr_bexp. now split.
  - intros rho PRE. now rewrite Wp_skip.
  - rewrite T_Z_proves_iff in PRE, POST. intros rho IN rho' RUN.
    exact (POST rho' (IHDER rho (PRE rho IN) rho' RUN)).
Qed.

Theorem hoare_sound (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (DER : hoare P C Q)
  : forall rho : state, forall rho' : state, exec C rho rho' -> holds rho P -> holds rho' Q.
Proof.
  intros rho rho' RUN SAT.
  exact (hoare_Wp P C Q DER rho SAT rho' RUN).
Qed.

Inductive acmd : Type :=
  | ASeq (A : acmd) (A' : acmd)
  | AAssign (x : ivar) (e : aexp)
  | AIf (b : bexp) (A : acmd) (A' : acmd)
  | AWhile (b : bexp) (I : frm L_Z) (A : acmd)
  | ASkip.

Fixpoint erase (A : acmd) {struct A} : cmd :=
  match A with
  | ASeq A1 A2 => CSeq (erase A1) (erase A2)
  | AAssign x e => CAssign x e
  | AIf b A1 A2 => CIf b (erase A1) (erase A2)
  | AWhile b _ A1 => CWhile b (erase A1)
  | ASkip => CSkip
  end.

Fixpoint awp (A : acmd) (Q : frm L_Z) {struct A} : frm L_Z :=
  match A with
  | ASeq A1 A2 => awp A1 (awp A2 Q)
  | AAssign x e => assign_subst x e Q
  | AIf b A1 A2 => Con_frm (Imp_frm (tr_bexp b) (awp A1 Q)) (Imp_frm (Neg_frm (tr_bexp b)) (awp A2 Q))
  | AWhile _ inv_ _ => inv_
  | ASkip => Q
  end.

Fixpoint vc (A : acmd) (Q : frm L_Z) {struct A} : list (frm L_Z) :=
  match A with
  | ASeq A1 A2 => vc A1 (awp A2 Q) ++ vc A2 Q
  | AIf _ A1 A2 => vc A1 Q ++ vc A2 Q
  | AWhile b inv_ A1 => Imp_frm (Con_frm inv_ (tr_bexp b)) (awp A1 inv_) :: Imp_frm (Con_frm inv_ (Neg_frm (tr_bexp b))) Q :: vc A1 inv_
  | _ => []
  end.

Fixpoint loops (A : acmd) {struct A} : nat :=
  match A with
  | ASeq A1 A2 | AIf _ A1 A2 => loops A1 + loops A2
  | AWhile _ _ A1 => S (loops A1)
  | _ => 0
  end.

Definition vc_ok (A : acmd) (Q : frm L_Z) : Prop :=
  List.Forall (HilbertFol.proves (FolTheory.ofTheory T_Z)) (vc A Q).

Lemma vc_length (A : acmd) (Q : frm L_Z)
  : List.length (vc A Q) = 2 * loops A.
Proof.
  revert Q. induction A; intros Q; simpl; try reflexivity.
  - rewrite List.length_app, IHA1, IHA2. lia.
  - rewrite List.length_app, IHA1, IHA2. lia.
  - rewrite IHA. lia.
Qed.

Corollary vc_in_seq (A : acmd) (A' : acmd) (Q : frm L_Z) (phi : frm L_Z)
  : List.In phi (vc (ASeq A A') Q) <-> (List.In phi (vc A (awp A' Q)) \/ List.In phi (vc A' Q)).
Proof.
  simpl. apply List.in_app_iff.
Qed.

Corollary vc_in_if (b : bexp) (A : acmd) (A' : acmd) (Q : frm L_Z) (phi : frm L_Z)
  : List.In phi (vc (AIf b A A') Q) <-> (List.In phi (vc A Q) \/ List.In phi (vc A' Q)).
Proof.
  simpl. apply List.in_app_iff.
Qed.

Corollary vc_in_while (b : bexp) (I : frm L_Z) (A : acmd) (Q : frm L_Z) (phi : frm L_Z)
  : List.In phi (vc (AWhile b I A) Q) <-> (Imp_frm (Con_frm I (tr_bexp b)) (awp A I) = phi \/ Imp_frm (Con_frm I (Neg_frm (tr_bexp b))) Q = phi \/ List.In phi (vc A I)).
Proof.
  reflexivity.
Qed.

Lemma vc_ok_ext (A : acmd) (A' : acmd) (Q : frm L_Z) (Q' : frm L_Z)
  (SAME : forall phi, List.In phi (vc A Q) <-> List.In phi (vc A' Q'))
  : vc_ok A Q <-> vc_ok A' Q'.
Proof.
  unfold vc_ok. rewrite !List.Forall_forall. split; intros ALL phi IN; apply ALL.
  - now rewrite SAME.
  - now rewrite <- SAME.
Qed.

Theorem vc_derivable (A : acmd) (Q : frm L_Z)
  (OK : vc_ok A Q)
  : hoare (awp A Q) (erase A) Q.
Proof.
  unfold vc_ok in *. revert Q OK. induction A; intros Q OK; simpl in *.
  - rewrite List.Forall_app in OK. destruct OK as (LEFT & RIGHT).
    apply HSeq with (R := awp A2 Q); auto.
  - econs.
  - rewrite List.Forall_app in OK. destruct OK as (LEFT & RIGHT).
    apply HIf.
    + eapply hoare_consequence_valid with (P' := awp A1 Q) (Q' := Q); [ | now apply IHA1 | now intros].
      intros rho. rewrite !holds_con, !holds_imp. tauto.
    + eapply hoare_consequence_valid with (P' := awp A2 Q) (Q' := Q); [ | now apply IHA2 | now intros].
      intros rho. rewrite !holds_con, !holds_imp. tauto.
  - rewrite !List.Forall_cons_iff in OK. destruct OK as (PRESERVE & EXIT & OK).
    eapply hoare_consequence_valid with (P' := I) (Q' := Con_frm (Neg_frm (tr_bexp b)) I); [now intros | | ].
    + apply HWhile. eapply hoare_consequence_valid with (P' := awp A I) (Q' := I); [ | now apply IHA | now intros].
      rewrite T_Z_proves_iff in PRESERVE. exact PRESERVE.
    + rewrite T_Z_proves_iff in EXIT. intros rho. pose proof (EXIT rho) as STEP.
      rewrite holds_imp, holds_con in STEP. rewrite holds_con. tauto.
  - econs.
Qed.

Corollary vc_sound (A : acmd) (Q : frm L_Z)
  (OK : vc_ok A Q)
  : denote (awp A Q) \subseteq Wp (erase A) (denote Q).
Proof.
  now apply hoare_Wp, vc_derivable.
Qed.

Fixpoint foldCon (phis : list (frm L_Z)) {struct phis} : frm L_Z :=
  match phis with
  | [] => Neg_frm Bot_frm
  | phi :: phis' => Con_frm phi (foldCon phis')
  end.

Lemma holds_foldCon (rho : state) (phis : list (frm L_Z))
  : holds rho (foldCon phis) <-> List.Forall (holds rho) phis.
Proof.
  induction phis as [ | phi phis IH]; simpl foldCon.
  - split; [now intros | ]. intros _ NO. apply NO. intros d. reflexivity.
  - now rewrite holds_con, IH, List.Forall_cons_iff.
Qed.

Lemma proves_foldCon_iff (phis : list (frm L_Z))
  : FolTheory.ofTheory T_Z ⊢ foldCon phis <-> List.Forall (HilbertFol.proves (FolTheory.ofTheory T_Z)) phis.
Proof.
  rewrite T_Z_proves_iff, List.Forall_forall. split.
  - intros ALL phi IN. rewrite T_Z_proves_iff. intros rho.
    pose proof (ALL rho) as SAT. rewrite holds_foldCon, List.Forall_forall in SAT. now apply SAT.
  - intros ALL rho. rewrite holds_foldCon, List.Forall_forall. intros phi IN.
    obtain PROVE with IN by ALL. rewrite T_Z_proves_iff in PROVE. apply PROVE.
Qed.

Definition vcgen (P : frm L_Z) (A : acmd) (Q : frm L_Z) : frm L_Z :=
  Con_frm (foldCon (vc A Q)) (Imp_frm P (awp A Q)).

Definition Unsat (phi : frm L_Z) : Prop :=
  forall rho, ~ holds rho phi.

Lemma vcgen_iff (P : frm L_Z) (A : acmd) (Q : frm L_Z)
  : Unsat (Neg_frm (vcgen P A Q)) <-> (vc_ok A Q /\ FolTheory.ofTheory T_Z ⊢ Imp_frm P (awp A Q)).
Proof.
  unfold vc_ok, vcgen. rewrite <- proves_foldCon_iff, !T_Z_proves_iff.
  split.
  - intros UNSAT.
    assert (BOTH : forall rho, holds rho (foldCon (vc A Q)) /\ holds rho (Imp_frm P (awp A Q))).
    { intros rho. rewrite <- holds_con. apply holds_stable. exact (UNSAT rho). }
    split; intros rho; apply BOTH.
  - intros (ALL & ENTRY) rho. rewrite holds_neg, holds_con. auto.
Qed.

Lemma vc_hoare (P : frm L_Z) (A : acmd) (Q : frm L_Z)
  (OK : vc_ok A Q)
  (ENTRY : FolTheory.ofTheory T_Z ⊢ Imp_frm P (awp A Q))
  : hoare P (erase A) Q.
Proof.
  eapply HConsequence with (P' := awp A Q) (Q' := Q); [exact ENTRY | now apply vc_derivable | ].
  rewrite T_Z_proves_iff. intros rho. rewrite holds_imp. auto.
Qed.

Theorem vcgen_sound (P : frm L_Z) (A : acmd) (Q : frm L_Z)
  (UNSAT : Unsat (Neg_frm (vcgen P A Q)))
  : hoare P (erase A) Q.
Proof.
  rewrite vcgen_iff in UNSAT.
  destruct UNSAT as (OK & ENTRY). now apply vc_hoare.
Qed.

End SmallLang.

Module SmallLangEncoding.

Import SmallLang.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Definition read (xs : list ivar) (rho : state) : list Z :=
  List.map rho xs.

Fixpoint write (xs : list ivar) (ns : list Z) (rho : state) {struct xs} : state :=
  match xs, ns with
  | x :: xs', n :: ns' => write xs' ns' (update x n rho)
  | _, _ => rho
  end.

Definition exists_block (phi : frm L_Z) : list ivar -> frm L_Z :=
  List.fold_right Exs_frm phi.

Lemma holds_all_block (rho : state) (phi : frm L_Z) (xs : list ivar)
  : holds rho (close_ivars phi xs) <-> (forall ns : list Z, List.length ns = List.length xs -> holds (write xs ns rho) phi).
Proof.
  revert rho. induction xs as [ | x xs IH]; intros rho.
  - split.
    + intros SAT [ | n ns] EQ; [exact SAT | discriminate].
    + intros ALL. exact (ALL [] eq_refl).
  - change ((forall d, holds (update x d rho) (close_ivars phi xs)) <-> (forall ns, List.length ns = List.length (x :: xs) -> holds (write (x :: xs) ns rho) phi)).
    split.
    + intros ALL [ | n ns] EQ; [discriminate | ]. simpl. injection EQ as EQ.
      pose proof (ALL n) as STEP. rewrite IH in STEP. now apply STEP.
    + intros ALL d. rewrite IH. intros ns LEN. assert (EQ : List.length (d :: ns) = List.length (x :: xs)) by now simpl; rewrite LEN. exact (ALL (d :: ns) EQ).
Qed.

Lemma holds_exists_block (rho : state) (phi : frm L_Z) (xs : list ivar)
  : holds rho (exists_block phi xs) <-> ~ ~ (exists ns : list Z, List.length ns = List.length xs /\ holds (write xs ns rho) phi).
Proof.
  revert rho. induction xs as [ | x xs IH]; intros rho.
  - split.
    + intros SAT NO. apply NO. now exists [].
    + intros SOME. apply holds_stable. intros NEG. apply SOME.
      intros (ns & EQ & SAT). destruct ns; [contradiction | discriminate].
  - change (~ (forall d, ~ holds (update x d rho) (exists_block phi xs)) <-> ~ ~ (exists ns, List.length ns = List.length (x :: xs) /\ holds (write (x :: xs) ns rho) phi)).
    split.
    + intros EX NO. apply EX. intros d HOLDS. rewrite IH in HOLDS. apply HOLDS.
      intros (ns & EQ & SAT). apply NO. exists (d :: ns). split; [ | exact SAT]. simpl. now rewrite EQ.
    + intros SOME ALL. apply SOME. intros (ns & EQ & SAT). destruct ns as [ | d ns]; [discriminate | ].
      apply ALL with (d := d). rewrite IH. intros NO. apply NO. exists ns. injection EQ as EQ. now split.
Qed.

Lemma write_outside (xs : list ivar) (ns : list Z) (rho : state) (x : ivar)
  (OUT : ~ List.In x xs)
  : write xs ns rho x = rho x.
Proof.
  revert rho ns. induction xs as [ | y xs IH]; intros rho ns; destruct ns as [ | d ns]; try reflexivity.
  simpl in OUT |- *. rewrite IH by tauto. unfold update, upd_env. destruct (B.decide (x = y)); intuition congruence.
Qed.

Lemma read_agree (xs : list ivar) (rho : state) (rho' : state)
  : read xs rho = read xs rho' <-> agree xs rho rho'.
Proof.
  split.
  - intros EQ x IN. unfold read in EQ. obtain (i & NTH) with IN by List.In_nth_error.
    apply f_equal with (f := fun ns => List.nth_error ns i) in EQ. simpl in EQ.
    rewrite !List.nth_error_map, NTH in EQ. now injection EQ.
  - apply List.map_ext_in.
Qed.

Lemma read_write (xs : list ivar) (ns : list Z) (rho : state)
  (NODUP : List.NoDup xs)
  (LEN : List.length ns = List.length xs)
  : read xs (write xs ns rho) = ns.
Proof.
  revert rho ns LEN. induction NODUP as [ | x xs OUT NODUP IH]; intros rho [ | n ns] LEN; try discriminate; [reflexivity | ].
  simpl. rewrite write_outside by exact OUT. unfold update, upd_env at 1.
  destruct (B.decide (x = x)); [ | contradiction]. f_equal. apply IH. now injection LEN.
Qed.

Corollary read_outside (xs : list ivar) (ys : list ivar) (ns : list Z) (rho : state)
  (OUT : forall x, List.In x xs -> ~ List.In x ys)
  : read xs (write ys ns rho) = read xs rho.
Proof.
  rewrite read_agree. intros x IN. apply write_outside. now apply OUT.
Qed.

Corollary write_shadow (rho : state) (x : ivar)
  : read [x; x] (write [x; x] [0%Z; 1%Z] rho) = [1%Z; 1%Z].
Proof.
  simpl. unfold update, upd_env. destruct (B.decide (x = x)); [reflexivity | contradiction].
Qed.

Definition rename (xs : list ivar) (us : list ivar) : subst L_Z :=
  fun x => maybe (Var_trm x) (fun i => Var_trm (List.nth i us x)) (list_index x xs).

Lemma rename_agree (xs : list ivar) (us : list ivar) (rho : state) (s : state)
  (INPUT : read us rho = read xs s)
  : agree xs (compose (interpret_trm Z_structure rho) (rename xs us)) s.
Proof.
  intros x IN. unfold rename, compose. obtain (i & INDEX) with IN by list_index_complete.
  rewrite INDEX. simpl. obtain NTH with INDEX by list_index_sound.
  unfold read in INPUT. apply f_equal with (f := fun ns => List.nth_error ns i) in INPUT.
  simpl in INPUT. rewrite !List.nth_error_map, NTH in INPUT.
  destruct (List.nth_error us i) as [y | ] eqn: VAL; [ | discriminate].
  rewrite List.nth_error_nth with (x := y) by exact VAL. now injection INPUT.
Qed.

Lemma rename_frm (xs : list ivar) (us : list ivar) (rho : state) (s : state) (phi : frm L_Z)
  (FV : List.incl (fvs_frm phi) xs)
  (INPUT : read us rho = read xs s)
  : holds rho (subst_frm (rename xs us) phi) <-> holds s phi.
Proof.
  unfold holds, satisfies_frm. rewrite <- substitution_lemma_frm.
  apply interpret_frm_ext. intros x FREE. eapply rename_agree; [exact INPUT | ]. apply FV. now rewrite fv_is_free_in_frm.
Qed.

Lemma rename_trm (xs : list ivar) (us : list ivar) (rho : state) (s : state) (t : trm L_Z)
  (FV : List.incl (fvs_trm t) xs)
  (INPUT : read us rho = read xs s)
  : interpret_trm Z_structure rho (subst_trm (rename xs us) t) = interpret_trm Z_structure s t.
Proof.
  rewrite <- substitution_lemma_trm. apply interpret_trm_ext with (STRUCTURE := Z_structure).
  intros x FREE. eapply rename_agree; [exact INPUT | ]. apply FV. now rewrite fv_is_free_in_trm.
Qed.

Lemma remainder_spec (m : Z) (d : Z) (a : Z)
  (M : (0 <= m)%Z)
  (D : (0 < d)%Z)
  : ((0 <= a < d)%Z /\ ~ ~ (exists q : Z, (0 <= q /\ m = q * d + a)%Z)) <-> a = (m mod d)%Z.
Proof.
  split.
  - intros (RANGE & EX). destruct (Z.eq_dec a (m mod d)%Z) as [EQ | NE]; [exact EQ | ].
    exfalso. apply EX. intros (q & POS & EQ). apply NE. eapply Z.mod_unique with (q := q); [now left | nia].
  - intros ->. split; [now apply Z.mod_pos_bound | ]. intros NO. apply NO. exists (m / d)%Z.
    split; [now apply Z.div_pos | ]. rewrite Z.mul_comm. apply Z.div_mod. lia.
Qed.

Lemma remainder_beta (m : Z) (n : Z) (t : Z)
  (M : (0 <= m)%Z)
  (N : (0 <= n)%Z)
  (T : (0 <= t)%Z)
  : (m mod (1 + (t + 1) * n))%Z = Z.of_nat (ThN.beta (Z.to_nat m) (Z.to_nat n) (Z.to_nat t)).
Proof.
  unfold ThN.beta. rewrite Nat2Z.inj_mod, Nat2Z.inj_succ, Nat2Z.inj_mul, Nat2Z.inj_succ, !Z2Nat.id by lia.
  f_equal. ring.
Qed.

Definition value (rho : state) : trm L_Z -> Z :=
  interpret_trm Z_structure rho.

Definition apply_four (phi : frm L_Z) (m : trm L_Z) (n : trm L_Z) (t : trm L_Z) (a : trm L_Z) : frm L_Z :=
  subst_frm (fun x => match x with 0 => m | 1 => n | 2 => t | _ => a end) phi.

Definition beta_template : frm L_Z :=
  let d := ZAdd (ZLit 1%Z) (ZMul (ZAdd (Var_trm 2) (ZLit 1%Z)) (Var_trm 1)) in
  Con_frm (Con_frm (ZLe (ZLit 0%Z) (Var_trm 3)) (ZLt (Var_trm 3) d)) (Exs_frm 4 (Con_frm (ZLe (ZLit 0%Z) (Var_trm 4)) (Eqn_frm (Var_trm 0) (ZAdd (ZMul (Var_trm 4) d) (Var_trm 3))))).

Definition beta_Z : trm L_Z -> trm L_Z -> trm L_Z -> trm L_Z -> frm L_Z :=
  apply_four beta_template.

Lemma holds_exs (rho : state) (x : ivar) (phi : frm L_Z)
  : holds rho (Exs_frm x phi) <-> ~ ~ (exists n : Z, holds (update x n rho) phi).
Proof.
  change (~ (forall n : Z, ~ holds (update x n rho) phi) <-> ~ ~ (exists n : Z, holds (update x n rho) phi)).
  firstorder.
Qed.

Corollary holds_subst (rho : state) (s : subst L_Z) (phi : frm L_Z)
  : holds rho (subst_frm s phi) <-> holds (compose (value rho) s) phi.
Proof.
  symmetry. apply substitution_lemma_frm.
Qed.

Lemma beta_template_spec (rho : state)
  (M : (0 <= rho 0%nat)%Z)
  (N : (0 <= rho 1%nat)%Z)
  (T : (0 <= rho 2%nat)%Z)
  : holds rho beta_template <-> rho 3%nat = (rho 0%nat mod (1 + (rho 2%nat + 1) * rho 1%nat))%Z.
Proof.
  unfold beta_template. rewrite !holds_con, holds_exs, <- remainder_spec by nia.
  assert (CON : forall phi : frm L_Z, forall psi : frm L_Z, (exists q, holds (update 4 q rho) (Con_frm phi psi)) <-> (exists q, holds (update 4 q rho) phi /\ holds (update 4 q rho) psi)).
  { intros phi psi. split; intros (q & EQ); exists q; [now rewrite holds_con in EQ | now rewrite holds_con]. }
  rewrite CON. reflexivity.
Qed.

Corollary beta_Z_spec (rho : state) (m : trm L_Z) (n : trm L_Z) (t : trm L_Z) (a : trm L_Z)
  (M : (0 <= value rho m)%Z)
  (N : (0 <= value rho n)%Z)
  (T : (0 <= value rho t)%Z)
  : holds rho (beta_Z m n t a) <-> value rho a = Z.of_nat (ThN.beta (Z.to_nat (value rho m)) (Z.to_nat (value rho n)) (Z.to_nat (value rho t))).
Proof.
  unfold beta_Z, apply_four. rewrite holds_subst, <- remainder_beta by assumption. now apply beta_template_spec.
Qed.

Definition cell_template : frm L_Z :=
  Exs_frm 4 (Exs_frm 5 (Con_frm (beta_Z (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 4)) (Con_frm (beta_Z (Var_trm 0) (Var_trm 1) (ZAdd (Var_trm 2) (ZLit 1%Z)) (Var_trm 5)) (Eqn_frm (Var_trm 3) (ZSub (Var_trm 4) (Var_trm 5)))))).

Definition cell : trm L_Z -> trm L_Z -> trm L_Z -> trm L_Z -> frm L_Z :=
  apply_four cell_template.

Definition digit (m : Z) (n : Z) (t : nat) : Z :=
  Z.of_nat (ThN.beta (Z.to_nat m) (Z.to_nat n) t).

Lemma cell_template_spec (rho : state) (t : nat)
  (M : (0 <= rho 0%nat)%Z)
  (N : (0 <= rho 1%nat)%Z)
  (T : rho 2 = Z.of_nat t)
  : holds rho cell_template <-> rho 3 = (digit (rho 0%nat) (rho 1%nat) t - digit (rho 0%nat) (rho 1%nat) (S t))%Z.
Proof.
  assert (STEP : forall a : Z, forall a' : Z, holds (update 5 a' (update 4 a rho)) (Con_frm (beta_Z (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 4)) (Con_frm (beta_Z (Var_trm 0) (Var_trm 1) (ZAdd (Var_trm 2) (ZLit 1%Z)) (Var_trm 5)) (Eqn_frm (Var_trm 3) (ZSub (Var_trm 4) (Var_trm 5))))) <-> (a = digit (rho 0) (rho 1) t /\ a' = digit (rho 0) (rho 1) (S t) /\ rho 3 = (a - a')%Z)).
  { intros a a'. rewrite !holds_con, !beta_Z_spec.
    - change (a = digit (rho 0) (rho 1) (Z.to_nat (rho 2)) /\ a' = digit (rho 0) (rho 1) (Z.to_nat (rho 2%nat + 1)) /\ rho 3 = (a - a')%Z <-> (a = digit (rho 0) (rho 1) t /\ a' = digit (rho 0) (rho 1) (S t) /\ rho 3 = (a - a')%Z)).
      rewrite T, Z2Nat.inj_add, !Nat2Z.id by lia. now rewrite PeanoNat.Nat.add_1_r.
    - exact M.
    - exact N.
    - change (0 <= rho 2%nat + 1)%Z. lia.
    - exact M.
    - exact N.
    - change (0 <= rho 2%nat)%Z. lia.
  }
  unfold cell_template. rewrite holds_exs. split.
  - intros SAT. destruct (Z.eq_dec (rho 3) (digit (rho 0%nat) (rho 1%nat) t - digit (rho 0%nat) (rho 1%nat) (S t))%Z) as [EQ | NE]; [assumption | ].
    exfalso. apply SAT. intros (a & EX). rewrite holds_exs in EX. apply EX. intros (a' & BOTH).
    rewrite STEP in BOTH. destruct BOTH as (-> & -> & EQ). contradiction.
  - intros EQ NO. apply NO. exists (digit (rho 0) (rho 1) t). rewrite holds_exs.
    intros NO'. apply NO'. exists (digit (rho 0) (rho 1) (S t)). rewrite STEP. now repeat split.
Qed.

Corollary cell_spec (rho : state) (m : trm L_Z) (n : trm L_Z) (t : trm L_Z) (z : trm L_Z) (j : nat)
  (M : (0 <= value rho m)%Z)
  (N : (0 <= value rho n)%Z)
  (T : value rho t = Z.of_nat j)
  : holds rho (cell m n t z) <-> value rho z = (digit (value rho m) (value rho n) j - digit (value rho m) (value rho n) (S j))%Z.
Proof.
  unfold cell, apply_four. rewrite holds_subst. now apply cell_template_spec.
Qed.

Section DECODE_CELLS.

Context (m : Z) (n : Z).

Fixpoint decode_cells (j : nat) (l : nat) {struct l} : list Z :=
  match l with
  | 0 => []
  | S l' => (digit m n j - digit m n (S j))%Z :: decode_cells (S (S j)) l'
  end.

End DECODE_CELLS.

Definition decode (m : Z) (n : Z) (i : nat) (l : nat) : list Z :=
  decode_cells m n (2 * (i * l)) l.

Lemma decode_length (m : Z) (n : Z) (i : nat) (l : nat)
  : List.length (decode m n i l) = l.
Proof.
  unfold decode. generalize (2 * (i * l)). induction l as [ | l IH]; intros j; [reflexivity | ].
  simpl. now rewrite IH.
Qed.

Section CELLS.

Context (m : trm L_Z) (n : trm L_Z).

Fixpoint cells (t : trm L_Z) (xs : list ivar) {struct xs} : frm L_Z :=
  match xs with
  | [] => Neg_frm Bot_frm
  | x :: xs' => Con_frm (cell m n t (Var_trm x)) (cells (ZAdd t (ZLit 2%Z)) xs')
  end.

End CELLS.

Definition row (m : trm L_Z) (n : trm L_Z) (i : trm L_Z) (xs : list ivar) : frm L_Z :=
  cells m n (ZMul (ZLit 2%Z) (ZMul i (ZLit (Z.of_nat (List.length xs))))) xs.

Lemma cells_spec (rho : state) (m : trm L_Z) (n : trm L_Z) (t : trm L_Z) (j : nat) (xs : list ivar)
  (M : (0 <= value rho m)%Z)
  (N : (0 <= value rho n)%Z)
  (T : value rho t = Z.of_nat j)
  : holds rho (cells m n t xs) <-> read xs rho = decode_cells (value rho m) (value rho n) j (List.length xs).
Proof.
  revert t j T. induction xs as [ | x xs IH]; intros t j T.
  - split; [reflexivity | ]. intros _ NO. apply NO. intros d. reflexivity.
  - cbn [cells List.length decode_cells]. change (read (x :: xs) rho) with (rho x :: read xs rho). rewrite holds_con, cell_spec with (j := j) by assumption.
    rewrite IH with (j := S (S j)).
    + change (value rho (Var_trm x)) with (rho x). split.
      * intros (-> & ->). reflexivity.
      * intros EQ. injection EQ as EQ EQ'. now split.
    + change (value rho t + 2 = Z.of_nat (S (S j)))%Z. lia.
Qed.

Lemma row_spec (rho : state) (m : trm L_Z) (n : trm L_Z) (t : trm L_Z) (i : nat) (xs : list ivar)
  (M : (0 <= value rho m)%Z)
  (N : (0 <= value rho n)%Z)
  (T : value rho t = Z.of_nat i)
  : holds rho (row m n t xs) <-> read xs rho = decode (value rho m) (value rho n) i (List.length xs).
Proof.
  apply cells_spec; [exact M | exact N | ].
  change (2 * (value rho t * Z.of_nat (List.length xs)) = Z.of_nat (2 * (i * List.length xs)))%Z.
  rewrite !Nat2Z.inj_mul, T. reflexivity.
Qed.

Fixpoint signed (ns : list Z) {struct ns} : list nat :=
  match ns with
  | [] => []
  | z :: ns' => Z.to_nat z :: Z.to_nat (-z) :: signed ns'
  end.

Corollary signed_length (ns : list Z)
  : List.length (signed ns) = 2 * List.length ns.
Proof.
  induction ns as [ | n ns IH]; simpl in *; lia.
Qed.

Lemma digit_at (m : nat) (n : nat) (pre : list nat) (a : nat) (post : list nat)
  (CODE : forall j, j < List.length (pre ++ a :: post) -> ThN.beta m n j = List.nth j (pre ++ a :: post) 0)
  : digit (Z.of_nat m) (Z.of_nat n) (List.length pre) = Z.of_nat a.
Proof.
  assert (LT : List.length pre < List.length (pre ++ a :: post)).
  { rewrite List.length_app. simpl. lia. }
  unfold digit. rewrite !Nat2Z.id, CODE by exact LT.
  rewrite List.app_nth2 by lia. now rewrite PeanoNat.Nat.sub_diag.
Qed.

Lemma decode_signed (m : nat) (n : nat) (pre : list nat) (ns : list Z) (post : list nat)
  (CODE : forall j, j < List.length (pre ++ signed ns ++ post) -> ThN.beta m n j = List.nth j (pre ++ signed ns ++ post) 0)
  : decode_cells (Z.of_nat m) (Z.of_nat n) (List.length pre) (List.length ns) = ns.
Proof.
  revert pre CODE. induction ns as [ | z ns IH]; intros pre CODE; [reflexivity | ].
  cbn [signed List.app] in CODE. cbn [List.length decode_cells]. f_equal.
  - obtain FIRST with CODE by digit_at.
    assert (SECOND : digit (Z.of_nat m) (Z.of_nat n) (List.length (pre ++ [Z.to_nat z])) = Z.of_nat (Z.to_nat (-z))).
    { apply digit_at with (post := signed ns ++ post). rewrite <- List.app_assoc. exact CODE. }
    rewrite List.length_app in SECOND. change (List.length [Z.to_nat z]) with 1 in SECOND.
    replace (List.length pre + 1) with (S (List.length pre)) in SECOND by lia. rewrite FIRST, SECOND. lia.
  - replace (S (S (List.length pre))) with (List.length (pre ++ [Z.to_nat z; Z.to_nat (-z)])).
    + apply IH. rewrite <- List.app_assoc. exact CODE.
    + rewrite List.length_app. simpl. lia.
Qed.

Lemma trace_list (f : nat -> list Z) (k : nat) (l : nat)
  (LEN : forall i, List.length (f i) = l)
  : exists ns, List.length ns = 2 * (S k * l) /\ forall i, i <= k -> exists pre, exists post, List.length pre = 2 * (i * l) /\ ns = pre ++ signed (f i) ++ post.
Proof.
  induction k as [ | k IH].
  - exists (signed (f 0)). split.
    + rewrite signed_length, LEN. lia.
    + intros i LE. assert (i = 0) by lia. subst i. exists [], []. now rewrite List.app_nil_r.
  - destruct IH as (ns & LEN' & SPEC). exists (ns ++ signed (f (S k))). split.
    + rewrite List.length_app, signed_length, LEN. nia.
    + intros i LE. destruct (PeanoNat.Nat.eq_dec i (S k)) as [-> | NE].
      * exists ns, []. now rewrite List.app_nil_r.
      * assert (LT : i <= k) by lia. obtain (pre & post & SIZE & EQ) with LT by SPEC.
        exists pre, (post ++ signed (f (S k))). split; [assumption | ]. now rewrite EQ, !List.app_assoc.
Qed.

Theorem encode_trace (f : nat -> list Z) (k : nat) (l : nat)
  (LEN : forall i, List.length (f i) = l)
  : exists m : Z, exists n : Z, (0 <= m)%Z /\ (0 <= n)%Z /\ forall i, i <= k -> decode m n i l = f i.
Proof.
  obtain (ns & _ & SPEC) with LEN by (trace_list f k).
  pose proof (ThN.beta_lemma ns) as (m & n & CODE).
  exists (Z.of_nat m), (Z.of_nat n). splits; try lia.
  intros i LE. obtain (pre & post & SIZE & EQ) with LE by SPEC. subst ns.
  unfold decode. rewrite <- SIZE, <- LEN with (i := i). now apply decode_signed with (post := post).
Qed.

Definition fresh (xs : list ivar) : nat -> list ivar :=
  List.seq (S (maxs xs)).

Corollary fresh_length (xs : list ivar) (l : nat)
  : List.length (fresh xs l) = l.
Proof.
  apply List.length_seq.
Qed.

Corollary fresh_nodup (xs : list ivar) (l : nat)
  : List.NoDup (fresh xs l).
Proof.
  apply List.seq_NoDup.
Qed.

Corollary fresh_outside (xs : list ivar) (l : nat) (x : ivar)
  (IN : List.In x xs)
  : ~ List.In x (fresh xs l).
Proof.
  unfold fresh. rewrite List.in_seq. obtain LE with IN by in_maxs_ge. lia.
Qed.

Corollary read_length (xs : list ivar) (rho : state)
  : List.length (read xs rho) = List.length xs.
Proof.
  apply List.length_map.
Qed.

Corollary fresh_read (rho : state) (xs : list ivar) (l : nat) (ns : list Z)
  (LEN : List.length ns = l)
  : read (fresh xs l) (write (fresh xs l) ns rho) = ns.
Proof.
  apply read_write; [apply fresh_nodup | now rewrite fresh_length].
Qed.

Corollary fresh_agree (rho : state) (xs : list ivar) (l : nat) (ns : list Z)
  : agree xs (write (fresh xs l) ns rho) rho.
Proof.
  intros x IN. apply write_outside, fresh_outside. exact IN.
Qed.

Variant Reach (xs : list ivar) (C : cmd) (s : state) (ns : list Z) : Prop :=
  | Reach_intro (s' : state)
    (RUN : exec C s s')
    (OUT : read xs s' = ns)
    : Reach xs C s ns.

Definition represents (xs : list ivar) (C : cmd) (R : list ivar -> list ivar -> frm L_Z) : Prop :=
  forall us, forall vs, forall rho, forall s, List.length us = List.length xs -> List.length vs = List.length xs -> read us rho = read xs s -> (holds rho (R us vs) <-> ~ ~ Reach xs C s (read vs rho)).

Definition guard (xs : list ivar) (b : bexp) (us : list ivar) : frm L_Z :=
  subst_frm (rename xs us) (tr_bexp b).

Corollary guard_spec (xs : list ivar) (b : bexp) (us : list ivar) (rho : state) (s : state)
  (FV : List.incl (fvs_frm (tr_bexp b)) xs)
  (INPUT : read us rho = read xs s)
  : holds rho (guard xs b us) <-> beval s b.
Proof.
  unfold guard. rewrite rename_frm with (s := s) by assumption. apply holds_tr_bexp.
Qed.

Definition nonnegative (z : ivar) : frm L_Z :=
  ZLe (ZLit 0) (Var_trm z).

Corollary holds_nonnegative (z : ivar) (rho : state)
  : holds rho (nonnegative z) <-> (0 <= rho z)%Z.
Proof.
  reflexivity.
Qed.

Section ROWS.

Context (xs : list ivar) (b : bexp) (C : cmd) (R : list ivar -> list ivar -> frm L_Z).
Context (NODUP : List.NoDup xs) (FV : List.incl (fvs_frm (tr_bexp b)) xs) (REP : represents xs C R).

Let l :=
  List.length xs.

Definition adjacent (m : Z) (n : Z) (i : nat) : Prop :=
  forall s, read xs s = decode m n i l -> beval s b /\ ~ ~ Reach xs C s (decode m n (S i) l).

Definition rows (m : ivar) (n : ivar) (i : ivar) : frm L_Z :=
  let rs := fresh [m; n; i] l in
  let rs' := fresh (m :: n :: i :: rs) l in
  close_ivars (close_ivars (Imp_frm (Con_frm (row (Var_trm m) (Var_trm n) (Var_trm i) rs) (row (Var_trm m) (Var_trm n) (ZAdd (Var_trm i) (ZLit 1%Z)) rs')) (Con_frm (guard xs b rs) (R rs rs'))) rs') rs.

Lemma rows_spec (rho : state) (m : ivar) (n : ivar) (i : ivar) (j : nat)
  (M : (0 <= rho m)%Z)
  (N : (0 <= rho n)%Z)
  (TIME : rho i = Z.of_nat j)
  : holds rho (rows m n i) <-> adjacent (rho m) (rho n) j.
Proof.
  unfold rows. set (rs := fresh [m; n; i] l). set (rs' := fresh (m :: n :: i :: rs) l).
  assert (LEN : List.length rs = l) by apply fresh_length.
  assert (LEN' : List.length rs' = l) by apply fresh_length.
  assert (SPEC : forall ns, forall ns', List.length ns = l -> List.length ns' = l -> let eta := write rs' ns' (write rs ns rho) in eta m = rho m /\ eta n = rho n /\ eta i = rho i /\ read rs eta = ns /\ read rs' eta = ns').
  { intros ns ns' SIZE SIZE' eta.
    pose proof (fresh_agree rho [m; n; i] l ns) as EQ.
    pose proof (fresh_agree (write rs ns rho) (m :: n :: i :: rs) l ns') as EQ'.
    unfold eta. splits; try now rewrite EQ', EQ by auto with datatypes.
    - transitivity (read rs (write rs ns rho)); [ | now apply fresh_read].
      rewrite read_agree. intros x IN. apply EQ'. now right; right; right.
    - now apply fresh_read.
  }
  assert (BOTH : forall eta : state, eta m = rho m -> eta n = rho n -> eta i = rho i -> holds eta (Con_frm (row (Var_trm m) (Var_trm n) (Var_trm i) rs) (row (Var_trm m) (Var_trm n) (ZAdd (Var_trm i) (ZLit 1%Z)) rs')) <-> (read rs eta = decode (rho m) (rho n) j l /\ read rs' eta = decode (rho m) (rho n) (S j) l)).
  { intros eta EM EN EI. rewrite holds_con, row_spec with (i := j), row_spec with (i := S j).
    - change (value eta (Var_trm m)) with (eta m). change (value eta (Var_trm n)) with (eta n).
      now rewrite EM, EN, LEN, LEN'.
    - change (0 <= eta m)%Z. lia.
    - change (0 <= eta n)%Z. lia.
    - change (eta i + 1 = Z.of_nat (S j))%Z. lia.
    - change (0 <= eta m)%Z. lia.
    - change (0 <= eta n)%Z. lia.
    - change (eta i = Z.of_nat j). lia.
  }
  unfold represents in REP. rewrite holds_all_block, LEN. split.
  - intros ALL s INPUT. pose proof (decode_length (rho m) (rho n) j l) as SIZE.
    pose proof (decode_length (rho m) (rho n) (S j) l) as SIZE'.
    obtain NEXT with SIZE by ALL. rewrite holds_all_block, LEN' in NEXT.
    obtain STEP with SIZE' by NEXT.
    obtain (EM & EN & EI & LEFT & RIGHT) with SIZE SIZE' by SPEC.
    assert (EQ := eq_trans LEFT (eq_sym INPUT)).
    rewrite holds_imp, BOTH, holds_con, guard_spec with (s := s), REP with (s := s), RIGHT in STEP by assumption.
    apply STEP. now split.
  - intros STEP ns SIZE. rewrite holds_all_block, LEN'. intros ns' SIZE'.
    obtain (EM & EN & EI & LEFT & RIGHT) with SIZE SIZE' by SPEC.
    set (s := write xs ns rho). assert (EQ : read xs s = ns) by now apply read_write.
    assert (INPUT := eq_trans LEFT (eq_sym EQ)).
    rewrite holds_imp, BOTH, holds_con, guard_spec with (s := s), REP with (s := s), RIGHT, LEFT by assumption.
    intros (FIRST & ->). apply STEP. now rewrite EQ.
Qed.

Definition steps (k : ivar) : frm L_Z :=
  let m := S k in
  let n := S m in
  let i := S n in
  All_frm i (Imp_frm (Con_frm (ZLe (ZLit 0%Z) (Var_trm i)) (ZLt (Var_trm i) (Var_trm k))) (rows m n i)).

Lemma steps_spec (rho : state) (k : ivar) (len : nat)
  (M : (0 <= rho (S k))%Z)
  (N : (0 <= rho (S (S k)))%Z)
  (K : rho k = Z.of_nat len)
  : holds rho (steps k) <-> (forall i, i < len -> adjacent (rho (S k)) (rho (S (S k))) i).
Proof.
  unfold steps. set (i := S (S (S k))). set (m := S k). set (n := S m).
  assert (EQ : forall z, update i z rho i = z /\ update i z rho m = rho m /\ update i z rho n = rho n /\ update i z rho k = rho k).
  { intros z. splits; unfold update, upd_env; destruct B.decide; try reflexivity; unfold i, n, m in *; lia. }
  assert (SPEC : forall z, holds (update i z rho) (Imp_frm (Con_frm (ZLe (ZLit 0%Z) (Var_trm i)) (ZLt (Var_trm i) (Var_trm k))) (rows m n i)) <-> ((0 <= z < Z.of_nat len)%Z -> adjacent (rho m) (rho n) (Z.to_nat z))).
  { intros z. pose proof (EQ z) as (EI & EM & EN & EK).
    fold m in M. fold m n in N.
    rewrite holds_imp, holds_con. change (holds _ (ZLe _ _)) with (0 <= update i z rho i)%Z.
    change (holds _ (ZLt _ _)) with (update i z rho i < update i z rho k)%Z.
    rewrite EI, EK, K. split; intros H RANGE; obtain SAT with RANGE by H.
    - rewrite rows_spec with (j := Z.to_nat z), EM, EN in SAT by lia. exact SAT.
    - rewrite rows_spec with (j := Z.to_nat z), EM, EN by lia. exact SAT.
  }
  split.
  - intros ALL j LT. pose proof (ALL (Z.of_nat j)) as STEP.
    change (holds (update i (Z.of_nat j) rho) (Imp_frm (Con_frm (ZLe (ZLit 0%Z) (Var_trm i)) (ZLt (Var_trm i) (Var_trm k))) (rows m n i))) in STEP. rewrite SPEC, Nat2Z.id in STEP. apply STEP. lia.
  - intros ALL z. change (holds (update i z rho) (Imp_frm (Con_frm (ZLe (ZLit 0%Z) (Var_trm i)) (ZLt (Var_trm i) (Var_trm k))) (rows m n i))).
    rewrite SPEC. intros RANGE. apply ALL. lia.
Qed.

Definition loop_checks (k : ivar) (us : list ivar) (vs : list ivar) : frm L_Z :=
  let m := Var_trm (S k) in
  let n := Var_trm (S (S k)) in
  Con_frm (row m n (ZLit 0%Z) us) (Con_frm (row m n (Var_trm k) vs) (Con_frm (Neg_frm (guard xs b vs)) (steps k))).

Lemma loop_checks_spec (k : ivar) (us : list ivar) (vs : list ivar) (rho : state) (len : nat) (m : Z) (n : Z)
  (INLEN : List.length us = l)
  (OUTLEN : List.length vs = l)
  (K : rho k = Z.of_nat len)
  (EM : rho (S k) = m)
  (EN : rho (S (S k)) = n)
  (M : (0 <= m)%Z)
  (N : (0 <= n)%Z)
  : holds rho (loop_checks k us vs) <-> (read us rho = decode m n 0 l /\ read vs rho = decode m n len l /\ ~ holds rho (guard xs b vs) /\ forall i, i < len -> adjacent m n i).
Proof.
  subst m n. unfold loop_checks. rewrite !holds_con, holds_neg, steps_spec with (len := len) by assumption.
  rewrite row_spec with (i := 0), row_spec with (i := len) by easy.
  now rewrite INLEN, OUTLEN.
Qed.

Inductive loop_iterations : nat -> state -> state -> Prop :=
  | LIzero (rho : state)
    (EXIT : ~ beval rho b)
    : loop_iterations 0 rho rho
  | LIsucc (n : nat) (rho : state) (sigma : state) (tau : state)
    (GUARD : beval rho b)
    (BODY : exec C rho sigma)
    (REST : loop_iterations n sigma tau)
    : loop_iterations (S n) rho tau.

Lemma loop_iterations_exec (n : nat) (rho : state) (tau : state)
  (RUN : loop_iterations n rho tau)
  : exec (CWhile b C) rho tau.
Proof.
  induction RUN.
  - now apply exec_while_false.
  - now apply exec_while_true with (sigma := sigma).
Qed.

Lemma exec_loop_iterations (rho : state) (tau : state)
  (RUN : exec (CWhile b C) rho tau)
  : exists n, loop_iterations n rho tau.
Proof.
  remember (CWhile b C) as W eqn: EQ. induction RUN; inv EQ.
  - obtain (n & REST) with * by IHRUN2. exists (S n). now apply LIsucc with (sigma := sigma).
  - exists 0. now apply LIzero.
Qed.

Variant count_reach (len : nat) (s : state) (ns : list Z) : Prop :=
  | count_reach_intro (t : state)
    (RUN : loop_iterations len s t)
    (OUT : read xs t = ns)
    : count_reach len s ns.

Lemma counted_loop_trace (len : nat) (s : state) (t : state)
  (RUN : loop_iterations len s t)
  : exists f : nat -> state, f 0 = s /\ f len = t /\ ~ beval t b /\ forall i, i < len -> beval (f i) b /\ exec C (f i) (f (S i)).
Proof.
  induction RUN as [rho EXIT | n rho sigma tau GUARD BODY REST IH].
  - exists (fun _ => rho). repeat split; auto. all: lia.
  - destruct IH as (f & START & LAST & EXIT & STEP).
    exists (fun i => match i with 0 => rho | S j => f j end).
    splits; [reflexivity | exact LAST | exact EXIT | ].
    intros [ | i] LT.
    + simpl. now rewrite START.
    + apply STEP. lia.
Qed.

Lemma decode_counted_loop (m : Z) (n : Z) (len : nat) (s : state)
  (INPUT : read xs s = decode m n 0 l)
  (EXIT : forall t, read xs t = decode m n len l -> ~ beval t b)
  (STEPS : forall i, i < len -> adjacent m n i)
  : ~ ~ count_reach len s (decode m n len l).
Proof.
  assert (ALL : forall r, forall i, forall t, i + r = len -> read xs t = decode m n i l -> ~ ~ count_reach r t (decode m n len l)).
  { induction r as [ | r IH]; intros i t EQ READ NO.
    - replace i with len in READ by lia. apply NO. exists t; [now apply LIzero, EXIT | exact READ].
    - assert (LT : i < len) by lia. obtain (GUARD & BODY) with LT READ by STEPS.
      apply BODY. intros [u RUN NEXT].
      apply IH with (i := S i) (t := u); [lia | exact NEXT | ].
      intros [v REST LAST]. apply NO. exists v; [now apply LIsucc with (sigma := u) | exact LAST].
  }
  now apply ALL with (i := 0) (r := len).
Qed.

Lemma encode_counted_loop (len : nat) (s : state) (t : state)
  (INCL : List.incl (vars C) xs)
  (RUN : loop_iterations len s t)
  : exists m, exists n, (0 <= m)%Z /\ (0 <= n)%Z /\ read xs s = decode m n 0 l /\ read xs t = decode m n len l /\ ~ beval t b /\ forall i, i < len -> adjacent m n i.
Proof.
  obtain (f & START & LAST & EXIT & STEP) with RUN by counted_loop_trace.
  pose proof (encode_trace (fun j => read xs (f j)) len l (fun j => read_length xs (f j))) as (m & n & M & N & CODE).
  exists m, n. splits; [exact M | exact N | now rewrite CODE, START by lia | now rewrite CODE, LAST by lia | exact EXIT | ].
  intros i LT u EQ. rewrite CODE in EQ |- * by lia.
  assert (AGREE : agree xs (f i) u) by now rewrite <- read_agree.
  obtain (GUARD & BODY) with LT by STEP.
  split; [now rewrite <- beval_agree with (xs := xs) (rho := f i) | ].
  obtain (v & RUN' & EQ') with INCL AGREE BODY by exec_agree.
  intros NO. apply NO. exists v; [exact RUN' | ]. symmetry. now rewrite read_agree.
Qed.

(** A count observation adds a single equality to the same trace formula.
    Without one the fresh variables and the formula reduce to the original run_loop. *)
Definition trace_vars (kp : option ivar) (us : list ivar) (vs : list ivar) : list ivar :=
  us ++ match kp with Some z => vs ++ [z] | None => vs end.

Definition time_check (kp : option ivar) (k : ivar) (phi : frm L_Z) : frm L_Z :=
  match kp with Some z => Con_frm (Eqn_frm (Var_trm k) (Var_trm z)) phi | None => phi end.

Definition time_matches (kp : option ivar) (rho : state) (len : nat) : Prop :=
  match kp with Some z => rho z = Z.of_nat len | None => True end.

Definition run_with_time (kp : option ivar) (us : list ivar) (vs : list ivar) : frm L_Z :=
  let used := trace_vars kp us vs in
  let k := S (maxs used) in
  let check := Con_frm (Con_frm (nonnegative k) (Con_frm (nonnegative (S k)) (nonnegative (S (S k))))) (loop_checks k us vs) in
  exists_block (time_check kp k check) (fresh used 3).

Lemma run_with_time_spec (kp : option ivar) (us : list ivar) (vs : list ivar) (rho : state) (s : state)
  (INCL : List.incl (vars C) xs)
  (INLEN : List.length us = l)
  (OUTLEN : List.length vs = l)
  (INPUT : read us rho = read xs s)
  : holds rho (run_with_time kp us vs) <-> ~ ~ (exists len, time_matches kp rho len /\ count_reach len s (read vs rho)).
Proof.
  unfold run_with_time. set (used := trace_vars kp us vs).
  set (k := S (maxs used)). set (meta := fresh used 3).
  assert (PRESERVE : forall ns, read us (write meta ns rho) = read us rho /\ read vs (write meta ns rho) = read vs rho).
  { intros ns. split; apply read_outside; intros x IN; apply fresh_outside; unfold used, trace_vars; destruct kp; rewrite !List.in_app_iff; tauto. }
  assert (TIME : forall ns, forall phi, holds (write meta ns rho) (time_check kp k phi) <-> ((match kp with Some z => rho z = write meta ns rho k | None => True end) /\ holds (write meta ns rho) phi)).
  { intros ns phi. destruct kp as [z | ]; [ | simpl time_check; tauto].
    unfold time_check. rewrite holds_con. change (holds _ (Eqn_frm _ _)) with (write meta ns rho k = write meta ns rho z).
    assert (IN : List.In z used) by now unfold used, trace_vars; rewrite !List.in_app_iff; simpl; tauto.
    unfold meta. rewrite fresh_agree with (x := z) by exact IN. intuition congruence.
  }
  rewrite holds_exists_block. split.
  - intros CODE NO. apply CODE. intros (ns & SIZE & SAT).
    rewrite TIME, !holds_con, !holds_nonnegative in SAT. destruct SAT as (MATCH & (K & M & N) & CHECK).
    set (eta := write meta ns rho) in *.
    set (len := Z.to_nat (eta k)).
    assert (EQ : eta k = Z.of_nat len) by now unfold len; lia.
    rewrite loop_checks_spec with (len := len) (m := eta (S k)) (n := eta (S (S k))) in CHECK by easy.
    destruct CHECK as (FIRST & LAST & EXIT & STEPS).
    pose proof (PRESERVE ns) as (U & V). fold eta in U, V. rewrite U, INPUT in FIRST. rewrite V in LAST.
    assert (OBS : time_matches kp rho len) by now unfold time_matches; rewrite <- EQ; exact MATCH.
    eapply decode_counted_loop; [exact FIRST | | exact STEPS | ].
    + intros t READ. assert (OUT : read vs eta = read xs t) by now rewrite V, LAST.
      now rewrite <- guard_spec with (xs := xs) (us := vs) (rho := eta).
    + intros REACH. apply NO. exists len. now rewrite LAST.
  - intros NN NO. apply NN. intros (len & OBS & [t RUN FINAL]).
    obtain (m & n & M & N & FIRST & LAST & EXIT & STEPS) with INCL RUN by encode_counted_loop.
    set (ns := [Z.of_nat len; m; n]). set (eta := write meta ns rho).
    pose proof (fresh_read rho used 3 ns eq_refl) as VALUES.
    change ([eta k; eta (S k); eta (S (S k))] = [Z.of_nat len; m; n]) in VALUES.
    injection VALUES as EK EM EN. pose proof (PRESERVE ns) as (U & V). fold eta in U, V.
    assert (OUT : read vs eta = read xs t) by now rewrite V.
    apply NO. exists ns. split; [reflexivity | ]. rewrite TIME, !holds_con, !holds_nonnegative. fold eta.
    split; [now rewrite EK | ]. split; [lia | ].
    rewrite loop_checks_spec with (len := len) (m := m) (n := n) by assumption.
    rewrite guard_spec with (s := t) by assumption. rewrite U, INPUT, V, <- FINAL. tauto.
Qed.

Definition run_loop : list ivar -> list ivar -> frm L_Z :=
  run_with_time None.

Lemma run_loop_spec
  (INCL : List.incl (vars C) xs)
  : represents xs (CWhile b C) run_loop.
Proof.
  intros us vs rho s INLEN OUTLEN INPUT. unfold run_loop.
  rewrite run_with_time_spec with (s := s) by assumption. split; intros NN NO; apply NN.
  - intros (len & _ & [t ITER LAST]). apply NO. exists t; [now apply loop_iterations_exec with (n := len) | exact LAST].
  - intros [t RUN LAST]. obtain (len & ITER) with RUN by exec_loop_iterations.
    apply NO. exists len. split; [exact I | now exists t].
Qed.

Definition run_count_raw (us : list ivar) (vs : list ivar) (kp : ivar) : frm L_Z :=
  run_with_time (Some kp) us vs.

Lemma run_count_raw_spec (us : list ivar) (vs : list ivar) (kp : ivar) (rho : state) (s : state) (len : nat)
  (INCL : List.incl (vars C) xs)
  (INLEN : List.length us = l)
  (OUTLEN : List.length vs = l)
  (INPUT : read us rho = read xs s)
  (TIME : rho kp = Z.of_nat len)
  : holds rho (run_count_raw us vs kp) <-> ~ ~ count_reach len s (read vs rho).
Proof.
  unfold run_count_raw. rewrite run_with_time_spec with (s := s) by assumption.
  simpl time_matches. split; intros NN NO; apply NN.
  - intros (len' & EQ & REACH). replace len' with len in REACH by lia. contradiction.
  - intros REACH. apply NO. now exists len.
Qed.

End ROWS.

Fixpoint equations (vs : list ivar) (ts : list (trm L_Z)) {struct vs} : frm L_Z :=
  match vs, ts with
  | v :: vs', t :: ts' => Con_frm (Eqn_frm (Var_trm v) t) (equations vs' ts')
  | _, _ => Neg_frm Bot_frm
  end.

Lemma equations_spec (vs : list ivar) (ts : list (trm L_Z)) (rho : state)
  (LEN : List.length vs = List.length ts)
  : holds rho (equations vs ts) <-> read vs rho = List.map (value rho) ts.
Proof.
  revert ts LEN. induction vs as [ | v vs IH]; intros [ | t ts] LEN; try discriminate.
  - split; [reflexivity | ]. intros _ NO. apply NO. intros d. reflexivity.
  - injection LEN as LEN. cbn [equations List.map]. rewrite holds_con, IH by assumption.
    change (holds rho (Eqn_frm _ _)) with (rho v = value rho t).
    change (read (v :: vs) rho) with (rho v :: read vs rho). split.
    + intros (-> & ->). reflexivity.
    + intros EQ. injection EQ as EQ EQ'. now split.
Qed.

Definition assigned (xs : list ivar) (us : list ivar) (x : ivar) (e : aexp) (y : ivar) : trm L_Z :=
  if B.decide (y = x) then subst_trm (rename xs us) (tr_aexp e) else rename xs us y.

Lemma assigned_spec (xs : list ivar) (us : list ivar) (x : ivar) (e : aexp) (rho : state) (s : state)
  (FV : List.incl (fvs_trm (tr_aexp e)) xs)
  (INPUT : read us rho = read xs s)
  : List.map (value rho) (List.map (assigned xs us x e) xs) = read xs (update x (aeval s e) s).
Proof.
  rewrite List.map_map. apply List.map_ext_in. intros y IN.
  unfold assigned, update, upd_env, value. destruct (B.decide (y = x)).
  - rewrite rename_trm with (s := s) by assumption. apply interpret_tr_aexp.
  - exact (rename_agree xs us rho s INPUT y IN).
Qed.

Definition run_seq (xs : list ivar) (R : list ivar -> list ivar -> frm L_Z) (R' : list ivar -> list ivar -> frm L_Z) (us : list ivar) (vs : list ivar) : frm L_Z :=
  let ws := fresh (us ++ vs) (List.length xs) in
  exists_block (Con_frm (R us ws) (R' ws vs)) ws.

Lemma run_seq_spec (xs : list ivar) (C : cmd) (C' : cmd) (R : list ivar -> list ivar -> frm L_Z) (R' : list ivar -> list ivar -> frm L_Z)
  (FIRST : represents xs C R)
  (SECOND : represents xs C' R')
  : represents xs (CSeq C C') (run_seq xs R R').
Proof.
  unfold represents in *. intros us vs rho s U V INPUT. unfold run_seq.
  set (ws := fresh (us ++ vs) (List.length xs)). assert (W : List.length ws = List.length xs) by apply fresh_length.
  assert (PRESERVE : forall ns, read us (write ws ns rho) = read xs s /\ read vs (write ws ns rho) = read vs rho).
  { intros ns. rewrite <- INPUT. split; apply read_outside; intros x IN; apply fresh_outside; rewrite List.in_app_iff; tauto. }
  rewrite holds_exists_block, W. split.
  - intros SAT NO. apply SAT. intros (ns & LEN & BOTH). pose proof (PRESERVE ns) as (LEFT & RIGHT).
    rewrite holds_con, FIRST with (s := s) in BOTH by assumption. destruct BOTH as (RUN & RUN').
    apply RUN. intros [t STEP EQ]. symmetry in EQ. rewrite SECOND with (s := t), RIGHT in RUN' by assumption.
    apply RUN'. intros [t' STEP' EQ']. apply NO. exists t'; [now apply exec_seq with (sigma := t) | exact EQ'].
  - intros EX NO. apply EX. intros [t' RUN EQ]. inv RUN.
    pose proof (PRESERVE (read xs sigma)) as (LEFT & RIGHT).
    pose proof (read_length xs sigma) as LEN. obtain MID with LEN by (fresh_read rho (us ++ vs)).
    apply NO. exists (read xs sigma). split; [apply read_length | ].
    rewrite holds_con, FIRST with (s := s), SECOND with (s := sigma), RIGHT by assumption.
    split; intros NEG; apply NEG; [now exists sigma | now exists t'].
Qed.

Definition run_if (xs : list ivar) (b : bexp) (R : list ivar -> list ivar -> frm L_Z) (R' : list ivar -> list ivar -> frm L_Z) (us : list ivar) (vs : list ivar) : frm L_Z :=
  Con_frm (Imp_frm (guard xs b us) (R us vs)) (Imp_frm (Neg_frm (guard xs b us)) (R' us vs)).

Lemma run_if_spec (xs : list ivar) (b : bexp) (C : cmd) (C' : cmd) (R : list ivar -> list ivar -> frm L_Z) (R' : list ivar -> list ivar -> frm L_Z)
  (FV : List.incl (fvs_frm (tr_bexp b)) xs)
  (LEFT : represents xs C R)
  (RIGHT : represents xs C' R')
  : represents xs (CIf b C C') (run_if xs b R R').
Proof.
  unfold represents in *. intros us vs rho s U V INPUT. unfold run_if.
  rewrite holds_con, !holds_imp, holds_neg, guard_spec with (s := s), LEFT with (s := s), RIGHT with (s := s) by assumption.
  split.
  - intros (IF & ELSE) NO. destruct (beval_dec s b) as [TRUE | FALSE].
    + apply IF; [exact TRUE | ]. intros [t RUN EQ]. apply NO. exists t; [now apply exec_if_true | exact EQ].
    + apply ELSE; [exact FALSE | ]. intros [t RUN EQ]. apply NO. exists t; [now apply exec_if_false | exact EQ].
  - intros EX. split; intros G NO; apply EX; intros [t RUN EQ]; inv RUN; try contradiction; apply NO; now exists t.
Qed.

Section RUN_RAW.

Context (xs : list ivar).

Fixpoint run_raw (C : cmd) {struct C} : list ivar -> list ivar -> frm L_Z :=
  match C with
  | CSeq C1 C2 => run_seq xs (run_raw C1) (run_raw C2)
  | CAssign x e => fun us => fun vs => equations vs (List.map (assigned xs us x e) xs)
  | CIf b C1 C2 => run_if xs b (run_raw C1) (run_raw C2)
  | CWhile b C1 => run_loop xs b (run_raw C1)
  | CSkip => fun us => fun vs => equations vs (List.map Var_trm us)
  end.

End RUN_RAW.

Lemma run_raw_spec (xs : list ivar) (C : cmd)
  (NODUP : List.NoDup xs)
  (INCL : List.incl (vars C) xs)
  : represents xs C (run_raw xs C).
Proof.
  induction C as [C IH C' IH' | x e | b C IH C' IH' | b C IH | ]; cbn [vars run_raw] in *.
  - obtain (LEFT & RIGHT) with INCL by List.incl_app_inv. apply run_seq_spec; auto.
  - intros us vs rho s U V INPUT. assert (FV : List.incl (fvs_trm (tr_aexp e)) xs).
    { intros y IN. apply INCL. now right. }
    rewrite equations_spec by now rewrite List.length_map. rewrite assigned_spec with (s := s) by assumption. split.
    + intros EQ NO. apply NO. exists (update x (aeval s e) s); [econs | now symmetry].
    + intros EX. destruct (List.list_eq_dec Z.eq_dec (read vs rho) (read xs (update x (aeval s e) s))) as [EQ | NE]; [exact EQ | ].
      exfalso. apply EX. intros [t RUN EQ]. inv RUN. congruence.
  - obtain (FV & CMDS) with INCL by List.incl_app_inv. obtain (LEFT & RIGHT) with CMDS by List.incl_app_inv. apply run_if_spec; auto.
  - obtain (FV & BODY) with INCL by List.incl_app_inv. apply run_loop_spec; auto.
  - intros us vs rho s U V INPUT. rewrite equations_spec by now rewrite List.length_map, U.
    rewrite List.map_map. change (List.map _ us) with (read us rho). rewrite INPUT. split.
    + intros EQ NO. apply NO. exists s; [econs | now symmetry].
    + intros EX. destruct (List.list_eq_dec Z.eq_dec (read vs rho) (read xs s)) as [EQ | NE]; [exact EQ | ].
      exfalso. apply EX. intros [t RUN EQ]. inv RUN. congruence.
Qed.

(** Restrict free variables to the two exposed tuples. Bound names are
    regenerated by capture-avoiding substitution. *)
Definition project (xs : list ivar) : subst L_Z :=
  fun x => if List.in_dec ivar_hasEqDec x xs then Var_trm x else ZLit 0%Z.

Lemma project_fv (xs : list ivar) (phi : frm L_Z)
  : List.incl (fvs_frm (subst_frm (project xs) phi)) xs.
Proof.
  intros x FREE. rewrite fv_is_free_in_frm, <- free_in_frm_wrt_iff in FREE.
  destruct FREE as (y & _ & FREE). unfold project in FREE. destruct (List.in_dec ivar_hasEqDec y xs); simpl in FREE; [ | discriminate].
  now rewrite <- fv_is_free_in_trm in FREE; simpl in FREE; destruct FREE as [FREE | []]; subst.
Qed.

Lemma read_project (xs : list ivar) (us : list ivar) (rho : state)
  (INCL : List.incl us xs)
  : read us (compose (value rho) (project xs)) = read us rho.
Proof.
  rewrite read_agree. intros x IN. unfold compose, project. destruct (List.in_dec ivar_hasEqDec x xs); [reflexivity | ].
  exfalso. now apply n, INCL.
Qed.

Definition run_frm (xs : list ivar) (C : cmd) (us : list ivar) (vs : list ivar) : frm L_Z :=
  subst_frm (project (us ++ vs)) (run_raw xs C us vs).

Corollary run_frm_fv (xs : list ivar) (C : cmd) (us : list ivar) (vs : list ivar)
  : List.incl (fvs_frm (run_frm xs C us vs)) (us ++ vs).
Proof.
  apply project_fv.
Qed.

Theorem run_frm_spec (xs : list ivar) (C : cmd) (us : list ivar) (vs : list ivar) (rho : state) (s : state)
  (NODUP : List.NoDup xs)
  (INCL : List.incl (vars C) xs)
  (U : List.length us = List.length xs)
  (V : List.length vs = List.length xs)
  (INPUT : read us rho = read xs s)
  : holds rho (run_frm xs C us vs) <-> ~ ~ Reach xs C s (read vs rho).
Proof.
  unfold run_frm. rewrite holds_subst. obtain RAW with NODUP INCL by run_raw_spec.
  unfold represents in RAW.
  assert (LEFT : read us (compose (value rho) (project (us ++ vs))) = read xs s).
  { rewrite read_project by apply List.incl_appl, List.incl_refl. exact INPUT. }
  rewrite RAW with (s := s) by assumption. now rewrite read_project by apply List.incl_appr, List.incl_refl.
Qed.

Corollary run_frm_intro (xs : list ivar) (C : cmd) (us : list ivar) (vs : list ivar) (rho : state) (s : state) (t : state)
  (NODUP : List.NoDup xs)
  (INCL : List.incl (vars C) xs)
  (U : List.length us = List.length xs)
  (V : List.length vs = List.length xs)
  (INPUT : read us rho = read xs s)
  (RUN : exec C s t)
  (OUTPUT : read xs t = read vs rho)
  : holds rho (run_frm xs C us vs).
Proof.
  rewrite run_frm_spec with (s := s) by assumption. intros NO. apply NO. now exists t.
Qed.

Corollary run_frm_elim (xs : list ivar) (C : cmd) (us : list ivar) (vs : list ivar) (rho : state) (s : state) (D : Prop)
  (NODUP : List.NoDup xs)
  (INCL : List.incl (vars C) xs)
  (U : List.length us = List.length xs)
  (V : List.length vs = List.length xs)
  (INPUT : read us rho = read xs s)
  (SAT : holds rho (run_frm xs C us vs))
  (STABLE : ~ ~ D -> D)
  (CONT : forall t, exec C s t -> read xs t = read vs rho -> D)
  : D.
Proof.
  rewrite run_frm_spec with (s := s) in SAT by assumption.
  apply STABLE. intros NO. apply SAT. intros [t RUN OUT]. apply NO. now apply CONT with (t := t).
Qed.

Definition observed (C : cmd) (Q : frm L_Z) : list ivar :=
  List.nodup ivar_hasEqDec (vars C ++ fvs_frm Q).

Corollary observed_spec (C : cmd) (Q : frm L_Z)
  : List.NoDup (observed C Q) /\ List.incl (vars C) (observed C Q) /\ List.incl (fvs_frm Q) (observed C Q).
Proof.
  unfold observed. split; [apply List.NoDup_nodup | ]. split; intros x IN; rewrite List.nodup_In, List.in_app_iff; tauto.
Qed.

Definition wp_frm (C : cmd) (Q : frm L_Z) : frm L_Z :=
  let xs := observed C Q in
  let vs := fresh xs (List.length xs) in
  close_ivars (Imp_frm (run_frm xs C xs vs) (subst_frm (rename xs vs) Q)) vs.

Lemma close_ivars_fv (xs : list ivar) (phi : frm L_Z) (x : ivar)
  (FREE : is_free_in_frm x (close_ivars phi xs) = true)
  : is_free_in_frm x phi = true /\ ~ List.In x xs.
Proof.
  induction xs as [ | y xs IH]; simpl in *; [tauto | ].
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, PeanoNat.Nat.eqb_neq in FREE. intuition congruence.
Qed.

Lemma wp_frm_fv (C : cmd) (Q : frm L_Z)
  : List.incl (fvs_frm (wp_frm C Q)) (observed C Q).
Proof.
  unfold wp_frm. set (xs := observed C Q). set (vs := fresh xs (List.length xs)).
  intros x FREE. rewrite fv_is_free_in_frm in FREE. obtain (IN & OUT) with FREE by close_ivars_fv.
  clear FREE. rewrite is_free_in_frm_unfold, Bool.orb_true_iff in IN. destruct IN as [RUN | POST].
  - rewrite <- fv_is_free_in_frm in RUN. apply run_frm_fv in RUN. rewrite List.in_app_iff in RUN. tauto.
  - rewrite <- free_in_frm_wrt_iff in POST. destruct POST as (y & FV & FREE).
    rewrite <- fv_is_free_in_frm in FV. pose proof (observed_spec C Q) as (_ & _ & SUB). apply SUB in FV. fold xs in FV.
    obtain (i & INDEX) with FV by list_index_complete. obtain NTH with INDEX by list_index_sound.
    unfold rename in FREE. rewrite INDEX in FREE. rewrite <- fv_is_free_in_trm in FREE; simpl in FREE; destruct FREE as [FREE | []].
    exfalso. apply OUT. subst x. apply List.nth_In. unfold vs. rewrite fresh_length. rewrite <- List.nth_error_Some. congruence.
Qed.

Theorem wp_frm_spec (C : cmd) (Q : frm L_Z) (rho : state)
  : holds rho (wp_frm C Q) <-> rho \in Wp C (denote Q).
Proof.
  pose proof (observed_spec C Q) as (NODUP & INCL & FV).
  unfold wp_frm. set (xs := observed C Q) in *. set (vs := fresh xs (List.length xs)).
  assert (V : List.length vs = List.length xs) by apply fresh_length.
  assert (U : forall ns, read xs (write vs ns rho) = read xs rho).
  { intros ns. rewrite read_agree. apply fresh_agree. }
  rewrite holds_all_block, V. split.
  - intros ALL t RUN. pose proof (read_length xs t) as LEN. obtain STEP with LEN by ALL.
    obtain OUT with LEN by (fresh_read rho xs).
    rewrite holds_imp, rename_frm with (s := t) in STEP by assumption.
    apply STEP. now apply run_frm_intro with (s := rho) (t := t).
  - intros WP ns LEN. rewrite holds_imp. intros SAT.
    apply run_frm_elim with (xs := xs) (C := C) (us := xs) (vs := vs) (rho := write vs ns rho) (s := rho); try assumption; [reflexivity | apply U | apply holds_stable | ].
    intros t RUN EQ. symmetry in EQ. rewrite rename_frm with (s := t) by assumption. now apply WP.
Qed.

End SmallLangEncoding.

Module SmallLangCompleteness.

Import SmallLang.
Import SmallLangEncoding.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Fixpoint annotate (C : cmd) (Q : frm L_Z) {struct C} : acmd :=
  match C with
  | CSeq C1 C2 =>
    let A2 := annotate C2 Q in
    ASeq (annotate C1 (awp A2 Q)) A2
  | CAssign x e => AAssign x e
  | CIf b C1 C2 => AIf b (annotate C1 Q) (annotate C2 Q)
  | CWhile b C1 =>
    let inv_ := wp_frm (CWhile b C1) Q in
    AWhile b inv_ (annotate C1 inv_)
  | CSkip => ASkip
  end.

Corollary annotate_seq (C : cmd) (C' : cmd) (Q : frm L_Z)
  : annotate (CSeq C C') Q = ASeq (annotate C (awp (annotate C' Q) Q)) (annotate C' Q).
Proof.
  reflexivity.
Qed.

Corollary annotate_assign (x : ivar) (e : aexp) (Q : frm L_Z)
  : annotate (CAssign x e) Q = AAssign x e.
Proof.
  reflexivity.
Qed.

Corollary annotate_if (b : bexp) (C : cmd) (C' : cmd) (Q : frm L_Z)
  : annotate (CIf b C C') Q = AIf b (annotate C Q) (annotate C' Q).
Proof.
  reflexivity.
Qed.

Corollary annotate_while (b : bexp) (C : cmd) (Q : frm L_Z)
  : let inv_ := wp_frm (CWhile b C) Q in annotate (CWhile b C) Q = AWhile b inv_ (annotate C inv_).
Proof.
  reflexivity.
Qed.

Corollary annotate_skip (Q : frm L_Z)
  : annotate CSkip Q = ASkip.
Proof.
  reflexivity.
Qed.

Corollary wp_frm_exact (C : cmd) (Q : frm L_Z)
  : denote (wp_frm C Q) == Wp C (denote Q).
Proof.
  intros rho. apply wp_frm_spec.
Qed.

Lemma wp_frm_seq (C : cmd) (C' : cmd) (Q : frm L_Z)
  : denote (wp_frm (CSeq C C') Q) == Wp C (denote (wp_frm C' Q)).
Proof.
  intros rho. rewrite wp_frm_exact, Wp_seq. split; intros PRE t RUN.
  - rewrite wp_frm_exact. now apply PRE.
  - rewrite <- wp_frm_exact. now apply PRE.
Qed.

Corollary wp_frm_assign (x : ivar) (e : aexp) (Q : frm L_Z)
  : denote (wp_frm (CAssign x e) Q) == denote (assign_subst x e Q).
Proof.
  intros rho. rewrite wp_frm_exact, Wp_assign. symmetry. apply holds_assign_subst.
Qed.

Lemma wp_frm_if (b : bexp) (C : cmd) (C' : cmd) (Q : frm L_Z)
  : denote (wp_frm (CIf b C C') Q) == denote (Con_frm (Imp_frm (tr_bexp b) (wp_frm C Q)) (Imp_frm (Neg_frm (tr_bexp b)) (wp_frm C' Q))).
Proof.
  intros rho. rewrite wp_frm_exact, Wp_if. unfold E.In, denote.
  now rewrite holds_con, !holds_imp, holds_neg, holds_tr_bexp, !wp_frm_spec.
Qed.

Lemma wp_frm_while (b : bexp) (C : cmd) (Q : frm L_Z)
  : denote (wp_frm (CWhile b C) Q) == loop_step b C (denote Q) (denote (wp_frm (CWhile b C) Q)).
Proof.
  intros rho. rewrite wp_frm_exact at 1. rewrite Wp_while_unfold. split; intros (EXIT & STEP); split; [exact EXIT | | exact EXIT | ].
  - intros TRUE t RUN. rewrite wp_frm_exact. now apply STEP.
  - intros TRUE t RUN. rewrite <- wp_frm_exact. now apply STEP.
Qed.

Corollary wp_frm_skip (Q : frm L_Z)
  : denote (wp_frm CSkip Q) == denote Q.
Proof.
  intros rho. now rewrite wp_frm_exact, Wp_skip.
Qed.

Theorem annotate_spec (C : cmd) (Q : frm L_Z)
  : erase (annotate C Q) = C /\ vc_ok (annotate C Q) Q /\ denote (awp (annotate C Q) Q) == Wp C (denote Q).
Proof.
  revert Q. induction C as [C IH C' IH' | x e | b C IH C' IH' | b C IH | ]; intros Q; cbn [annotate erase awp].
  - pose proof (IH' Q) as (ERASE' & OK' & WP').
    pose proof (IH (awp (annotate C' Q) Q)) as (ERASE & OK & WP).
    rewrite ERASE, ERASE'. splits; [reflexivity | | ].
    + unfold vc_ok. cbn [vc]. rewrite List.Forall_app. now split.
    + intros rho. rewrite WP, Wp_seq. split; intros PRE t RUN.
      * rewrite <- WP'. now apply PRE.
      * rewrite WP'. now apply PRE.
  - splits; [reflexivity | econs | ]. intros rho. rewrite Wp_assign. apply holds_assign_subst.
  - pose proof (IH Q) as (ERASE & OK & WP). pose proof (IH' Q) as (ERASE' & OK' & WP').
    rewrite ERASE, ERASE'. splits; [reflexivity | | ].
    + unfold vc_ok. cbn [vc]. rewrite List.Forall_app. now split.
    + intros rho. rewrite Wp_if. unfold E.In at 2. cbn beta. rewrite <- WP, <- WP'. unfold E.In, denote. now rewrite holds_con, !holds_imp, holds_neg, holds_tr_bexp.
  - set (inv_ := wp_frm (CWhile b C) Q). pose proof (IH inv_) as (ERASE & OK & WP).
    rewrite ERASE. splits; [reflexivity | | apply wp_frm_exact].
    unfold vc_ok. cbn [vc]. rewrite !List.Forall_cons_iff. splits; [ | | exact OK].
    + rewrite T_Z_proves_iff. intros rho. rewrite holds_imp, holds_con, holds_tr_bexp. unfold inv_.
      rewrite wp_frm_spec, Wp_while_unfold. intros ((_ & STEP) & TRUE).
      change (rho \in denote (awp (annotate C inv_) inv_)). rewrite WP. intros t RUN. unfold E.In, denote, inv_. rewrite wp_frm_spec. now apply STEP.
    + rewrite T_Z_proves_iff. intros rho. rewrite holds_imp, holds_con, holds_neg, holds_tr_bexp.
      unfold inv_. rewrite wp_frm_spec, Wp_while_unfold. intros ((EXIT & _) & FALSE). now apply EXIT.
  - splits; [reflexivity | econs | ]. symmetry. apply Wp_skip.
Qed.

Lemma annotate_entry (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (VALID : denote P \subseteq Wp C (denote Q))
  : FolTheory.ofTheory T_Z ⊢ Imp_frm P (awp (annotate C Q) Q).
Proof.
  pose proof (annotate_spec C Q) as (_ & _ & WP).
  rewrite T_Z_proves_iff. intros rho. rewrite holds_imp. intros PRE. change (rho \in denote (awp (annotate C Q) Q)). rewrite WP. now apply VALID.
Qed.

Theorem cook_relative_completeness (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (VALID : denote P \subseteq Wp C (denote Q))
  : hoare P C Q.
Proof.
  pose proof (annotate_spec C Q) as (ERASE & OK & _).
  rewrite <- ERASE. apply vc_hoare; [exact OK | now apply annotate_entry].
Qed.

Corollary hoare_iff_Wp (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : hoare P C Q <-> denote P \subseteq Wp C (denote Q).
Proof.
  split; [apply hoare_Wp | apply cook_relative_completeness].
Qed.

Theorem wp_frm_is_wp (C : cmd) (Q : frm L_Z)
  : is_wp C Q (wp_frm C Q).
Proof.
  intros P. rewrite hoare_iff_Wp, T_Z_proves_iff. split; intros H rho; pose proof (H rho) as STEP.
  - rewrite holds_imp, wp_frm_spec. exact STEP.
  - rewrite holds_imp, wp_frm_spec in STEP. exact STEP.
Qed.

Lemma is_wp_unique (C : cmd) (Q : frm L_Z) (W : frm L_Z) (W' : frm L_Z)
  (LEFT : is_wp C Q W)
  (RIGHT : is_wp C Q W')
  : FolTheory.ofTheory T_Z ⊢ Iff_frm W W'.
Proof.
  unfold is_wp in *.
  assert (FIRST : FolTheory.ofTheory T_Z ⊢ Imp_frm W W').
  { rewrite <- RIGHT, LEFT, T_Z_proves_iff. intros rho. rewrite holds_imp. auto. }
  assert (SECOND : FolTheory.ofTheory T_Z ⊢ Imp_frm W' W).
  { rewrite <- LEFT, RIGHT, T_Z_proves_iff. intros rho. rewrite holds_imp. auto. }
  rewrite T_Z_proves_iff in *. intros rho. unfold Iff_frm. rewrite holds_con. auto.
Qed.

Theorem hoare_iff_exists_annotation (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : hoare P C Q <-> (exists A : acmd, erase A = C /\ vc_ok A Q /\ FolTheory.ofTheory T_Z ⊢ Imp_frm P (awp A Q)).
Proof.
  split.
  - intros DER. pose proof (annotate_spec C Q) as (ERASE & OK & _).
    exists (annotate C Q). splits; [exact ERASE | exact OK | ]. now apply annotate_entry, hoare_Wp.
  - intros (A & <- & OK & ENTRY). now apply vc_hoare.
Qed.

Definition Init (xs : list ivar) (rho : state) : frm L_Z :=
  equations xs (List.map (fun x => ZLit (rho x)) xs).

Lemma Init_spec (xs : list ivar) (rho : state) (sigma : state)
  : holds sigma (Init xs rho) <-> agree xs sigma rho.
Proof.
  unfold Init. rewrite equations_spec by now rewrite List.length_map.
  rewrite List.map_map. apply read_agree.
Qed.

Theorem hoare_from_state_iff (rho : state) (C : cmd) (Q : frm L_Z)
  : (hoare (Init (observed C Q) rho) C Q <-> rho \in Wp C (denote Q)) /\ (rho \in Wp C (denote Q) <-> Z_sentence_at rho (wp_frm C Q) \in T_Z).
Proof.
  split; [ | now rewrite Z_sentence_at_in_Th_iff, wp_frm_spec].
  pose proof (observed_spec C Q) as (_ & INCL & FV). rewrite hoare_iff_Wp. split.
  - intros WP. apply WP. unfold E.In, denote. rewrite Init_spec. now intros x IN.
  - intros WP sigma PRE sigma' RUN. change (holds sigma (Init (observed C Q) rho)) in PRE. rewrite Init_spec in PRE.
    obtain (t & RUN' & EQ) with INCL PRE RUN by exec_agree.
    assert (SAT : holds sigma' Q <-> holds t Q).
    { apply interpret_frm_ext. intros x FREE. apply EQ, FV. now rewrite fv_is_free_in_frm. }
    change (holds sigma' Q). rewrite SAT. now apply WP.
Qed.

End SmallLangCompleteness.
