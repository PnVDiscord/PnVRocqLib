Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoSchema.
Require Import PnV.Godel.PeanoLanguage.
Require Import PnV.Godel.FolCoding.
Require Import PnV.Godel.FolSyntaxCoding.
Require Import PnV.System.FolFramework.

Import ListNotations.
Import InternalSyntax.
Import FolNotations.

(** * Numerical certificates for schema applications

    [FolSchemaCoding] turns a primitive recursive checker of a core theory into
    a checker of a schema theory up to alpha equivalence. [PeanoSchemaCoding]
    instantiates it for [PeanoSchema.PA] and compiles schema applications to
    axiom witnesses and AXM proof nodes. *)

Module FolSchemaCoding.

#[local] Infix "\in" := E.In.
#[local] Hint Resolve isPR2_node2 : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_; _])) => simple eapply isPR2_compose with (f := fun a => fun b => node tag [a; b]) : pr.

(** [close_code ws c] prefixes the code [c] with a universal quantifier for
    each variable of the list code [ws], as [close_ivars] does. *)
Definition close_code (ws : nat) (c : nat) : nat :=
  lrec (n := 1) V.head (fun x => fun _ => fun r => fun _ => node 9 [x; r]) ws (VCons 0 c VNil).

Lemma close_code_isPR
  : isPR2 close_code.
Proof.
  unfold isPR2, close_code. eapply isPR_ext with (f := fun v => lrec (n := 1) (fun v' => V.head v') (fun x => fun _ => fun r => fun _ => node 9 [x; r]) (V.head v) (V.tail v)).
  - apply isPR_lrec; auto 30 with pr.
  - introVCons ws v. revert v. introVCons c v. revert v. introVNil. reflexivity.
Defined.

Lemma close_code_spec {L : language} (C : FolCoding.syntax L) (ws : list ivar) (p : frm L)
  : close_code (encode_list id ws) (C.(FolCoding.code_frm) p) = C.(FolCoding.code_frm) (close_ivars p ws).
Proof.
  induction ws as [ | x ws IH].
  - unfold close_code. now rewrite lrec_nil.
  - unfold close_code in *. rewrite encode_list_cons, lrec_cons. simpl close_ivars.
    rewrite FolCoding.code_frm_All. now rewrite IH.
Qed.

(** A registry compiles schema applications to a primitive recursive core
    checker. Completeness is only required up to alpha equivalence. The public
    checker below checks the missing normalization and readback certificates;
    it recognizes the actual schema theory, including its alpha variants.
    Effective side conditions belong to the core checker's contract. *)
Section REGISTRY.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context (C : FolCoding.syntax L).
Context (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)).

#[projections(primitive)]
Record registry : Type :=
  { core_theory : FolTheory.Theory L
  ; core_axiomatization : FolCoding.axiomatization C core_theory
  ; core_sound : forall p : frm L, p \in FolTheory.ofTheory core_theory -> p \in FolTheory.ofTheory (SchemaTheory.theory Ss)
  ; core_complete : forall p : frm L, p \in FolTheory.ofTheory (SchemaTheory.theory Ss) -> exists p' : frm L, p' \in FolTheory.ofTheory core_theory /\ p' ≡ p
  } as R.

End REGISTRY.

#[global] Arguments registry {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} (C) (Ss).
#[global] Arguments core_theory {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {C} {Ss}.
#[global] Arguments core_axiomatization {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {C} {Ss}.
#[global] Arguments core_sound {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {C} {Ss}.
#[global] Arguments core_complete {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {C} {Ss}.

Section CHECKER.

Context {L : language} (C : FolCoding.syntax L).

Definition normal_check : nat -> nat -> nat -> bool :=
  C.(FolCoding.subst_check) 0 (C.(FolCoding.code_trm) (Var_trm 0)).

Lemma normal_check_sound (p : frm L) (c : nat) (tr : nat)
  (CHECK : normal_check (C.(FolCoding.code_frm) p) c tr = true)
  : c = C.(FolCoding.code_frm) (subst_frm nil_subst p).
Proof.
  unfold normal_check in CHECK. obtain EQ with CHECK by FolCoding.subst_check_sound.
  rewrite trivial_subst in EQ. exact EQ.
Qed.

Lemma normal_check_complete (p : frm L)
  : exists tr : nat, normal_check (C.(FolCoding.code_frm) p) (C.(FolCoding.code_frm) (subst_frm nil_subst p)) tr = true.
Proof.
  pose proof (C.(FolCoding.subst_check_complete) 0 (Var_trm 0) p) as [tr CHECK].
  rewrite trivial_subst in CHECK. now exists tr.
Qed.

Corollary normal_check_isPR
  : isPR3 (fun c => fun c' => fun tr => Nat.b2n (normal_check c c' tr)).
Proof.
  unfold isPR3, normal_check. eapply isPR5_compose with (f := fun x => fun ct => fun cp => fun cr => fun tr => Nat.b2n (C.(FolCoding.subst_check) x ct cp cr tr)); [apply FolCoding.subst_check_isPR | | | | | ]; auto with pr.
Defined.

(** [w; c; n; tr; tr'] contains the core certificate, its formula code,
    the common canonical form and two checked normalization traces. *)
Definition certificate (w : nat) (c : nat) (n : nat) (tr : nat) (tr' : nat) : nat :=
  encode_list id [w; c; n; tr; tr'].

Definition check (core_check : nat -> nat -> bool) (w : nat) (c : nat) : bool :=
  core_check (lcode_nth w 0) (lcode_nth w 1) && C.(FolCoding.is_frm_code) c && normal_check (lcode_nth w 1) (lcode_nth w 2) (lcode_nth w 3) && normal_check c (lcode_nth w 2) (lcode_nth w 4).

Lemma check_isPR (core_check : nat -> nat -> bool)
  (PR : isPR2 (fun w => fun c => Nat.b2n (core_check w c)))
  : isPR2 (fun w => fun c => Nat.b2n (check core_check w c)).
Proof.
  unfold isPR2, check.
  eapply isPR_andb; [eapply isPR_andb | ].
  - eapply isPR_andb.
    + eapply isPR2_compose with (f := fun w => fun c => Nat.b2n (core_check w c)); [exact PR | auto with pr | auto with pr].
    + eapply isPR1_compose with (f := fun c => Nat.b2n (C.(FolCoding.is_frm_code) c)); [apply FolCoding.is_frm_code_isPR | auto with pr].
  - eapply isPR3_compose with (f := fun c => fun c' => fun tr => Nat.b2n (normal_check c c' tr)); [exact normal_check_isPR | auto with pr | auto with pr | auto with pr].
  - eapply isPR3_compose with (f := fun c => fun c' => fun tr => Nat.b2n (normal_check c c' tr)); [exact normal_check_isPR | auto with pr | auto with pr | auto with pr].
Defined.

Lemma check_sound (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (w : nat) (c : nat)
  (CHECK : check A.(FolCoding.ax_check) w c = true)
  : exists p : frm L, exists p' : frm L, C.(FolCoding.code_frm) p = c /\ p' \in FolTheory.ofTheory T /\ p' ≡ p.
Proof.
  unfold check in CHECK. repeat rewrite andb_true_iff in CHECK.
  destruct CHECK as (((CORE & FORMULA) & NORMAL) & NORMAL').
  assert (CORE' : exists w' : nat, A.(FolCoding.ax_check) w' (lcode_nth w 1) = true) by now exists (lcode_nth w 0).
  rewrite A.(FolCoding.ax_check_spec) in CORE'. destruct CORE' as (p' & CODE & IN).
  rewrite C.(FolCoding.is_frm_code_spec) in FORMULA. destruct FORMULA as (p & CODE').
  rewrite <- CODE in NORMAL. rewrite <- CODE' in NORMAL'.
  obtain EQ with NORMAL by normal_check_sound. obtain EQ' with NORMAL' by normal_check_sound.
  exists p, p'. splits; [exact CODE' | exact IN | ].
  rewrite alpha_equiv_iff_subst_nil_eq. apply C.(FolCoding.code_frm_inj). congruence.
Qed.

Lemma check_certificate (core_check : nat -> nat -> bool) (w : nat) (p : frm L) (p' : frm L) (tr : nat) (tr' : nat)
  (CORE : core_check w (C.(FolCoding.code_frm) p) = true)
  (ALPHA : p ≡ p')
  (NORMAL : normal_check (C.(FolCoding.code_frm) p) (C.(FolCoding.code_frm) (subst_frm nil_subst p)) tr = true)
  (NORMAL' : normal_check (C.(FolCoding.code_frm) p') (C.(FolCoding.code_frm) (subst_frm nil_subst p')) tr' = true)
  : check core_check (certificate w (C.(FolCoding.code_frm) p) (C.(FolCoding.code_frm) (subst_frm nil_subst p)) tr tr') (C.(FolCoding.code_frm) p') = true.
Proof.
  unfold check, certificate. repeat rewrite lcode_nth_encode. simpl List.nth.
  rewrite CORE, FolCoding.is_frm_code_complete, NORMAL. simpl.
  rewrite alpha_equiv_iff_subst_nil_eq in ALPHA. now rewrite ALPHA.
Qed.

Lemma check_complete (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (p : frm L) (p' : frm L)
  (IN : p \in FolTheory.ofTheory T)
  (ALPHA : p ≡ p')
  : exists w : nat, check A.(FolCoding.ax_check) w (C.(FolCoding.code_frm) p') = true.
Proof.
  assert (EX : exists p'' : frm L, C.(FolCoding.code_frm) p'' = C.(FolCoding.code_frm) p /\ p'' \in FolTheory.ofTheory T) by now exists p.
  rewrite <- A.(FolCoding.ax_check_spec) in EX. destruct EX as (w & CORE).
  pose proof (normal_check_complete p) as (tr & NORMAL).
  pose proof (normal_check_complete p') as (tr' & NORMAL').
  eexists. eapply check_certificate; [exact CORE | exact ALPHA | exact NORMAL | exact NORMAL'].
Qed.

End CHECKER.

#[global] Arguments certificate (w) (c) (n) (tr) (tr') : assert.

Section AXIOMATIZATION.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context (C : FolCoding.syntax L).
Context (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)).
Context (R : registry C Ss).

Lemma check_spec (c : nat)
  : (exists w : nat, check C R.(core_axiomatization).(FolCoding.ax_check) w c = true) <-> (exists p : frm L, C.(FolCoding.code_frm) p = c /\ p \in FolTheory.ofTheory (SchemaTheory.theory Ss)).
Proof.
  split.
  - intros (w & CHECK). obtain (p & p' & CODE & IN & ALPHA) with CHECK by check_sound.
    exists p. split; [exact CODE | ]. eapply SchemaTheory.ofTheory_alpha; [ | exact ALPHA].
    now apply R.(core_sound).
  - intros (p & <- & IN). obtain (p' & IN' & ALPHA) with IN by core_complete.
    eapply check_complete; [exact IN' | exact ALPHA].
Qed.

Definition axiomatization : FolCoding.axiomatization C (SchemaTheory.theory Ss) :=
  {|
    FolCoding.ax_check := check C R.(core_axiomatization).(FolCoding.ax_check);
    FolCoding.ax_check_isPR := check_isPR C R.(core_axiomatization).(FolCoding.ax_check) R.(core_axiomatization).(FolCoding.ax_check_isPR);
    FolCoding.ax_check_spec := check_spec
  |}.

End AXIOMATIZATION.

(** Generic syntax quotation supplies actual traces, so compiling a concrete
    application returns numerical data without extracting witnesses from Prop. *)
Definition normal_trace {L : language} (s : FolSyntaxCoding.signature L) : frm L -> nat :=
  FolSyntaxCoding.single_subst_trace s 0 (Var_trm 0).

Lemma normal_trace_check {L : language} (s : FolSyntaxCoding.signature L) (p : frm L)
  : normal_check (FolSyntaxCoding.syntax s) (FolSyntaxCoding.code_frm s p) (FolSyntaxCoding.code_frm s (subst_frm nil_subst p)) (normal_trace s p) = true.
Proof.
  change (FolSyntaxCoding.single_subst_check 0 (FolSyntaxCoding.code_trm s (Var_trm 0)) (FolSyntaxCoding.code_frm s p) (FolSyntaxCoding.code_frm s (subst_frm nil_subst p)) (FolSyntaxCoding.single_subst_trace s 0 (Var_trm 0) p) = true).
  rewrite <- trivial_subst with (x := 0) (p := p). apply FolSyntaxCoding.single_subst_trace_check.
Qed.

Definition compile {L : language} (s : FolSyntaxCoding.signature L) (w : nat) (p : frm L) (p' : frm L) : nat :=
  certificate w (FolSyntaxCoding.code_frm s p) (FolSyntaxCoding.code_frm s (subst_frm nil_subst p)) (normal_trace s p) (normal_trace s p').

Corollary compile_check {L : language} (s : FolSyntaxCoding.signature L) (core_check : nat -> nat -> bool) (w : nat) (p : frm L) (p' : frm L)
  (CORE : core_check w (FolSyntaxCoding.code_frm s p) = true)
  (ALPHA : p ≡ p')
  : check (FolSyntaxCoding.syntax s) core_check (compile s w p p') (FolSyntaxCoding.code_frm s p') = true.
Proof.
  eapply check_certificate; [exact CORE | exact ALPHA | apply normal_trace_check | apply normal_trace_check].
Qed.

End FolSchemaCoding.

Module PeanoSchemaCoding.

#[local] Infix "\in" := E.In.
#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.

Definition function_code (f : arith_function_symbols) : nat :=
  match f with
  | Succ_sym => 0
  | Plus_sym => 1
  | Mult_sym => 2
  end.

Definition constant_code (c : arith_constant_symbols) : nat :=
  0.

Definition relation_code (R : arith_relation_symbols) : nat :=
  0.

Definition function_arity (c : nat) : nat :=
  if c =? 0 then 1 else 2.

Corollary function_code_injective (f : arith_function_symbols) (f' : arith_function_symbols)
  (EQ : function_code f = function_code f')
  : f = f'.
Proof.
  destruct f; destruct f'; simpl in EQ; congruence.
Qed.

Corollary constant_code_injective (c : arith_constant_symbols) (c' : arith_constant_symbols)
  (EQ : constant_code c = constant_code c')
  : c = c'.
Proof.
  destruct c; destruct c'. reflexivity.
Qed.

Corollary relation_code_injective (R : arith_relation_symbols) (R' : arith_relation_symbols)
  (EQ : relation_code R = relation_code R')
  : R = R'.
Proof.
  destruct R; destruct R'. reflexivity.
Qed.

Lemma function_valid_spec (c : nat)
  : (c <? 3) = true <-> (exists f : arith_function_symbols, function_code f = c).
Proof.
  rewrite Nat.ltb_lt. split.
  - intros LT. destruct c as [ | [ | [ | c]]]; try lia.
    + exists Succ_sym. reflexivity.
    + exists Plus_sym. reflexivity.
    + exists Mult_sym. reflexivity.
  - intros (f & <-). destruct f; simpl; lia.
Qed.

Lemma constant_valid_spec (c : nat)
  : (c =? 0) = true <-> (exists c' : arith_constant_symbols, constant_code c' = c).
Proof.
  rewrite Nat.eqb_eq. split; intros EQ.
  - exists Zero_sym. symmetry. exact EQ.
  - destruct EQ as (c' & EQ). symmetry. exact EQ.
Qed.

Lemma relation_valid_spec (c : nat)
  : (c =? 0) = true <-> (exists R : arith_relation_symbols, relation_code R = c).
Proof.
  rewrite Nat.eqb_eq. split; intros EQ.
  - exists Lt_sym. symmetry. exact EQ.
  - destruct EQ as (R & EQ). symmetry. exact EQ.
Qed.

Corollary function_arity_spec (f : arith_function_symbols)
  : function_arity (function_code f) = arith_function_arity f.
Proof.
  destruct f; reflexivity.
Qed.

Corollary function_valid_isPR
  : isPR1 (fun c => Nat.b2n (c <? 3)).
Proof.
  unfold isPR1. auto 30 with pr.
Defined.

Corollary zero_valid_isPR
  : isPR1 (fun c => Nat.b2n (c =? 0)).
Proof.
  unfold isPR1. auto 30 with pr.
Defined.

Corollary function_arity_isPR
  : isPR1 function_arity.
Proof.
  unfold isPR1, function_arity. auto 30 with pr.
Defined.

Definition effective_functions : FolSyntaxCoding.symbols arith_function_symbols arith_function_arity :=
  {|
    FolSyntaxCoding.symbol_code := function_code;
    FolSyntaxCoding.symbol_code_inj := function_code_injective;
    FolSyntaxCoding.symbol_valid := fun c => c <? 3;
    FolSyntaxCoding.symbol_valid_spec := function_valid_spec;
    FolSyntaxCoding.symbol_valid_isPR := function_valid_isPR;
    FolSyntaxCoding.symbol_arity := function_arity;
    FolSyntaxCoding.symbol_arity_spec := function_arity_spec;
    FolSyntaxCoding.symbol_arity_isPR := function_arity_isPR
  |}.

Definition effective_constants : FolSyntaxCoding.symbols arith_constant_symbols (fun _ => 0) :=
  {|
    FolSyntaxCoding.symbol_code := constant_code;
    FolSyntaxCoding.symbol_code_inj := constant_code_injective;
    FolSyntaxCoding.symbol_valid := fun c => c =? 0;
    FolSyntaxCoding.symbol_valid_spec := constant_valid_spec;
    FolSyntaxCoding.symbol_valid_isPR := zero_valid_isPR;
    FolSyntaxCoding.symbol_arity := fun _ => 0;
    FolSyntaxCoding.symbol_arity_spec := fun _ => eq_refl;
    FolSyntaxCoding.symbol_arity_isPR := isPR1_const 0
  |}.

Definition effective_relations : FolSyntaxCoding.symbols arith_relation_symbols (fun _ => 2) :=
  {|
    FolSyntaxCoding.symbol_code := relation_code;
    FolSyntaxCoding.symbol_code_inj := relation_code_injective;
    FolSyntaxCoding.symbol_valid := fun c => c =? 0;
    FolSyntaxCoding.symbol_valid_spec := relation_valid_spec;
    FolSyntaxCoding.symbol_valid_isPR := zero_valid_isPR;
    FolSyntaxCoding.symbol_arity := fun _ => 2;
    FolSyntaxCoding.symbol_arity_spec := fun _ => eq_refl;
    FolSyntaxCoding.symbol_arity_isPR := isPR1_const 2
  |}.

Definition effective_signature : FolSyntaxCoding.signature L_arith :=
  @FolSyntaxCoding.Build_signature L_arith effective_functions effective_constants effective_relations.

Definition syntax : FolCoding.syntax L_arith :=
  FolSyntaxCoding.syntax effective_signature.

#[local] Opaque FolSyntaxCoding.code_frm FolSyntaxCoding.code_trm lcode_memb PeanoLanguage.ind_check.

Definition inclusion : FolEmbedding.embedding L_arith L_arith :=
  FolEmbedding.identity L_arith.

Corollary induction_identity (x : ivar) (p : frm L_arith)
  : PeanoLanguage.Ind_frm inclusion x p = Ind_frm x p.
Proof.
  unfold PeanoLanguage.Ind_frm, Ind_frm, inclusion. now rewrite !FolEmbedding.map_trm_identity.
Qed.

Lemma core_in_iff (p : frm L_arith)
  : p \in FolTheory.ofTheory (PeanoLanguage.PA inclusion) <-> p \in FolTheory.ofTheory PA_rec.
Proof.
  rewrite PeanoLanguage.in_PA, in_ofTheory_PA_rec_iff. split; intros [AX CLOSED]; split; [ | exact CLOSED | | exact CLOSED].
  - destruct AX as [p' IN EQ | ws x p' EQ].
    + unfold inclusion in EQ. rewrite FolEmbedding.map_frm_identity in EQ. subst p. now econs.
    + rewrite induction_identity, close_ivars_closure in EQ. econs 2. exact EQ.
  - destruct AX as [IN | ws x p' EQ].
    + econs 1; [exact IN | ]. unfold inclusion. now rewrite FolEmbedding.map_frm_identity.
    + econs 2. rewrite induction_identity, close_ivars_closure. exact EQ.
Qed.

Lemma induction_scope (ws : list ivar) (x : ivar) (p : frm L_arith)
  (CLOSED : L.null (fvs_frm (close_ivars (Ind_frm x p) ws)) = true)
  : forall z : ivar, is_free_in_frm z p = true -> In z ws \/ z = x.
Proof.
  intros z FREE. destruct (in_dec Nat.eq_dec z ws) as [IN | NOT_IN]; [now left | ].
  right. destruct (Nat.eq_dec z x) as [EQ | NE]; [exact EQ | ].
  exfalso. assert (FREE' : is_free_in_frm z (close_ivars (Ind_frm x p) ws) = true).
  { rewrite SchemaTheory.close_ivars_free. split; [exact NOT_IN | ].
    unfold Ind_frm. simpl. rewrite FREE. rewrite <- Nat.eqb_neq in NE. rewrite NE. now rewrite orb_true_r.
  }
  rewrite <- fv_is_free_in_frm in FREE'. rewrite L.null_spec in CLOSED. rewrite CLOSED in FREE'. contradiction.
Qed.

Lemma renamed_scope (ws : list ivar) (x : ivar) (p : frm L_arith)
  (SCOPE : forall z : ivar, is_free_in_frm z p = true -> In z ws \/ z = x)
  : forall z : ivar, is_free_in_frm z (subst_frm (one_subst x (Var_trm (ind_var ws))) p) = true -> In z ws \/ z = ind_var ws.
Proof.
  intros z FREE. rewrite <- free_in_frm_wrt_iff in FREE. destruct FREE as (z' & FREE & FREE').
  destruct (Nat.eq_dec z' x) as [EQ | NE].
  - subst z'. rewrite one_subst_same, is_free_in_trm_Var, Nat.eqb_eq in FREE'. right. symmetry. exact FREE'.
  - unfold one_subst in FREE'. rewrite cons_subst_other in FREE' by exact NE.
    rewrite is_free_in_trm_Var, Nat.eqb_eq in FREE'. subst z'.
    obtain [IN | EQ] with FREE by SCOPE; [now left | contradiction].
Qed.

Lemma core_sound (p : frm L_arith)
  (IN : p \in FolTheory.ofTheory (PeanoLanguage.PA inclusion))
  : p \in FolTheory.ofTheory PA.
Proof.
  rewrite core_in_iff, in_ofTheory_PA_rec_iff in IN. destruct IN as [AX CLOSED].
  destruct AX as [IN | ws x p' EQ].
  - change (p \in FolTheory.ofTheory (SchemaTheory.theory PA_schemata)).
    change p with (close_ivars p []). eapply SchemaTheory.instance_in_theory with (S := AxiomSchema.of_formula_in [] p (Q_covers p IN)).
    + econs.
    + apply Q_instance.
  - subst p. rewrite <- close_ivars_closure in CLOSED |- *.
    pose proof (induction_scope ws x p' CLOSED) as SCOPE.
    assert (FRESH : is_free_in_frm (ind_var ws) p' = true -> ind_var ws = x).
    { intros FREE. obtain [IN | EQ] with FREE by SCOPE; [ | exact EQ]. exfalso. exact (ind_var_fresh ws IN). }
    change (close_ivars (Ind_frm x p') ws \in FolTheory.ofTheory (SchemaTheory.theory PA_schemata)).
    eapply SchemaTheory.ofTheory_alpha with (p := close_ivars (Ind_frm (ind_var ws) (subst_frm (one_subst x (Var_trm (ind_var ws))) p')) ws).
    + eapply SchemaTheory.instance_in_theory.
      * econs 2.
      * apply ind_instance_in_intro. apply ind_formula_covers. now apply renamed_scope.
    + apply SchemaTheory.close_ivars_alpha. now apply rename_induction_alpha.
Qed.

Lemma core_complete (p : frm L_arith)
  (IN : p \in FolTheory.ofTheory PA)
  : exists p' : frm L_arith, p' \in FolTheory.ofTheory (PeanoLanguage.PA inclusion) /\ p' ≡ p.
Proof.
  unfold FolTheory.ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as (p' & -> & IN).
  destruct IN as [ws S q MEMBER INSTANCE ALPHA]. destruct MEMBER as [q' MEMBER | ws].
  - obtain ALPHA' with MEMBER INSTANCE by Q_instance_elim.
    exists q'. split.
    + rewrite core_in_iff, in_ofTheory_PA_rec_iff. split; [now econs | now apply Q_frms_closed].
    + etransitivity; [ | exact ALPHA]. now symmetry.
  - obtain (phi & SCOPE & ALPHA') with INSTANCE by ind_instance_in_elim.
    exists (close_ivars (Ind_frm (ind_var ws) phi) ws). split.
    + rewrite core_in_iff, in_ofTheory_PA_rec_iff. split.
      * rewrite close_ivars_closure. econs 2. reflexivity.
      * eapply SchemaTheory.is_sentence_alpha; [exact (proj2_sig p') | ].
        symmetry. etransitivity; [ | exact ALPHA]. apply SchemaTheory.close_ivars_alpha. now symmetry.
    + etransitivity; [ | exact ALPHA]. apply SchemaTheory.close_ivars_alpha. now symmetry.
Qed.

(** The recipe tag identifies the finite Q registry (0) or induction (1).
    Its second field stores the parameter context, including duplicates.
    The induction payload stores the formula image and both substitution traces. *)
Definition recipe (schema_id : nat) (ws : list ivar) (payload : nat) : nat :=
  encode_list id [schema_id; encode_list id ws; payload].

Definition Q_recipe_check (w : nat) (c : nat) : bool :=
  (lcode_nth w 1 =? 0) && (lcode_nth w 2 =? 0) && lcode_memb c (PeanoLanguage.Q_codes inclusion effective_signature).

Definition ind_recipe_check (w : nat) (c : nat) : bool :=
  PeanoLanguage.ind_check inclusion effective_signature (lcode_nth w 2) c && (c =? FolSchemaCoding.close_code (lcode_nth w 1) (ind_code (lcode_nth (lcode_nth w 2) 2) (lcode_nth (lcode_nth w 2) 1) (lcode_nth (lcode_nth w 2) 3) (lcode_nth (lcode_nth w 2) 4))).

Definition recipe_check (w : nat) (c : nat) : bool :=
  if lcode_nth w 0 =? 0 then
    Q_recipe_check w c
  else if lcode_nth w 0 =? 1 then
    ind_recipe_check w c
  else
    false.

Section RECIPE_PR.

#[local] Opaque PeanoLanguage.Q_codes PeanoLanguage.ind_check FolSchemaCoding.close_code ind_code.

Lemma Q_recipe_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (Q_recipe_check w c)).
Proof.
  unfold isPR2, Q_recipe_check. eapply isPR_andb.
  - eapply isPR_andb; auto 30 with pr.
  - eapply isPR_lcode_memb; [apply isPR_proj | apply isPR_const].
Defined.

Lemma ind_recipe_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (ind_recipe_check w c)).
Proof.
  unfold isPR2, ind_recipe_check. eapply isPR_andb.
  - eapply isPR2_compose with (f := fun w => fun c => Nat.b2n (PeanoLanguage.ind_check inclusion effective_signature w c)); [apply PeanoLanguage.ind_check_isPR | auto with pr | auto with pr].
  - eapply isPR2_compose with (f := fun c => fun c' => Nat.b2n (c =? c')); [exact isPR2_eqb | apply isPR_proj | ].
    eapply isPR2_compose; [apply FolSchemaCoding.close_code_isPR | auto with pr | ].
    eapply isPR4_compose; [apply isPR4_ind_code | auto with pr | auto with pr | auto with pr | auto with pr].
Defined.

Lemma recipe_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (recipe_check w c)).
Proof.
  unfold isPR2, recipe_check.
  eapply isPR_ext with (f := fun v =>
    if lcode_nth (v !! FZ) 0 =? 0 then
      Nat.b2n (Q_recipe_check (v !! FZ) (v !! FS FZ))
    else if lcode_nth (v !! FZ) 0 =? 1 then
      Nat.b2n (ind_recipe_check (v !! FZ) (v !! FS FZ))
    else
      0
  ).
  - eapply isPR_if; [auto 30 with pr | exact Q_recipe_check_isPR | ].
    eapply isPR_if; [auto 30 with pr | exact ind_recipe_check_isPR | apply isPR_const].
  - intros v. des_ifs; reflexivity.
Defined.

End RECIPE_PR.

Lemma recipe_Q_check (p : frm L_arith)
  (IN : In p Q_frms)
  : recipe_check (recipe 0 [] 0) (syntax.(FolCoding.code_frm) p) = true.
Proof.
  unfold recipe_check, Q_recipe_check, ind_recipe_check, recipe. repeat rewrite lcode_nth_encode. simpl nth.
  cbn [Nat.eqb andb].
  unfold PeanoLanguage.Q_codes. rewrite lcode_memb_encode, in_map_iff.
  exists p. split; [ | exact IN]. unfold inclusion. now rewrite FolEmbedding.map_frm_identity.
Qed.

Lemma recipe_ind_check (ws : list ivar) (x : ivar) (p : frm L_arith)
  (CLOSED : L.null (fvs_frm (close_ivars (Ind_frm x p) ws)) = true)
  : recipe_check (recipe 1 ws (PeanoLanguage.ind_witness inclusion effective_signature ws x p)) (syntax.(FolCoding.code_frm) (close_ivars (Ind_frm x p) ws)) = true.
Proof.
  unfold recipe_check, Q_recipe_check, ind_recipe_check, recipe. repeat rewrite lcode_nth_encode. simpl nth.
  rewrite <- induction_identity in CLOSED |- *.
  cbn [Nat.eqb andb orb]. unfold syntax.
  rewrite PeanoLanguage.ind_witness_check with (E := inclusion) (s := effective_signature) (ws := ws) (x := x) (p := p) by exact CLOSED. simpl andb.
  unfold PeanoLanguage.ind_witness. repeat rewrite lcode_nth_encode. simpl nth.
  rewrite Nat.eqb_eq. transitivity (FolSchemaCoding.close_code (encode_list id ws) (syntax.(FolCoding.code_frm) (PeanoLanguage.Ind_frm inclusion x p))).
  - symmetry. exact (FolSchemaCoding.close_code_spec syntax ws (PeanoLanguage.Ind_frm inclusion x p)).
  - f_equal.
Qed.

Corollary recipe_check_rejects (ws : list ivar) (payload : nat) (c : nat)
  : recipe_check (recipe 2 ws payload) c = false.
Proof.
  unfold recipe_check, recipe. repeat rewrite lcode_nth_encode. simpl nth. reflexivity.
Qed.

Lemma recipe_check_spec (c : nat)
  : (exists w : nat, recipe_check w c = true) <-> (exists p : frm L_arith, syntax.(FolCoding.code_frm) p = c /\ p \in FolTheory.ofTheory (PeanoLanguage.PA inclusion)).
Proof.
  split.
  - intros (w & CHECK). unfold recipe_check in CHECK.
    destruct (lcode_nth w 0 =? 0) eqn: TAG.
    + unfold Q_recipe_check in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [_ IN].
      unfold PeanoLanguage.Q_codes in IN. rewrite lcode_memb_encode, in_map_iff in IN.
      destruct IN as (p & <- & IN). exists (FolEmbedding.map_frm inclusion p). split; [reflexivity | ].
      unfold inclusion. rewrite FolEmbedding.map_frm_identity, core_in_iff, in_ofTheory_PA_rec_iff. split; [now econs | now apply Q_frms_closed].
    + destruct (lcode_nth w 0 =? 1); [ | discriminate CHECK].
      unfold ind_recipe_check in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [CHECK _]. eapply PeanoLanguage.ind_check_sound. exact CHECK.
  - intros (p & <- & IN). rewrite core_in_iff, in_ofTheory_PA_rec_iff in IN. destruct IN as [AX CLOSED].
    destruct AX as [IN | ws x p' ->].
    + exists (recipe 0 [] 0). now apply recipe_Q_check.
    + exists (recipe 1 ws (PeanoLanguage.ind_witness inclusion effective_signature ws x p')). rewrite <- close_ivars_closure in CLOSED |- *. now apply recipe_ind_check.
Qed.

Definition core_axiomatization : FolCoding.axiomatization syntax (PeanoLanguage.PA inclusion) :=
  {|
    FolCoding.ax_check := recipe_check;
    FolCoding.ax_check_isPR := recipe_check_isPR;
    FolCoding.ax_check_spec := recipe_check_spec
  |}.

Definition registry : FolSchemaCoding.registry syntax PA_schemata :=
  {|
    FolSchemaCoding.core_theory := PeanoLanguage.PA inclusion;
    FolSchemaCoding.core_axiomatization := core_axiomatization;
    FolSchemaCoding.core_sound := core_sound;
    FolSchemaCoding.core_complete := core_complete
  |}.

Definition axiomatization : FolCoding.axiomatization syntax PA :=
  FolSchemaCoding.axiomatization syntax PA_schemata registry.

Corollary ax_check_spec (p : frm L_arith)
  : (exists w : nat, axiomatization.(FolCoding.ax_check) w (syntax.(FolCoding.code_frm) p) = true) <-> p \in FolTheory.ofTheory PA.
Proof.
  rewrite FolCoding.ax_check_spec. split.
  - intros (p' & EQ & IN). obtain -> with EQ by FolCoding.code_frm_inj. exact IN.
  - intros IN. now exists p.
Qed.

(** A data certificate retains the finite image of the sole induction
    metavariable. The scope proof is the schema's contextual typing condition;
    it is checked numerically by the recipe's closedness and readback checks. *)
Variant application : Type :=
  | application_Q (p : frm L_arith) (p' : frm L_arith)
    (IN : In p Q_frms)
    (ALPHA : p ≡ p')
    : application
  | application_ind (ws : list ivar) (p : frm L_arith) (p' : frm L_arith)
    (SCOPE : forall z : ivar, is_free_in_frm z p = true -> In z ws \/ z = ind_var ws)
    (ALPHA : close_ivars (Ind_frm (ind_var ws) p) ws ≡ p')
    : application.

Definition application_parameters (a : application) : list ivar :=
  match a with
  | application_Q _ _ _ _ => []
  | application_ind ws _ _ _ _ => ws
  end.

Definition application_body (a : application) : frm L_arith :=
  match a with
  | application_Q p _ _ _ => p
  | application_ind ws p _ _ _ => Ind_frm (ind_var ws) p
  end.

Definition application_source (a : application) : frm L_arith :=
  close_ivars (application_body a) (application_parameters a).

Definition application_target (a : application) : frm L_arith :=
  match a with
  | application_Q _ p' _ _ => p'
  | application_ind _ _ p' _ _ => p'
  end.

Definition application_schema (a : application) : AxiomSchema.schema (application_parameters a) :=
  match a as a' return AxiomSchema.schema (application_parameters a') with
  | application_Q p _ IN _ => AxiomSchema.of_formula_in [] p (Q_covers p IN)
  | application_ind ws _ _ _ _ => ind_schema_in ws
  end.

Corollary application_schema_member (a : application)
  : application_schema a \in PA_schemata (application_parameters a).
Proof.
  destruct a; simpl; econs.
Qed.

Lemma application_instance (a : application)
  : AxiomSchema.instance_of (application_parameters a) (application_schema a) (application_body a).
Proof.
  destruct a as [p p' IN ALPHA | ws p p' SCOPE ALPHA]; simpl.
  - apply Q_instance.
  - apply ind_instance_in_intro. now apply ind_formula_covers.
Qed.

Corollary application_source_closed (a : application)
  : L.null (fvs_frm (application_source a)) = true.
Proof.
  apply SchemaTheory.close_ivars_closed. eapply SchemaTheory.instance_free. apply application_instance.
Qed.

Corollary application_alpha (a : application)
  : application_source a ≡ application_target a.
Proof.
  destruct a; assumption.
Qed.

Lemma application_member (a : application)
  : application_target a \in FolTheory.ofTheory PA.
Proof.
  eapply SchemaTheory.ofTheory_alpha; [ | apply application_alpha].
  eapply SchemaTheory.instance_in_theory; [apply application_schema_member | apply application_instance].
Qed.

Definition application_recipe (a : application) : nat :=
  match a with
  | application_Q _ _ _ _ => recipe 0 [] 0
  | application_ind ws p _ _ _ => recipe 1 ws (PeanoLanguage.ind_witness inclusion effective_signature ws (ind_var ws) p)
  end.

Lemma application_recipe_check (a : application)
  : recipe_check (application_recipe a) (syntax.(FolCoding.code_frm) (application_source a)) = true.
Proof.
  pose proof (application_source_closed a) as CLOSED.
  destruct a as [p p' IN ALPHA | ws p p' SCOPE ALPHA]; simpl application_recipe; simpl application_source in *; simpl application_parameters in *; simpl application_body in *.
  - now apply recipe_Q_check.
  - now apply recipe_ind_check.
Qed.

Definition encode_application (a : application) : nat :=
  FolSchemaCoding.compile effective_signature (application_recipe a) (application_source a) (application_target a).

Lemma encode_application_check (a : application)
  : axiomatization.(FolCoding.ax_check) (encode_application a) (syntax.(FolCoding.code_frm) (application_target a)) = true.
Proof.
  change (FolSchemaCoding.check syntax recipe_check (encode_application a) (syntax.(FolCoding.code_frm) (application_target a)) = true).
  apply FolSchemaCoding.compile_check; [apply application_recipe_check | apply application_alpha].
Qed.

Definition AXM (a : application) : nat :=
  node 0 [syntax.(FolCoding.code_frm) (application_target a); encode_application a].

Lemma AXM_check (a : application)
  : FolCoding.prf_check syntax axiomatization.(FolCoding.ax_check) (AXM a) (syntax.(FolCoding.code_frm) (application_target a)) = true.
Proof.
  unfold FolCoding.prf_check, AXM. rewrite FolCoding.proof_check_AXM.
  unfold FolCoding.rule_AXM. rewrite FolCoding.is_frm_code_complete, encode_application_check. cbn [andb].
  rewrite ltb_0_res, res_concl_spec, Nat.eqb_refl. reflexivity.
Qed.

Corollary schema_instance_numeric (ws : list ivar) (S : AxiomSchema.schema ws) (p : frm L_arith)
  (MEMBER : S \in PA_schemata ws)
  (INSTANCE : AxiomSchema.instance_of ws S p)
  : exists w : nat, axiomatization.(FolCoding.ax_check) w (syntax.(FolCoding.code_frm) (close_ivars p ws)) = true.
Proof.
  rewrite ax_check_spec. eapply SchemaTheory.instance_in_theory; [exact MEMBER | exact INSTANCE].
Qed.

End PeanoSchemaCoding.
