Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Math.ThN.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.ArithLanguage.
Require Import PnV.Godel.FolCoding.
Require Import PnV.Godel.FolSyntaxCoding.
Require Import PnV.Godel.GodelLanguage.
Require Import PnV.Godel.GodelLanguageRosser.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoSchema.
Require Import PnV.Godel.PeanoLanguage.
Require Import PnV.Godel.PeanoSchemaCoding.
Require PnV.System.FolFramework.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

Module GodelLanguageExamples.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** The additional symbols have three different arities: a constant,
    a ternary function and a unary predicate. *)
Definition function_arity (f : arith_function_symbols + unit) : nat :=
  match f with
  | inl f => arith_function_arity f
  | inr _ => 3
  end.

Definition relation_arity (R : arith_relation_symbols + unit) : nat :=
  match R with
  | inl _ => 2
  | inr _ => 1
  end.

Definition L_extended : language :=
  {|
    function_symbols := arith_function_symbols + unit;
    constant_symbols := arith_constant_symbols + unit;
    relation_symbols := arith_relation_symbols + unit;
    function_arity_table := function_arity;
    relation_arity_table := relation_arity;
    function_arity_gt_0 := fun f => match f with inl f => L_arith.(function_arity_gt_0) f | inr _ => Nat.lt_0_succ 2 end;
    relation_arity_gt_0 := fun R => match R with inl _ => Nat.lt_0_succ 1 | inr _ => Nat.lt_0_succ 0 end;
  |}.

Definition arith_inclusion : FolEmbedding.embedding L_arith L_extended.
Proof.
  refine (@FolEmbedding.Build_embedding L_arith L_extended (@inl arith_function_symbols unit) (@inl arith_constant_symbols unit) (@inl arith_relation_symbols unit) _ _ _ _ _).
  - intros f. reflexivity.
  - intros R. reflexivity.
  - intros f f' EQ. congruence.
  - intros c c' EQ. congruence.
  - intros R R' EQ. congruence.
Defined.

Definition function_code (f : arith_function_symbols + unit) : nat :=
  match f with
  | inl Succ_sym => 0
  | inl Plus_sym => 1
  | inl Mult_sym => 2
  | inr _ => 3
  end.

Definition constant_code (c : arith_constant_symbols + unit) : nat :=
  match c with
  | inl _ => 0
  | inr _ => 1
  end.

Definition relation_code (R : arith_relation_symbols + unit) : nat :=
  match R with
  | inl _ => 0
  | inr _ => 1
  end.

Definition function_code_arity (c : nat) : nat :=
  if c =? 0 then 1 else if c =? 3 then 3 else 2.

Definition relation_code_arity (c : nat) : nat :=
  if c =? 0 then 2 else 1.

Lemma function_code_injective (f : arith_function_symbols + unit) (f' : arith_function_symbols + unit)
  (EQ : function_code f = function_code f')
  : f = f'.
Proof.
  destruct f as [f | []]; destruct f' as [f' | []]; try destruct f; try destruct f'; simpl in EQ; congruence.
Qed.

Lemma constant_code_injective (c : arith_constant_symbols + unit) (c' : arith_constant_symbols + unit)
  (EQ : constant_code c = constant_code c')
  : c = c'.
Proof.
  destruct c as [[] | []]; destruct c' as [[] | []]; simpl in EQ; congruence.
Qed.

Lemma relation_code_injective (R : arith_relation_symbols + unit) (R' : arith_relation_symbols + unit)
  (EQ : relation_code R = relation_code R')
  : R = R'.
Proof.
  destruct R as [[] | []]; destruct R' as [[] | []]; simpl in EQ; congruence.
Qed.

Lemma function_valid_spec (c : nat)
  : (c <? 4) = true <-> (exists f : arith_function_symbols + unit, function_code f = c).
Proof.
  rewrite Nat.ltb_lt. split.
  - intros LT. destruct c as [ | [ | [ | [ | c]]]]; try lia.
    + exists (inl Succ_sym). reflexivity.
    + exists (inl Plus_sym). reflexivity.
    + exists (inl Mult_sym). reflexivity.
    + exists (inr tt). reflexivity.
  - intros (f & <-). destruct f as [[] | []]; simpl; lia.
Qed.

Lemma constant_valid_spec (c : nat)
  : (c <? 2) = true <-> (exists c' : arith_constant_symbols + unit, constant_code c' = c).
Proof.
  rewrite Nat.ltb_lt. split.
  - intros LT. destruct c as [ | [ | c]]; try lia.
    + exists (inl Zero_sym). reflexivity.
    + exists (inr tt). reflexivity.
  - intros (c' & <-). destruct c' as [[] | []]; simpl; lia.
Qed.

Lemma relation_valid_spec (c : nat)
  : (c <? 2) = true <-> (exists R : arith_relation_symbols + unit, relation_code R = c).
Proof.
  rewrite Nat.ltb_lt. split.
  - intros LT. destruct c as [ | [ | c]]; try lia.
    + exists (inl Lt_sym). reflexivity.
    + exists (inr tt). reflexivity.
  - intros (R & <-). destruct R as [[] | []]; simpl; lia.
Qed.

Corollary valid_isPR (n : nat)
  : isPR1 (fun c => Nat.b2n (c <? n)).
Proof.
  unfold isPR1. auto 30 with pr.
Defined.

Corollary function_arity_isPR
  : isPR1 function_code_arity.
Proof.
  unfold isPR1, function_code_arity. auto 30 with pr.
Defined.

Corollary relation_arity_isPR
  : isPR1 relation_code_arity.
Proof.
  unfold isPR1, relation_code_arity. auto 30 with pr.
Defined.

Lemma function_arity_spec (f : arith_function_symbols + unit)
  : function_code_arity (function_code f) = function_arity f.
Proof.
  destruct f as [[] | []]; reflexivity.
Qed.

Lemma relation_arity_spec (R : arith_relation_symbols + unit)
  : relation_code_arity (relation_code R) = relation_arity R.
Proof.
  destruct R as [[] | []]; reflexivity.
Qed.

Definition effective_functions : FolSyntaxCoding.symbols (arith_function_symbols + unit) function_arity :=
  {|
    FolSyntaxCoding.symbol_code := function_code;
    FolSyntaxCoding.symbol_code_inj := function_code_injective;
    FolSyntaxCoding.symbol_valid := fun c => c <? 4;
    FolSyntaxCoding.symbol_valid_spec := function_valid_spec;
    FolSyntaxCoding.symbol_valid_isPR := valid_isPR 4;
    FolSyntaxCoding.symbol_arity := function_code_arity;
    FolSyntaxCoding.symbol_arity_spec := function_arity_spec;
    FolSyntaxCoding.symbol_arity_isPR := function_arity_isPR;
  |}.

Definition effective_constants : FolSyntaxCoding.symbols (arith_constant_symbols + unit) (fun _ => 0) :=
  {|
    FolSyntaxCoding.symbol_code := constant_code;
    FolSyntaxCoding.symbol_code_inj := constant_code_injective;
    FolSyntaxCoding.symbol_valid := fun c => c <? 2;
    FolSyntaxCoding.symbol_valid_spec := constant_valid_spec;
    FolSyntaxCoding.symbol_valid_isPR := valid_isPR 2;
    FolSyntaxCoding.symbol_arity := fun _ => 0;
    FolSyntaxCoding.symbol_arity_spec := fun _ => eq_refl;
    FolSyntaxCoding.symbol_arity_isPR := isPR1_const 0;
  |}.

Definition effective_relations : FolSyntaxCoding.symbols (arith_relation_symbols + unit) relation_arity :=
  {|
    FolSyntaxCoding.symbol_code := relation_code;
    FolSyntaxCoding.symbol_code_inj := relation_code_injective;
    FolSyntaxCoding.symbol_valid := fun c => c <? 2;
    FolSyntaxCoding.symbol_valid_spec := relation_valid_spec;
    FolSyntaxCoding.symbol_valid_isPR := valid_isPR 2;
    FolSyntaxCoding.symbol_arity := relation_code_arity;
    FolSyntaxCoding.symbol_arity_spec := relation_arity_spec;
    FolSyntaxCoding.symbol_arity_isPR := relation_arity_isPR;
  |}.

Definition effective_signature : FolSyntaxCoding.signature L_extended :=
  @FolSyntaxCoding.Build_signature L_extended effective_functions effective_constants effective_relations.

Definition extra_constant : trm L_extended :=
  @Con_trm L_extended (inr tt).

Definition extra_function (t : trm L_extended) (t' : trm L_extended) (t'' : trm L_extended) : trm L_extended :=
  @Fun_trm L_extended (inr tt) (S_trms 2 t (S_trms 1 t' (S_trms 0 t'' O_trms))).

Definition extra_relation (t : trm L_extended) : frm L_extended :=
  @Rel_frm L_extended (inr tt) (S_trms 0 t O_trms).

Definition extra_axiom : frm L_extended :=
  extra_relation (extra_function extra_constant extra_constant extra_constant).

Corollary extra_axiom_closed
  : L.null (fvs_frm extra_axiom) = true.
Proof.
  reflexivity.
Qed.

Lemma extra_axiom_not_arithmetic (p : frm L_arith)
  : FolEmbedding.map_frm arith_inclusion p <> extra_axiom.
Proof.
  destruct p; discriminate.
Qed.

Definition axioms : list (frm L_extended) :=
  extra_axiom :: List.map (FolEmbedding.map_frm arith_inclusion) Arith1.Q_frms.

Definition extended_theory : FolTheory.Theory L_extended :=
  fun sigma => List.In (proj1_sig sigma) axioms.

Lemma axioms_closed (p : frm L_extended)
  (IN : List.In p axioms)
  : L.null (fvs_frm p) = true.
Proof.
  destruct IN as [<- | IN]; [exact extra_axiom_closed | ].
  rewrite List.in_map_iff in IN. destruct IN as (p' & <- & IN).
  rewrite FolEmbedding.map_fvs_frm. eapply Arith1.Q_frms_closed. exact IN.
Qed.

Lemma in_extended_theory (p : frm L_extended)
  : p \in FolTheory.ofTheory extended_theory <-> List.In p axioms.
Proof.
  unfold FolTheory.ofTheory. rewrite E.in_image_iff. split.
  - intros (sigma & -> & IN). exact IN.
  - intros IN. exists (@exist _ _ p (axioms_closed p IN)). split; [reflexivity | exact IN].
Qed.

Lemma extends_arithmetic
  : ArithLanguage.Q arith_inclusion \subseteq extended_theory.
Proof.
  intros sigma IN. unfold ArithLanguage.Q, FolEmbedding.map_theory in IN.
  rewrite E.in_image_iff in IN. destruct IN as (sigma' & -> & IN).
  unfold extended_theory, FolEmbedding.map_sentence. simpl proj1_sig.
  right. change (List.In (FolEmbedding.map_frm arith_inclusion (proj1_sig sigma')) (List.map (FolEmbedding.map_frm arith_inclusion) Arith1.Q_frms)).
  eapply List.in_map. exact IN.
Qed.

Corollary extra_axiom_provable
  : FolTheory.ofTheory extended_theory ⊢ extra_axiom.
Proof.
  eapply for_ByHyp. rewrite in_extended_theory. now left.
Qed.

Section CODING.

Variable C : FolCoding.syntax L_extended.

Definition axiom_codes : nat :=
  encode_list id (List.map C.(FolCoding.code_frm) axioms).

Definition axiom_check (w : nat) (c : nat) : bool :=
  lcode_memb c axiom_codes.

Corollary axiom_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (axiom_check w c)).
Proof.
  unfold isPR2, axiom_check. auto 30 with pr.
Defined.

Lemma axiom_check_spec (c : nat)
  : (exists w : nat, axiom_check w c = true) <-> (exists p : frm L_extended, C.(FolCoding.code_frm) p = c /\ p \in FolTheory.ofTheory extended_theory).
Proof.
  unfold axiom_check, axiom_codes. split.
  - intros [w CHECK]. rewrite lcode_memb_encode in CHECK.
    rewrite List.in_map_iff in CHECK. destruct CHECK as (p & EQ & IN).
    exists p. split; [exact EQ | ]. rewrite in_extended_theory. exact IN.
  - intros (p & <- & IN). exists 0. rewrite lcode_memb_encode.
    eapply List.in_map. rewrite <- in_extended_theory. exact IN.
Qed.

Definition effective_axiomatization : FolCoding.axiomatization C extended_theory :=
  {|
    FolCoding.ax_check := axiom_check;
    FolCoding.ax_check_isPR := axiom_check_isPR;
    FolCoding.ax_check_spec := axiom_check_spec;
  |}.

Definition extra_axiom_certificate : nat :=
  node 0 [C.(FolCoding.code_frm) extra_axiom; 0].

Lemma extra_axiom_checked
  : FolCoding.prf_check C axiom_check extra_axiom_certificate (C.(FolCoding.code_frm) extra_axiom) = true.
Proof.
  unfold FolCoding.prf_check, extra_axiom_certificate. rewrite FolCoding.proof_check_AXM.
  unfold FolCoding.rule_AXM. rewrite FolCoding.is_frm_code_complete.
  assert (CHECK : axiom_check 0 (C.(FolCoding.code_frm) extra_axiom) = true).
  { unfold axiom_check, axiom_codes. rewrite lcode_memb_encode. eapply List.in_map. now left. }
  rewrite CHECK. simpl andb. rewrite res_concl_spec, Nat.eqb_refl. reflexivity.
Qed.

Definition function_congruence_certificate : nat :=
  node 3 [node 9 [C.(FolCoding.code_function) (inr tt)]].

Corollary function_congruence_checked
  : FolCoding.prf_check C axiom_check function_congruence_certificate (C.(FolCoding.code_frm) (@Fun_eqAxm L_extended (inr tt))) = true.
Proof.
  unfold FolCoding.prf_check, function_congruence_certificate. rewrite FolCoding.proof_check_LOGIC, FolCoding.logical_result_FUN.
  rewrite ltb_0_res, res_concl_spec, Nat.eqb_refl. reflexivity.
Qed.

Definition relation_congruence_certificate : nat :=
  node 3 [node 10 [C.(FolCoding.code_relation) (inr tt)]].

Corollary relation_congruence_checked
  : FolCoding.prf_check C axiom_check relation_congruence_certificate (C.(FolCoding.code_frm) (@Rel_eqAxm L_extended (inr tt))) = true.
Proof.
  unfold FolCoding.prf_check, relation_congruence_certificate. rewrite FolCoding.proof_check_LOGIC, FolCoding.logical_result_REL.
  rewrite ltb_0_res, res_concl_spec, Nat.eqb_refl. reflexivity.
Qed.

End CODING.

#[global] Arguments axiom_codes (C) : assert.
#[global] Arguments axiom_check (C) (w) (c) : assert.
#[global] Arguments effective_axiomatization (C) : assert.
#[global] Arguments extra_axiom_certificate (C) : assert.
#[global] Arguments function_congruence_certificate (C) : assert.
#[global] Arguments relation_congruence_certificate (C) : assert.

Definition syntax : FolCoding.syntax L_extended :=
  FolSyntaxCoding.syntax effective_signature.

Definition axiomatization : FolCoding.axiomatization syntax extended_theory :=
  effective_axiomatization syntax.

Corollary extra_axiom_numeric_checked
  : FolCoding.prf_check syntax axiomatization.(FolCoding.ax_check) (extra_axiom_certificate syntax) (syntax.(FolCoding.code_frm) extra_axiom) = true.
Proof.
  exact (extra_axiom_checked syntax).
Qed.

Corollary extra_axiom_from_checker
  : FolTheory.ofTheory extended_theory ⊢ extra_axiom.
Proof.
  rewrite FolCoding.Proof_theorem with (C := syntax) (A := axiomatization).
  exists (extra_axiom_certificate syntax). exact extra_axiom_numeric_checked.
Qed.

Corollary function_congruence_from_checker
  : FolTheory.ofTheory extended_theory ⊢ @Fun_eqAxm L_extended (inr tt).
Proof.
  rewrite FolCoding.Proof_theorem with (C := syntax) (A := axiomatization).
  exists (function_congruence_certificate syntax). exact (function_congruence_checked syntax).
Qed.

Corollary relation_congruence_from_checker
  : FolTheory.ofTheory extended_theory ⊢ @Rel_eqAxm L_extended (inr tt).
Proof.
  rewrite FolCoding.Proof_theorem with (C := syntax) (A := axiomatization).
  exists (relation_congruence_certificate syntax). exact (relation_congruence_checked syntax).
Qed.

(** The incompleteness statements below concern the whole extended theory.
    Its proof predicate includes the additional symbols used above. *)
Definition provability : frm L_extended :=
  GodelLanguage.Prov_frm arith_inclusion syntax axiomatization.

Definition box : frm L_extended -> frm L_extended :=
  GodelLanguage.Prov_at arith_inclusion syntax provability.

Definition godel_formula : frm L_extended :=
  GodelLanguage.Godel_frm arith_inclusion syntax axiomatization.

Definition consistency_formula : frm L_extended :=
  GodelLanguage.Consis_frm arith_inclusion syntax provability.

Definition rosser_formula : frm L_extended :=
  GodelLanguageRosser.Rosser_frm arith_inclusion syntax axiomatization.

Corollary extra_axiom_provability
  : FolTheory.ofTheory extended_theory ⊢ box extra_axiom.
Proof.
  eapply GodelLanguage.Prov_frm_D1; [exact extends_arithmetic | exact extra_axiom_from_checker].
Qed.

Corollary first_incompleteness
  (CONSISTENT : FolTheory.consistent extended_theory)
  : FolTheory.ofTheory extended_theory ⊬ godel_formula.
Proof.
  exact (GodelLanguage.Godel1_unprovable arith_inclusion syntax extended_theory axiomatization extends_arithmetic CONSISTENT).
Qed.

Corollary first_incompleteness_omega
  (OMEGA : GodelLanguage.omega_consistent arith_inclusion extended_theory)
  : FolTheory.ofTheory extended_theory ⊬ Neg_frm godel_formula.
Proof.
  exact (GodelLanguage.Godel1_omega arith_inclusion syntax extended_theory axiomatization extends_arithmetic OMEGA).
Qed.

Corollary rosser_incompleteness
  (CONSISTENT : FolTheory.consistent extended_theory)
  : FolTheory.ofTheory extended_theory ⊬ rosser_formula /\ FolTheory.ofTheory extended_theory ⊬ Neg_frm rosser_formula.
Proof.
  exact (GodelLanguageRosser.GodelRosser arith_inclusion syntax extended_theory axiomatization extends_arithmetic CONSISTENT).
Qed.

Corollary second_incompleteness
  (D2 : forall p : frm L_extended, forall p' : frm L_extended, FolTheory.ofTheory extended_theory ⊢ Imp_frm (box (Imp_frm p p')) (Imp_frm (box p) (box p')))
  (D3 : forall p : frm L_extended, FolTheory.ofTheory extended_theory ⊢ Imp_frm (box p) (box (box p)))
  (CONSISTENT : FolTheory.consistent extended_theory)
  : FolTheory.ofTheory extended_theory ⊬ consistency_formula.
Proof.
  exact (GodelLanguage.Godel2 arith_inclusion syntax extended_theory axiomatization extends_arithmetic D2 D3 CONSISTENT).
Qed.

(** PA in this same extended language has induction for formulae using the
    extra symbols. Its concrete proof predicate satisfies D2 and D3 internally. *)
Definition PA_theory : FolTheory.Theory L_extended :=
  PeanoLanguage.PA arith_inclusion.

Definition PA_provability : frm L_extended :=
  GodelLanguage.Prov_frm arith_inclusion syntax (PeanoLanguage.recursive_axiomatization arith_inclusion effective_signature).

Definition PA_box : frm L_extended -> frm L_extended :=
  GodelLanguage.Prov_at arith_inclusion syntax PA_provability.

Definition PA_consistency_formula : frm L_extended :=
  GodelLanguage.Consis_frm arith_inclusion syntax PA_provability.

Definition extra_induction_body : frm L_extended :=
  extra_relation (extra_function (Var_trm 0) extra_constant (Var_trm 1)).

Definition extra_induction_sentence : frm L_extended :=
  closed_frm (PeanoLanguage.Ind_frm arith_inclusion 0 extra_induction_body).

Definition extra_induction_witness : nat :=
  PeanoLanguage.ind_witness arith_inclusion effective_signature (nodup ivar_hasEqDec (fvs_frm (PeanoLanguage.Ind_frm arith_inclusion 0 extra_induction_body))) 0 extra_induction_body.

Definition extra_induction_certificate : nat :=
  node 0 [syntax.(FolCoding.code_frm) extra_induction_sentence; extra_induction_witness].

Corollary extra_induction
  : FolTheory.ofTheory PA_theory ⊢ PeanoLanguage.Ind_frm arith_inclusion 0 extra_induction_body.
Proof.
  eapply PeanoLanguage.induction_axiom.
Qed.

Lemma extra_induction_checked
  : FolCoding.prf_check syntax (PeanoLanguage.ax_check arith_inclusion effective_signature) extra_induction_certificate (syntax.(FolCoding.code_frm) extra_induction_sentence) = true.
Proof.
  assert (CHECK : PeanoLanguage.ax_check arith_inclusion effective_signature extra_induction_witness (syntax.(FolCoding.code_frm) extra_induction_sentence) = true).
  { unfold PeanoLanguage.ax_check. rewrite orb_true_iff. right.
    eapply PeanoLanguage.ind_witness_check. eapply closed_frm_is_sentence.
  }
  unfold FolCoding.prf_check, extra_induction_certificate. rewrite FolCoding.proof_check_AXM.
  unfold FolCoding.rule_AXM. rewrite FolCoding.is_frm_code_complete, CHECK.
  simpl andb. rewrite res_concl_spec, Nat.eqb_refl. reflexivity.
Qed.

Corollary extra_induction_from_checker
  : FolTheory.ofTheory PA_theory ⊢ extra_induction_sentence.
Proof.
  rewrite FolCoding.Proof_theorem with (A := PeanoLanguage.axiomatization arith_inclusion effective_signature).
  exists extra_induction_certificate. exact extra_induction_checked.
Qed.

Corollary PA_D2 (p : frm L_extended) (p' : frm L_extended)
  : FolTheory.ofTheory PA_theory ⊢ Imp_frm (PA_box (Imp_frm p p')) (Imp_frm (PA_box p) (PA_box p')).
Proof.
  exact (PeanoLanguageDerivability.D2 arith_inclusion syntax (PeanoLanguage.PA_rec arith_inclusion) (PeanoLanguage.recursive_axiomatization arith_inclusion effective_signature) p p').
Qed.

Corollary PA_D3 (p : frm L_extended)
  : FolTheory.ofTheory PA_theory ⊢ Imp_frm (PA_box p) (PA_box (PA_box p)).
Proof.
  exact (PeanoLanguageDerivability.D3 arith_inclusion effective_signature p).
Qed.

Corollary PA_second_incompleteness
  (CONSISTENT : FolTheory.consistent PA_theory)
  : FolTheory.ofTheory PA_theory ⊬ PA_consistency_formula.
Proof.
  exact (PeanoLanguageDerivability.Godel2 arith_inclusion effective_signature CONSISTENT).
Qed.

End GodelLanguageExamples.

(** * Numerical AXM certificates for schema applications

    Each application of a schema of [PeanoSchema.PA] compiles to an axiom
    witness of [PeanoSchemaCoding.axiomatization] and an AXM proof node. *)

Module PeanoSchemaCodingExamples.

Import FolFramework.
Import InternalSyntax.
Import PeanoSchemaCoding.

#[local] Infix "\in" := E.In.
#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.

Definition image : frm L_arith :=
  Eqn_frm (Var_trm 1) (Var_trm 1).

Lemma image_scope
  : forall z : ivar, is_free_in_frm z image = true -> In z [] \/ z = ind_var [].
Proof.
  intros z FREE. change ((1 =? z) || (1 =? z) = true) in FREE.
  rewrite orb_diag, Nat.eqb_eq in FREE. right. symmetry. exact FREE.
Qed.

Definition closed_application : application :=
  application_ind [] image (Ind_frm (ind_var []) image) image_scope (alpha_equiv_Reflexive _).

Example actual_schema_instance
  : AxiomSchema.instance_of [] (ind_schema_in []) (Ind_frm (ind_var []) image).
Proof.
  apply application_instance with (a := closed_application).
Qed.

Example schema_to_numeric_AXM
  : FolCoding.prf_check syntax axiomatization.(FolCoding.ax_check) (AXM closed_application) (syntax.(FolCoding.code_frm) (Ind_frm (ind_var []) image)) = true.
Proof.
  apply AXM_check.
Qed.

Definition parameter_image : frm L_arith :=
  Eqn_frm (Var_trm 1) (Var_trm 0).

Lemma parameter_image_scope
  : forall z : ivar, is_free_in_frm z parameter_image = true -> In z [0; 0] \/ z = ind_var [0; 0].
Proof.
  intros z FREE. change ((1 =? z) || (0 =? z) = true) in FREE.
  rewrite orb_true_iff in FREE. destruct FREE as [FREE | FREE]; rewrite Nat.eqb_eq in FREE.
  - right. symmetry. exact FREE.
  - left. subst z. now left.
Qed.

Definition parameter_application : application :=
  application_ind [0; 0] parameter_image (close_ivars (Ind_frm (ind_var [0; 0]) parameter_image) [0; 0]) parameter_image_scope (alpha_equiv_Reflexive _).

Example duplicate_parameters_preserved
  : application_parameters parameter_application = [0; 0].
Proof.
  reflexivity.
Qed.

Example parameter_schema_to_numeric_AXM
  : FolCoding.prf_check syntax axiomatization.(FolCoding.ax_check) (AXM parameter_application) (syntax.(FolCoding.code_frm) (application_target parameter_application)) = true.
Proof.
  apply AXM_check.
Qed.

Lemma readback_alpha
  : Ind_frm (ind_var []) image ≡ subst_frm nil_subst (Ind_frm (ind_var []) image).
Proof.
  symmetry. apply subst_nil_frm. intros z FREE. reflexivity.
Qed.

Definition readback_application : application :=
  application_ind [] image (subst_frm nil_subst (Ind_frm (ind_var []) image)) image_scope readback_alpha.

Example readback_schema_to_numeric_AXM
  : FolCoding.prf_check syntax axiomatization.(FolCoding.ax_check) (AXM readback_application) (syntax.(FolCoding.code_frm) (application_target readback_application)) = true.
Proof.
  apply AXM_check.
Qed.

Definition Q_application : application :=
  application_Q Q1_frm Q1_frm (or_introl eq_refl) (alpha_equiv_Reflexive _).

Example Q_schema_to_numeric_AXM
  : FolCoding.prf_check syntax axiomatization.(FolCoding.ax_check) (AXM Q_application) (syntax.(FolCoding.code_frm) Q1_frm) = true.
Proof.
  apply AXM_check.
Qed.

Example unknown_schema_id_rejected
  : recipe_check (recipe 2 [] 0) 0 = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example checked_certificate_membership (p : frm L_arith)
  : (exists w : nat, axiomatization.(FolCoding.ax_check) w (syntax.(FolCoding.code_frm) p) = true) <-> p \in FolTheory.ofTheory PA.
Proof.
  now rewrite <- ax_check_spec.
Qed.

End PeanoSchemaCodingExamples.
