Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.ProofTheoryFol.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.System.FolFramework.
Require Import PnV.System.FolProofMode.
Require Import PnV.Godel.PeanoSchema.
Require Import PnV.Applications.ZfcFramework.

Module FolProofModeExamples.

Import FolHilbert.
Import FolProofMode.
Import FolProofMode.Notations.
Import ListNotations.

#[local] Open Scope string_scope.
#[local] Infix "\in" := E.In.

Section OPEN_FORMULAE.

Context {L : language}.
Context (Gamma : ensemble (frm L)) (phi : frm L) (psi : frm L).

Example modus_ponens
  : Gamma ⊢ Imp_frm (Imp_frm phi psi) (Imp_frm phi psi).
Proof.
  iIntro "rule". iIntro "hp". iApply "rule". iExact "hp".
Qed.

Example rename_and_revert
  : Gamma ⊢ Imp_frm phi (Imp_frm psi phi).
Proof.
  iIntro "a". iIntro "b". iRename "a" into "c".
  iRevert "c". iClear "b". iIntro "a". iAssumption.
Qed.

Example named_base
  (IN : phi \in Gamma)
  : Gamma ⊢ Con_frm phi phi.
Proof.
  iPoseBase IN as "h". iPoseProof "h" as "h'". iSplit.
  - iExact "h".
  - iExact "h'".
Qed.

Example instance_mp (x : ivar) (t : trm L)
  : Gamma ⊢ Imp_frm (All_frm x (Imp_frm phi psi)) (Imp_frm (subst_frm (one_subst x t) phi) (subst_frm (one_subst x t) psi)).
Proof.
  iIntro "rule". iIntro "hp". iSpecializeRaw "rule" with t.
  iApply "rule". iExact "hp".
Qed.

Example all_id (y : ivar)
  (FRESH : is_not_free_in_frms y Gamma)
  : Gamma ⊢ All_frm y (Imp_frm phi phi).
Proof.
  iForallRaw y. iIntro "h". iExact "h".
Qed.

Example ex_intro (x : ivar) (t : trm L)
  : Gamma ⊢ Imp_frm (subst_frm (one_subst x t) phi) (Exs_frm x phi).
Proof.
  iIntro "h". iExistsRaw t. iExact "h".
Qed.

Example ex_elim (x : ivar) (y : ivar)
  (FRESH : is_not_free_in_frms y Gamma)
  (FREE : is_free_in_frm y (Exs_frm x phi) = false)
  : Gamma ⊢ Imp_frm (Exs_frm x phi) (Exs_frm x phi).
Proof.
  iIntro "h". iDestructExistsRaw "h" as y "hp".
  - cbn [env_var_fresh env_formulae List.forallb]. rewrite FREE. reflexivity.
  - iExistsRaw (@Var_trm L y). iExact "hp".
Qed.

Example swap_pair
  : Gamma ⊢ Imp_frm (Con_frm phi psi) (Con_frm psi phi).
Proof.
  Fail iIntros "[h h]".
  Fail iIntros "[h h'".
  Fail iIntros "1x".
  iIntros "[h2 h1]". iSplit.
  - iExact "h1".
  - iExact "h2".
Qed.

Example iff_sym
  : E.empty ⊢ Imp_frm (Iff_frm phi psi) (Iff_frm psi phi).
Proof.
  iIntros "[hpq hqp]". iSplit; iAssumption.
Qed.

Example iff_destruct
  : Gamma ⊢ Imp_frm (Iff_frm phi psi) (Imp_frm psi phi).
Proof.
  iIntro "eq". iDestruct "eq" as "[_ back]". iExact "back".
Qed.

Example clash (phi' : frm L)
  : E.empty ⊢ Imp_frm (Con_frm phi psi) (Imp_frm phi' phi).
Proof.
  iIntros "[a ?] right". iExact "a".
Qed.

Example nested_clash
  : Gamma ⊢ Imp_frm (Con_frm (Con_frm phi psi) (Dis_frm phi psi)) (Imp_frm phi (Imp_frm phi psi)).
Proof.
  iIntros "[[? keep] [?|?]] left case"; iExact "keep".
Qed.

Example swap_dis
  : Gamma ⊢ Imp_frm (Dis_frm phi psi) (Dis_frm psi phi).
Proof.
  iIntros "[h|h]".
  - iRight. iExact "h".
  - iLeft. iExact "h".
Qed.

Example nested_pair
  : Gamma ⊢ Imp_frm (Con_frm phi (Con_frm psi phi)) psi.
Proof.
  iIntros "[_ [h ?]]". iExact "h".
Qed.

Example double_neg
  : Gamma ⊢ Imp_frm (Neg_frm (Neg_frm phi)) phi.
Proof.
  iIntro "hnn". iByContra "hn". iApply "hnn". iExact "hn".
Qed.

Example bottom_elim
  : Gamma ⊢ Imp_frm Bot_frm phi.
Proof.
  iIntros "[]".
Qed.

Example duplicate_formula
  : envs_entails Gamma (Esnoc (Esnoc Enil "a" phi) "b" phi) phi.
Proof.
  rewrite envs_entails_iff_imp. change (Gamma ⊢ Imp_frm phi (Imp_frm phi phi)).
  iIntros "h _". iAssumption.
Qed.

Example empty_and_pair
  : env_imp Enil phi = phi /\ env_imp (Esnoc (Esnoc Enil "a" phi) "b" psi) phi = Imp_frm phi (Imp_frm psi phi).
Proof.
  now split.
Qed.

Example explicit_instance (x : ivar) (t : trm L)
  : Gamma ⊢ Imp_frm (All_frm x phi) (subst_frm (one_subst x t) phi).
Proof.
  iIntro "h". iSpecializeRaw "h" with t. iExact "h".
Qed.

Example model_exists_map_direct (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (x : ivar)
  (ALL : satisfies_frm S rho (All_frm x (Imp_frm phi psi)))
  (EX : satisfies_frm S rho (Exs_frm x phi))
  : satisfies_frm S rho (Exs_frm x psi).
Proof.
  intros CONTRA. apply EX. intros d SAT. exact (CONTRA d (ALL d SAT)).
Qed.

Example model_all_exists (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (x : ivar) (d : S.(domain_of_discourse))
  (ALL : satisfies_frm S rho (All_frm x phi))
  : satisfies_frm S rho (Exs_frm x phi).
Proof.
  mSpecialize ALL with d as SAT. mWitness d. exact SAT.
Qed.

Example model_all_id (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (x : ivar)
  : satisfies_frm S rho (All_frm x (Imp_frm phi phi)).
Proof.
  mIntro d. intros SAT. exact SAT.
Qed.

Example simultaneous_names
  : Gamma ⊢ Imp_frm (Con_frm phi psi) (Con_frm psi phi).
Proof.
  iIntros "[right left]". iSplit.
  - iExact "left".
  - iExact "right".
Qed.

Example forall_fresh_local
  : E.empty ⊢ Imp_frm (Eqn_frm (@Var_trm L 0) (Var_trm 1)) (All_frm 2 (Eqn_frm (Var_trm 2) (Var_trm 2))).
Proof.
  iIntro "h".
  Fail iForallRaw 0.
  Fail iIntros "%abcd".
  Fail iIntros "%x_".
  iForall 2. iReflexivity.
Qed.

Example exists_fresh_goal
  : E.empty ⊢ Imp_frm (Exs_frm 0 (Eqn_frm (@Var_trm L 0) (Var_trm 0))) (Eqn_frm (Var_trm 1) (Var_trm 1)).
Proof.
  iIntro "h". Fail iDestructExistsRaw "h" as 1 "instance".
  iDestruct "h" as "[%c instance]". iReflexivity.
Qed.

Example witness_clash
  : E.empty ⊢ Imp_frm (Exs_frm 0 (Eqn_frm (@Var_trm L 0) (Var_trm 0))) (Imp_frm Bot_frm Bot_frm).
Proof.
  iIntros "[%x ?] witness". iExact "witness".
Qed.

Example specialize_names
  : E.empty ⊢ Imp_frm (All_frm 0 (All_frm 1 (Eqn_frm (@Var_trm L 0) (Var_trm 1)))) (Eqn_frm (Var_trm 1) (Var_trm 2)).
Proof.
  iIntro "h". Fail iSpecialize "h" with ["b"; "abcd"].
  iSpecialize "h" with ["b"; "c"]. iExact "h".
Qed.

End OPEN_FORMULAE.

Module PeanoArithmetic.

Import FolProofModeEquality.

#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.

Example exists_witness
  : E.empty ⊢ All_frm 0 (Exs_frm 1 (Eqn_frm (Var_trm 1) (Succ (Var_trm 0)))).
Proof.
  iIntros "%x". Fail iExists (Succ "abcd").
  iExists (Succ "x"). iReflexivity.
Qed.

Corollary Q3
  : FolTheory.ofTheory PA ⊢ Q3_frm.
Proof.
  apply PASolver.ordinary_axiom. simpl. tauto.
Qed.

Corollary Q4
  : FolTheory.ofTheory PA ⊢ Q4_frm.
Proof.
  apply PASolver.ordinary_axiom. simpl. tauto.
Qed.

Example zero_add
  : FolTheory.ofTheory PA ⊢ All_frm 0 (Eqn_frm (Plus Zero (Var_trm 0)) (Var_trm 0)).
Proof.
  iIntros "%x".
  iInduction "x" using ind_schema_in.
  - iApply Q3.
  - iIntros "%x ih". iRewrite Q4. iRewrite "ih". iReflexivity.
Qed.

Example succ_add
  : FolTheory.ofTheory PA ⊢ All_frm 0 (All_frm 1 (Eqn_frm (Plus (Succ (Var_trm 0)) (Var_trm 1)) (Succ (Plus (Var_trm 0) (Var_trm 1))))).
Proof.
  iIntros "%x %y".
  iInduction "y" using ind_schema_in.
  - iRewrite Q3. iRewrite Q3. iReflexivity.
  - iIntros "%y ih". iRewrite Q4. iRewrite Q4. iRewrite "ih". iReflexivity.
Qed.

Example add_comm
  : FolTheory.ofTheory PA ⊢ All_frm 0 (All_frm 1 (Eqn_frm (Plus (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 1) (Var_trm 0)))).
Proof.
  iIntros "%x %y".
  iInduction "y" using ind_schema_in.
  - iRewrite Q3. iRewrite zero_add. iReflexivity.
  - iIntros "%y ih". iRewrite Q4. iRewrite succ_add. iRewrite "ih". iReflexivity.
Qed.

Example add_assoc
  : FolTheory.ofTheory PA ⊢ All_frm 0 (All_frm 1 (All_frm 2 (Eqn_frm (Plus (Plus (Var_trm 0) (Var_trm 1)) (Var_trm 2)) (Plus (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2)))))).
Proof.
  iIntros "%x %y %z".
  iInduction "z" using ind_schema_in.
  - iRewrite Q3. iRewrite Q3. iReflexivity.
  - iIntros "%z ih". iRewrite Q4. iRewrite Q4. iRewrite Q4. iRewrite "ih". iReflexivity.
Qed.

Definition capture_goal : frm L_arith :=
  All_frm 1 (Lt (Var_trm 0) (Var_trm 1)).

Example inst1_avoids_capture
  : alpha_equiv (inst1 0 (Var_trm 1) capture_goal) (All_frm 2 (Lt (Var_trm 1) (Var_trm 2))).
Proof.
  rewrite <- AxiomSchema.formula_alphab_spec. vm_compute. reflexivity.
Qed.

Example inst1_preserves_free
  : is_free_in_frm 1 (inst1 0 (Var_trm 1) capture_goal) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example inst1_rejects_capture
  : AxiomSchema.formula_alphab (inst1 0 (Var_trm 1) capture_goal) (All_frm 1 (Lt (Var_trm 1) (Var_trm 1))) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example inst1_preserves_name
  : inst1 0 (Var_trm 3) capture_goal = All_frm 1 (Lt (Var_trm 3) (Var_trm 1)).
Proof.
  vm_compute. reflexivity.
Qed.

Example specialize_avoids_capture
  : E.empty ⊢ Imp_frm (All_frm 0 (All_frm 1 (Lt (Var_trm 0) (Var_trm 1)))) (All_frm 2 (Lt (Var_trm 1) (Var_trm 2))).
Proof.
  iIntro "h". iSpecialize "h" with (@Var_trm L_arith 1). iExact "h".
Qed.

Example rewrite_binder
  : E.empty ⊢ Imp_frm (Eqn_frm Zero (Succ Zero)) (All_frm (S (maxs [])) (Eqn_frm Zero Zero)).
Proof.
  iIntro "h". iRewrite "h".
  iStopProof. change (E.insert (Eqn_frm Zero (Succ Zero)) E.empty ⊢ All_frm 1 (Eqn_frm (Succ Zero) (Succ Zero))).
  apply for_All_I.
  - intros p IN. destruct IN as [-> | IN]; [reflexivity | contradiction].
  - iReflexivity.
Qed.

Example rewrite_missing
  : E.empty ⊢ Imp_frm (Eqn_frm (@Var_trm L_arith 0) (Var_trm 1)) (Eqn_frm Zero Zero).
Proof.
  iIntro "h". Fail iRewrite "h".
  iReflexivity.
Qed.

Example rewrite_reverse
  : E.empty ⊢ Imp_frm (All_frm 0 (Eqn_frm (Plus (Var_trm 0) Zero) (Var_trm 0))) (Eqn_frm (@Var_trm L_arith 1) (Var_trm 1)).
Proof.
  iIntro "h". Fail iRewrite <- "h".
  iSpecialize "h" with (@Var_trm L_arith 1). iRewrite <- "h".
  iStopProof. change (E.insert (Eqn_frm (Plus (Var_trm 1) Zero) (Var_trm 1)) E.empty ⊢ Eqn_frm (Plus (Var_trm 1) Zero) (Plus (Var_trm 1) Zero)).
  iReflexivity.
Qed.

Example rewrite_universal
  : E.empty ⊢ Imp_frm Q3_frm (Eqn_frm (Succ (Plus (Var_trm 1) Zero)) (Succ (Var_trm 1))).
Proof.
  iIntro "h". iRewrite "h". iReflexivity.
Qed.

Example rewrite_conditional
  : E.empty ⊢ Imp_frm (Imp_frm (Eqn_frm Zero Zero) (Eqn_frm (Var_trm 1) Zero)) (Eqn_frm (Var_trm 1) Zero).
Proof.
  iIntro "h". iRewrite "h".
  - iReflexivity.
  - iReflexivity.
Qed.

End PeanoArithmetic.

Module SetTheory.

Import ZfcFramework.

Definition russell : frm L_in :=
  All_frm 0 (Exs_frm 1 (All_frm 2 (Iff_frm (member 2 1) (Con_frm (member 2 0) (Neg_frm (member 2 2)))))).

Corollary russell_instance
  : AxiomSchema.instance_of [] (separation_schema []) russell.
Proof.
  AxiomSchema.schema_instance (separation_schema []).
Qed.

Lemma russell_contradiction (Gamma : ensemble (frm L_in)) (Delta : env L_in) (p : frm L_in) (p' : frm L_in)
  (RULE : envs_entails Gamma Delta (Iff_frm p (Con_frm p' (Neg_frm p))))
  (IN : envs_entails Gamma Delta p')
  : envs_entails Gamma Delta Bot_frm.
Proof.
  unfold envs_entails in *.
  iPoseProof RULE as "rule". iDestruct "rule" as "[forward backward]".
  iAssert (Neg_frm p) as "reject".
  - iIntro "hp".
    iAssert (Con_frm p' (Neg_frm p)) as "both".
    + iApply "forward". iExact "hp".
    + iDestruct "both" as "[_ reject]". iApply "reject". iExact "hp".
  - iApply "reject". iApply "backward". iSplit.
    + iExact IN.
    + iExact "reject".
Qed.

Lemma russell_elim (T : FolTheory.Theory L_in)
  (RULE : FolTheory.ofTheory T ⊢ russell)
  : FolTheory.ofTheory T ⊢ Neg_frm (Exs_frm 0 (All_frm 2 (member 2 0))).
Proof.
  iIntro "u". iDestructExistsRaw "u" as 0 "all".
  iAssert (Exs_frm 1 (All_frm 2 (Iff_frm (member 2 1) (Con_frm (member 2 0) (Neg_frm (member 2 2))))) : frm L_in) as "b".
  - iApply RULE.
  - iDestructExistsRaw "b" as 1 "rule".
    apply russell_contradiction with (p := member 1 1) (p' := member 1 0).
    + iApply "rule".
    + iApply "all".
Qed.

Example no_universal_set
  : FolTheory.ofTheory theory ⊢ Neg_frm (Exs_frm 0 (All_frm 2 (member 2 0))).
Proof.
  apply russell_elim. unfold russell. iApplySchema separation_schema.
Qed.

End SetTheory.

End FolProofModeExamples.

Module FolHoasExamples.

Import ListNotations.
Import FolNotations.
Import FolHilbert.
Import FolHoas.
Import FolProofMode.

#[local] Open Scope string_scope.
Import HoasNotations.

#[local] Infix "\in" := E.In.

#[local] Tactic Notation "image_instance" constr(args) :=
  lazymatch goal with
  | |- AxiomSchema.instance_of _ (to_schema ?h ?ws) ?p =>
    let result := eval vm_compute in (apply_images h ws args) in
    lazymatch result with
    | Some ?q =>
      eapply AxiomSchema.instance_of_alpha with (p' := q);
      [apply apply_images_sound with (images := args) | rewrite <- AxiomSchema.formula_alphab_spec];
      vm_compute; reflexivity
    end
  end.

Module Arithmetic.

#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.

Section TERMS.

Context {V : Set} {M : Set}.

Definition hzero : htrm L_arith V M :=
  @hCon L_arith V M Zero_sym.

Definition hsucc (t : htrm L_arith V M) : htrm L_arith V M :=
  @hFun L_arith V M Succ_sym (hCons 0 t hNil).

Definition hplus (t : htrm L_arith V M) (t' : htrm L_arith V M) : htrm L_arith V M :=
  @hFun L_arith V M Plus_sym (hCons 1 t (hCons 0 t' hNil)).

End TERMS.

(** A binder is compiled from an open body. Inspecting the argument before
    substitution can give a different result from opening that body at zero. *)
Definition inspect_argument {V : Set} {M : Set} (t : htrm L_arith V M) : hfrm L_arith V M :=
  match t with hVar _ => hEq t t | _ => hBot end.

Definition inspection_h : checked_schema L_arith :=
  mk_checked_schema (fun V => fun M => hBody (∀ₕ x, inspect_argument x)) eq_refl.

Example inspect_before_substitution
  : @inspect_argument nat nat hzero = hBot /\ AxiomSchema.instance_of [] (to_schema inspection_h []) (All_frm 0 (Eqn_frm (Var_trm 0) (Var_trm 0))) /\ subst_frm (one_subst 0 Zero) (Eqn_frm (Var_trm 0) (Var_trm 0)) = Eqn_frm Zero Zero.
Proof.
  splits; try reflexivity. image_instance (@nil (himage L_arith)).
Qed.

Definition mixed_h : checked_schema L_arith :=
  mk_checked_schema (fun V => fun M => hFunction 1 (fun f => hPredicate 2 (fun P => hBody (∀ₕ x, P (f x) x)))) eq_refl.

Definition successor_image : himage L_arith :=
  hTrmImage [0] (Succ (Var_trm 0)).

Definition equation_image : himage L_arith :=
  hFrmImage [0; 1] (Eqn_frm (Var_trm 0) (Var_trm 1)).

Example mixed_images
  : AxiomSchema.instance_of [] (to_schema mixed_h []) (All_frm 0 (Eqn_frm (Succ (Var_trm 0)) (Var_trm 0))).
Proof.
  image_instance [successor_image; equation_image].
Qed.

Example reject_reordered_images
  : schema_images mixed_h [] [equation_image; successor_image] = None.
Proof.
  reflexivity.
Qed.

Example reject_duplicate_formals
  : schema_images mixed_h [] [successor_image; hFrmImage [0; 0] (Eqn_frm (Var_trm 0) (Var_trm 0))] = None.
Proof.
  reflexivity.
Qed.

Definition q3_h : checked_schema L_arith :=
  mk_checked_schema (fun V => fun M => hBody (∀ₕ x, hEq (hplus x hzero) x)) eq_refl.

Definition q4_h : checked_schema L_arith :=
  mk_checked_schema (fun V => fun M => hBody (∀ₕ x, ∀ₕ y, hEq (hplus x (hsucc y)) (hsucc (hplus x y)))) eq_refl.

Definition induction_h : checked_schema L_arith :=
  mk_checked_schema (fun V => fun M => hPredicate 1 (fun P => hBody (hImp (P hzero) (hImp (∀ₕ x, hImp (P x) (P (hsucc x))) (∀ₕ x, P x))))) eq_refl.

Definition PA_h : FolTheory.Theory L_arith :=
  SchemaTheory.theory (family [q3_h; q4_h; induction_h]).

Example reject_free
  : @hschema_wf L_arith (fun V => fun M => hBody (hEq (hFree 0) hzero)) = false.
Proof.
  reflexivity.
Qed.

Example reject_sort
  : @hschema_wf L_arith (fun V => fun M => hBind hIndividual 0 (fun i => hBody (hPred i 0 hNil))) = false.
Proof.
  reflexivity.
Qed.

Example reject_arity
  : @hschema_wf L_arith (fun V => fun M => hBind hFormula 1 (fun i => hBody (hPred i 0 hNil))) = false.
Proof.
  reflexivity.
Qed.

Example reject_unbound
  : @hfrm_wf L_arith [] 0 (hEq (hVar 0) hzero) = false.
Proof.
  reflexivity.
Qed.

Definition left_zero : frm L_arith :=
  Eqn_frm (Plus Zero (Var_trm 1)) (Var_trm 1).

Definition left_successor : frm L_arith :=
  Eqn_frm (Plus (Succ (Var_trm 0)) (Var_trm 1)) (Succ (Plus (Var_trm 0) (Var_trm 1))).

Example reject_images
  : schema_images induction_h [] [] = None /\ schema_images induction_h [] [hTrmImage [1] Zero] = None /\ schema_images induction_h [] [hFrmImage [1; 2] left_zero] = None /\ schema_images induction_h [] [hFrmImage [1] left_successor] = None /\ schema_images induction_h [] [hFrmImage [1] left_zero; hFrmImage [1] left_zero] = None.
Proof.
  splits; reflexivity.
Qed.

Example parameter_image
  : images_parameters [hFrmImage [1] left_successor] = [0] /\ AxiomSchema.instance_of [0] (to_schema induction_h [0]) (Ind_frm 1 left_successor).
Proof.
  split; [reflexivity | ]. image_instance [hFrmImage [1] left_successor].
Qed.

Example parameter_image_PA
  : AxiomSchema.instance_of [0] (ind_schema_in [0]) (Ind_frm 1 left_successor).
Proof.
  rewrite ind_instance_in_iff. exists left_successor. split; [ | reflexivity].
  intros z FREE. rewrite <- fv_is_free_in_frm in FREE. change (In z [0; 1; 0; 1]) in FREE. change (In z [0] \/ z = 1). simpl in *. intuition congruence.
Qed.

Lemma Q3_h
  : FolTheory.ofTheory PA_h ⊢ Q3_frm.
Proof.
  eapply SchemaTheory.proves_instance with (ws := []) (S := to_schema q3_h []).
  - apply family_member. now left.
  - image_instance (@nil (himage L_arith)).
Qed.

Lemma Q4_h
  : FolTheory.ofTheory PA_h ⊢ Q4_frm.
Proof.
  eapply SchemaTheory.proves_instance with (ws := []) (S := to_schema q4_h []).
  - apply family_member. right. now left.
  - image_instance (@nil (himage L_arith)).
Qed.

(** A successful match on a conclusion must recover both premises. *)
Definition chain : checked_schema L_arith :=
  mk_checked_schema (fun V => fun M => hBody (hImp (hEq hzero hzero) (hImp (hEq (hsucc hzero) (hsucc hzero)) (hEq (hplus hzero hzero) hzero)))) eq_refl.

Definition conclusion : frm L_arith :=
  Eqn_frm (Plus Zero Zero) Zero.

Definition instance_chain : frm L_arith :=
  Imp_frm (Eqn_frm Zero Zero) (Imp_frm (Eqn_frm (Succ Zero) (Succ Zero)) conclusion).

Definition rejecting : AxiomSchema.schema (L := L_arith) [] :=
  AxiomSchema.mk_schema [] (compile [] chain.(source)) (compile_typing [] chain.(source) chain.(checked)) (fun _ => False).

Definition reject_all : AxiomSchema.condition_checker [] rejecting.
Proof.
  refine {| AxiomSchema.conditionb := fun _ => false |}.
  intros theta TYPED. split; [discriminate | contradiction].
Defined.

Example search_premises
  : schema_consequence [] (to_schema chain []) (to_schema_automatic_condition chain []).(AxiomSchema.automatic_checker) conclusion = Some instance_chain.
Proof.
  vm_compute. reflexivity.
Qed.

Example reject_original_condition
  : fmap snd (schema_search [] rejecting conclusion) = Some instance_chain /\ schema_consequence [] rejecting reject_all conclusion = None /\ ~ AxiomSchema.instance_of [] rejecting instance_chain.
Proof.
  splits.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros [sigma TYPED p CONDITION RESULT ALPHA]. exact CONDITION.
Qed.

Example reject_outside
  : ~ to_schema chain [] \in family [q3_h; q4_h; induction_h] [].
Proof.
  intros [h EQ IN]. destruct IN as [<- | [<- | [<- | IN]]]; [ | | | contradiction].
  - discriminate.
  - discriminate.
  - discriminate.
Qed.

Example zero_add_h
  : FolTheory.ofTheory PA_h ⊢ All_frm 1 left_zero.
Proof.
  unfold left_zero. iIntros "%x".
  iInduction "x" using (to_schema induction_h).
  - iPoseSchema q3_h as "h3". iApply "h3".
  - iIntros "%x ih".
    iPoseSchema q4_h as "h4".
    iRewrite "h4". iRewrite "ih". iReflexivity.
Qed.

Example succ_add_h
  : FolTheory.ofTheory PA_h ⊢ All_frm 0 (All_frm 1 left_successor).
Proof.
  pose proof Q3_h as ZERO. pose proof Q4_h as SUCC.
  iForall 0. iForall 1. iInduction 1 using induction_h as "ih".
  - iStopProof. PASolver.pa_simpl.
  - iStopProof. PASolver.pa_simpl.
Qed.

Example induction_revert
  : FolTheory.ofTheory PA_h ⊢ Imp_frm (Eqn_frm (Var_trm 1) (Var_trm 1)) left_zero.
Proof.
  iIntro "hx". Fail iInduction 1 using induction_h as "ih".
  iRevert "hx". iInduction 1 using induction_h as "ih".
  - iIntro "hx". iApply zero_add_h.
  - iIntro "hx". iApply zero_add_h.
Qed.

Example apply_chain
  : FolTheory.ofTheory (SchemaTheory.theory (family [chain])) ⊢ conclusion.
Proof.
  iApplySchema chain.
  - iReflexivity.
  - iReflexivity.
Qed.

Example reject_missing_schema
  : FolTheory.ofTheory PA_h ⊢ conclusion.
Proof.
  Fail iApplySchema chain. iApply Q3_h.
Qed.

End Arithmetic.

Module SetTheory.

#[local] Existing Instance ZfcFramework.function_symbols_hasEqDec.
#[local] Existing Instance ZfcFramework.relation_symbols_hasEqDec.
#[local] Existing Instance ZfcFramework.constant_symbols_hasEqDec.

Definition hmem {V : Set} {M : Set} (t : htrm ZfcFramework.L_in V M) (t' : htrm ZfcFramework.L_in V M) : hfrm ZfcFramework.L_in V M :=
  @hRel ZfcFramework.L_in V M ZfcFramework.sym_In (hCons 1 t (hCons 0 t' hNil)).

Definition separation_h : checked_schema ZfcFramework.L_in :=
  mk_checked_schema (fun V => fun M => hPredicate 2 (fun P => hBody (∀ₕ a, ∃ₕ b, ∀ₕ x, hIff (hmem x b) (hAnd (hmem x a) (P x a))))) eq_refl.

Section REPLACEMENT.

Context {V : Set} {M : Set}.

#[local] Abbreviation term := (htrm ZfcFramework.L_in V M).
#[local] Abbreviation formula := (hfrm ZfcFramework.L_in V M).

Definition functional (P : term -> term -> term -> formula) (a : term) : formula :=
  ∀ₕ x, hImp (hmem x a) (∃ₕ y, hAnd (P x y a) (∀ₕ z, hImp (P x z a) (hEq z y))).

Definition image (P : term -> term -> term -> formula) (a : term) : formula :=
  ∃ₕ b, ∀ₕ y, hIff (hmem y b) (∃ₕ x, hAnd (hmem x a) (P x y a)).

End REPLACEMENT.

Definition replacement_h : checked_schema ZfcFramework.L_in :=
  mk_checked_schema (fun V => fun M => hPredicate 3 (fun P => hBody (∀ₕ a, hImp (functional P a) (image P a)))) eq_refl.

Definition Z_h : FolTheory.Theory ZfcFramework.L_in :=
  SchemaTheory.theory (family [separation_h; replacement_h]).

Definition identity : himage ZfcFramework.L_in :=
  hFrmImage [0; 1; 2] (Eqn_frm (Var_trm 0) (Var_trm 1)).

Example identity_instance_h
  : AxiomSchema.instance_of [] (to_schema replacement_h []) ZfcFramework.Examples.identity_formula.
Proof.
  image_instance [identity].
Qed.

Example identity_instance
  : FolTheory.ofTheory ZfcFramework.theory ⊢ ZfcFramework.Examples.identity_formula.
Proof.
  apply ZfcFramework.replacement_proves with (ws := []).
  exact ZfcFramework.Examples.replacement_identity_instance.
Qed.

Definition member : ivar -> ivar -> frm ZfcFramework.L_in :=
  ZfcFramework.member.

Definition russell : himage ZfcFramework.L_in :=
  hFrmImage [0; 1] (Neg_frm (member 0 0)).

Example russell_instance_h
  : AxiomSchema.instance_of [] (to_schema separation_h []) FolProofModeExamples.SetTheory.russell.
Proof.
  image_instance [russell].
Qed.

Example no_universal_set_h
  : FolTheory.ofTheory Z_h ⊢ Neg_frm (Exs_frm 0 (All_frm 2 (member 2 0))).
Proof.
  apply FolProofModeExamples.SetTheory.russell_elim.
  iPoseSchema separation_h with [russell] as "sep". iApply "sep".
Qed.

Example replacement_duplicate_binder_collision_h
  : AxiomSchema.instance_of [2; 2] (to_schema replacement_h [2; 2]) (All_frm 0 (Imp_frm (All_frm 1 (Imp_frm (member 1 0) (Exs_frm 3 (Con_frm (Con_frm (Eqn_frm (Var_trm 1) (Var_trm 3)) (member 1 2)) (All_frm 4 (Imp_frm (Con_frm (Eqn_frm (Var_trm 1) (Var_trm 4)) (member 1 2)) (Eqn_frm (Var_trm 4) (Var_trm 3)))))))) (Exs_frm 1 (All_frm 3 (Iff_frm (member 3 1) (Exs_frm 4 (Con_frm (member 4 0) (Con_frm (Eqn_frm (Var_trm 4) (Var_trm 3)) (member 4 2))))))))).
Proof.
  image_instance [hFrmImage [0; 1; 3] (Con_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (member 0 2))].
Qed.

Definition identity_functional : frm ZfcFramework.L_in :=
  All_frm 1 (Imp_frm (member 1 0) (Exs_frm 2 (Con_frm (Eqn_frm (Var_trm 1) (Var_trm 2)) (All_frm 3 (Imp_frm (Eqn_frm (Var_trm 1) (Var_trm 3)) (Eqn_frm (Var_trm 3) (Var_trm 2))))))).

Lemma identity_functional_h
  : FolTheory.ofTheory Z_h ⊢ identity_functional.
Proof.
  unfold identity_functional. apply for_All_I; [intros p IN | ].
  - eapply SchemaTheory.ofTheory_closed. exact IN.
  - iIntro "in". iExists (@Var_trm ZfcFramework.L_in 1). iSplit.
    + iReflexivity.
    + iForall 3. iIntro "eq". iSymmetry. iExact "eq".
Qed.

Definition identity_image : frm ZfcFramework.L_in :=
  Exs_frm 1 (All_frm 3 (Iff_frm (member 3 1) (Exs_frm 4 (Con_frm (member 4 0) (Eqn_frm (Var_trm 4) (Var_trm 3)))))).

Example identity_image_h
  : FolTheory.ofTheory Z_h ⊢ All_frm 0 identity_image.
Proof.
  iForall 0. Fail iPoseSchema replacement_h with [russell] as "replace".
  iPoseSchema replacement_h with [identity] as "replace".
  iSpecialize "replace" with (@Var_trm ZfcFramework.L_in 0).
  iApply "replace". iApply identity_functional_h.
Qed.

End SetTheory.

End FolHoasExamples.

Module FolProofTheoryExamples.

Import ListNotations.
Import FolProofTheory.
Import FolSequent.

#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.

Fixpoint visit_nd {Gamma : list (frm L_arith)} {A : frm L_arith} (PF : nd_proof Gamma A) : nat :=
  match PF with
  | ND_HYP _ _ _ => 1
  | ND_IMP_I _ _ _ pf => S (visit_nd pf)
  | ND_IMP_E _ _ _ pf pf' => S (visit_nd pf + visit_nd pf')
  | ND_NEG_I _ _ _ pf pf' => S (visit_nd pf + visit_nd pf')
  | ND_NEG_E _ _ _ pf pf' => S (visit_nd pf + visit_nd pf')
  | ND_RAA _ _ _ pf pf' => S (visit_nd pf + visit_nd pf')
  | ND_ALL_I _ _ _ _ _ _ pf => S (visit_nd pf)
  | ND_ALL_E _ _ _ _ pf => S (visit_nd pf)
  | ND_EQN_I _ _ => 1
  | ND_EQN_E _ _ _ _ _ pf pf' => S (visit_nd pf + visit_nd pf')
  end.

Definition visit_h {Gamma : list (frm L_arith)} {A : frm L_arith} : proof Gamma A -> nat :=
  proof_nodes.

Definition visit_hp {Gamma : list (frm L_arith)} {A : frm L_arith} : hproof Gamma A -> nat :=
  hproof_nodes.

Definition V : ivar -> trm L_arith :=
  Var_trm.

Definition R (x : ivar) : frm L_arith :=
  Eqn_frm (V x) Zero.

Definition P : frm L_arith :=
  R 0.

Definition Q : frm L_arith :=
  R 1.

Definition U : frm L_arith :=
  R 2.

Definition G : frm L_arith :=
  All_frm 0 (All_frm 1 (Eqn_frm (V 0) (V 1))).

Definition C : frm L_arith :=
  All_frm 2 (Eqn_frm (V 4) (V 2)).

Definition D : frm L_arith :=
  Eqn_frm (V 4) (V 5).

Definition principal {Gamma : list (frm L_arith)} {Delta : list (frm L_arith)} {n : nat} {n' : nat} (A : frm L_arith) (LEFT : lk_proof false n Gamma (A :: Delta)) (RIGHT : lk_proof false n' (A :: Gamma) Delta) : bool * bool :=
  let r := frm_depth A in
  let k := n + n' in
  let rec := lk_cut_height r (lk_cut_rank r) A (le_n r) k in
  (match lk_cut_right n Gamma _ LEFT A Delta n' RIGHT k rec (le_n _) eq_refl with inl _ => false | inr _ => true end, match lk_cut_left n' _ Delta RIGHT A Gamma n LEFT k rec (le_n _) eq_refl with inl _ => false | inr _ => true end).

Definition cut {Gamma : list (frm L_arith)} {Delta : list (frm L_arith)} {n : nat} {n' : nat} (A : frm L_arith) (LEFT : lk_proof false n Gamma (A :: Delta)) (RIGHT : lk_proof false n' (A :: Gamma) Delta) : lk_proof true (S (Nat.max n n')) Gamma Delta :=
  LK_CUT true _ _ _ A eq_refl (lk_allow_cut _ _ _ (lk_lift false n _ _ LEFT _ (Nat.le_max_l n n'))) (lk_allow_cut _ _ _ (lk_lift false n' _ _ RIGHT _ (Nat.le_max_r n n'))).

Definition eliminate {n : nat} {Gamma : list (frm L_arith)} {Delta : list (frm L_arith)} : lk_proof true n Gamma Delta -> lk_tree false Gamma Delta :=
  lk_cut_elimination n Gamma Delta.

Definition probe {CUT : bool} {Gamma : list (frm L_arith)} {Delta : list (frm L_arith)} (PF : lk_tree CUT Gamma Delta) : (nat * list lk_rule) * list (trm L_arith) :=
  let pf := projT2 PF in (lk_profile pf, lk_terms pf).

#[local]
Tactic Notation "member" :=
  simpl; tauto.

#[local]
Tactic Notation "ax" constr(A) :=
  apply LK_AX with (P := A); [reflexivity | simpl | simpl]; tauto.

#[local]
Tactic Notation "unused" :=
  intros p IN; simpl in IN; repeat destruct IN as [<- | IN]; [reflexivity .. | contradiction].

Definition all_child
  : lk_proof false 2 [G] [Eqn_frm (V 4) (V 3); C; D].
Proof.
  eapply LK_ALL_L with (t := V 4); [now left | ].
  eapply LK_ALL_L with (t := V 3); [now left | ].
  apply LK_AX with (P := Eqn_frm (V 4) (V 3)); [reflexivity | now left | now left].
Defined.

Definition all_left
  : lk_proof false 3 [G] [C; D].
Proof.
  eapply LK_ALL_R with (y := 3); [now left | unused | unused | exact all_child].
Defined.

Definition all_right
  : lk_proof false 1 [C; G] [D].
Proof.
  eapply LK_ALL_L with (t := V 5); [now left | ].
  apply LK_AX with (P := D); [reflexivity | now left | now left].
Defined.

Definition all_cut : lk_proof true 4 [G] [D] :=
  cut C all_left all_right.

Definition all_instance (t : trm L_arith)
  : lk_proof false 2 [G] [Eqn_frm (V 4) t; C; D].
Proof.
  apply lk_eigen_instantiate with (x := 2) (y := 3) (A := Eqn_frm (V 4) (V 2)) (t := t); [exact all_child | unused | unused | reflexivity].
Defined.

Definition duplicate_left
  : lk_proof false 2 [C] [C; D].
Proof.
  eapply LK_ALL_R with (y := 2); [now left | unused | unused | ].
  eapply LK_ALL_L with (t := V 2); [now left | ].
  apply LK_AX with (P := Eqn_frm (V 4) (V 2)); [reflexivity | now left | now left].
Defined.

Definition duplicate_right
  : lk_proof false 1 [C; C] [D].
Proof.
  eapply LK_ALL_L with (t := V 5); [now left | ].
  apply LK_AX with (P := D); [reflexivity | now left | now left].
Defined.

Definition chain : list (frm L_arith) :=
  [P; Imp_frm P Q; Imp_frm Q U].

Definition imp_left
  : lk_proof false 3 chain [Imp_frm P U; U].
Proof.
  eapply LK_IMP_R; [now left | ].
  apply LK_IMP_L with (A := P) (B := Q); [member | ax P | ].
  apply LK_IMP_L with (A := Q) (B := U); [member | ax Q | ax U].
Defined.

Definition imp_right
  : lk_proof false 1 (Imp_frm P U :: chain) [U].
Proof.
  eapply LK_IMP_L; [now left | ax P | ax U].
Defined.

Definition imp_cut : lk_proof true 4 chain [U] :=
  cut (Imp_frm P U) imp_left imp_right.

Definition nested_cut
  : lk_proof true 5 chain [U].
Proof.
  apply LK_CUT with (A := P); [reflexivity | ax P | ].
  exact (lk_weaken true _ _ _ _ _ imp_cut (L.incl_tl P (L.incl_refl _)) (L.incl_refl _)).
Defined.

Definition clash : list (frm L_arith) :=
  [Imp_frm P Q; Neg_frm Q; Neg_frm (Neg_frm P)].

Definition neg_left
  : lk_proof false 3 clash [Neg_frm P].
Proof.
  eapply LK_NEG_R; [now left | ].
  apply LK_IMP_L with (A := P) (B := Q); [member | ax P | ].
  apply LK_NEG_L with (A := Q); [member | ax Q].
Defined.

Definition neg_right
  : lk_proof false 3 (Neg_frm P :: clash) [].
Proof.
  eapply LK_NEG_L; [now left | ].
  apply LK_NEG_L with (A := Neg_frm P); [member | ].
  eapply LK_NEG_R; [now left | ax P].
Defined.

Definition neg_cut : lk_proof true 4 clash [] :=
  cut (Neg_frm P) neg_left neg_right.

Definition all_reindexed
  : lk_proof false 3 [R 6; G] [D; C].
Proof.
  eapply lk_transport with (s := nil_subst); [exact all_left | reflexivity | reflexivity].
Defined.

Definition alpha_reindexed
  : lk_proof false 2 [All_frm 0 (Eqn_frm (V 4) (V 0))] [C; D].
Proof.
  eapply lk_transport with (s := nil_subst); [exact duplicate_left | reflexivity | reflexivity].
Defined.

Definition wide_ax
  : lk_proof true 9 [P] [P].
Proof.
  ax P.
Defined.

Definition derive_bot
  : @lk_tree L_arith false [Bot_frm; eq_axm_frm EqnRefl] [].
Proof.
  apply lk_bot_l; simpl; tauto.
Defined.

Definition contract {A : frm L_arith} : lk_proof false 2 [C] [C; D] -> lk_proof false 2 [C; C] [C; A; D].
Proof.
  intros PF. eapply lk_weaken; [exact PF | | ]; intros p IN; simpl in *; tauto.
Defined.

Definition two_uses : proof [P; P] P :=
  MP _ _ _ _ (MP _ _ _ _ (IMP1 P P) (AXM P)) (AXM P).

Definition repeated_gen
  : proof [P; P] (All_frm 1 P).
Proof.
  apply GEN; [unused | exact two_uses].
Defined.

Definition repeated : hproof [] (Imp_frm P (All_frm 1 P)) :=
  hproof_deduction [] P _ (hproof_lift _ [P; P] _ (@L.incl_cons _ P [P] [P] (or_introl eq_refl) (L.incl_refl [P])) repeated_gen).

Definition permitted
  : hproof [P] (Imp_frm Q (All_frm 1 P)).
Proof.
  apply hproof_deduction. apply hproof_lift with (ps := [P]).
  - apply L.incl_tl. apply L.incl_refl.
  - apply GEN; [unused | apply AXM].
Defined.

Definition replacement
  : nd_proof [Eqn_frm (V 2) (V 3); Imp_frm U Q] (Imp_frm (R 3) Q).
Proof.
  apply ND_EQN_E with (x := 0) (A := Imp_frm P Q) (t := V 2) (t' := V 3).
  - apply ND_HYP. now left.
  - apply ND_HYP. right. now left.
Defined.

Definition renamed : nd_proof [Eqn_frm (V 2) (V 3); Imp_frm U P] (Imp_frm (R 3) P) :=
  nd_transport (one_subst 1 (V 0)) _ [Eqn_frm (V 2) (V 3); Imp_frm U P] _ replacement eq_refl.

Definition instance_rule : frm L_arith :=
  All_frm 0 (Imp_frm P (Lt (V 0) Zero)).

Definition instance_pf : proof [instance_rule; Q] (Lt (V 1) Zero) :=
  MP _ _ Q (Lt (V 1) Zero) (MP _ _ _ _ (FA1 (Imp_frm P (Lt (V 0) Zero)) 0 (V 1)) (AXM instance_rule)) (AXM Q).

Definition cuts_removed {ps : list (frm L_arith)} {A : frm L_arith} (PF : proof ps A) : sigT (fun cs : list (eq_axm L_arith) => lk_tree false (ps ++ L.map eq_axm_frm cs) [A]) :=
  let '(@existT _ _ cs (@existT _ _ n pf)) := hilbert_to_lk ps A PF in @existT _ _ cs (eliminate pf).

Definition round_trip {ps : list (frm L_arith)} {A : frm L_arith} (PF : proof ps A) : hproof ps A :=
  let '(@existT _ _ cs (@existT _ _ n pf)) := cuts_removed PF in lk_to_hilbert false n ps cs A pf.

Definition contracted : lk_proof false 2 [C] [C; D] :=
  lk_transport false _ _ _ (contract (A := D) duplicate_left) nil_subst [C] [C; D] eq_refl eq_refl.

Definition coded {A : frm L_arith} (PF : hproof [] A) : Prop :=
  let '(@existT _ _ ps (pf, _)) := PF in proof_check (fun _ => fun _ => false) (code_proof (fun _ => 0) pf) = res (encode_list id (L.map code_frm ps)) (code_frm A).

Lemma coded_closed (A : frm L_arith) (PF : hproof [] A)
  : coded PF.
Proof.
  destruct PF as [ps [pf INCL]]. unfold coded. apply code_proof_spec.
  intros p IN. exact (False_rect _ (INCL p IN)).
Qed.

Example round_trip_coded
  : coded (round_trip (@EQN_SYM L_arith)).
Proof.
  apply coded_closed.
Qed.

Example fresh_empty
  : @fresh_ivar L_arith [] = 1.
Proof.
  vm_compute. reflexivity.
Qed.

Example fresh_avoid_tail
  : fresh_ivar [G; C; D] = 6.
Proof.
  vm_compute. reflexivity.
Qed.

Example canonical_is_not_syntax
  : (if B.decide (C = subst_frm nil_subst C) then true else false) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example canonical_idempotent
  : subst_frm nil_subst (subst_frm nil_subst C) = subst_frm nil_subst C.
Proof.
  vm_compute. reflexivity.
Qed.

Example canonical_witness
  : subst_incl_witness nil_subst [D; All_frm 0 (Eqn_frm (V 4) (V 0)); C] C = Some (All_frm 0 (Eqn_frm (V 4) (V 0))).
Proof.
  vm_compute. reflexivity.
Qed.

Example canonical_missing
  : subst_incl_witness nil_subst [D; G] C = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example exchange_success
  : subst_incl nil_subst [D; G] [G; C; D] = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example contraction_success
  : subst_incl nil_subst [C; C] [C] = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example substitution_success
  : subst_incl (one_subst 5 (V 1)) [D] [Eqn_frm (V 4) (V 1)] = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example substitution_failure
  : subst_incl (one_subst 5 (V 1)) [D] [D] = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example substitution_witness
  : proj1_sig (subst_incl_get nil_subst [C] [D; C] C eq_refl (or_introl eq_refl)) = C.
Proof.
  vm_compute. reflexivity.
Qed.

Example principal_universal
  : principal C all_left all_right = (true, true).
Proof.
  vm_compute. reflexivity.
Qed.

Example universal_rank
  : (frm_depth C, frm_depth (subst_frm (one_subst 2 (V 5)) (Eqn_frm (V 4) (V 2)))) = (1, 0).
Proof.
  vm_compute. reflexivity.
Qed.

Example universal_cut_input
  : lk_profile all_cut = (4, [R_CUT; R_ALL_R; R_ALL_L; R_ALL_L; R_AX; R_ALL_L; R_AX]).
Proof.
  vm_compute. reflexivity.
Qed.

Example universal_cut_terms
  : lk_terms all_cut = [V 3; V 4; V 3; V 5].
Proof.
  vm_compute. reflexivity.
Qed.

Example universal_cut_output
  : probe (eliminate all_cut) = (2, [R_ALL_L; R_ALL_L; R_AX], [V 4; V 5]).
Proof.
  vm_compute. reflexivity.
Qed.

Example eigen_instantiate_terms
  : lk_terms (all_instance (V 5)) = [V 4; V 5].
Proof.
  vm_compute. reflexivity.
Qed.

Example eigen_occurs_in_term
  : lk_terms (all_instance (Succ (V 3))) = [V 4; Succ (V 3)].
Proof.
  vm_compute. reflexivity.
Qed.

Example eigen_occurs_in_instance
  : L.nth_error (lk_formulae (all_instance (Succ (V 3)))) 1 = Some (Eqn_frm (V 4) (Succ (V 3))).
Proof.
  vm_compute. reflexivity.
Qed.

Example binder_as_eigenvariable
  : lk_terms duplicate_left = [V 2; V 2].
Proof.
  vm_compute. reflexivity.
Qed.

Example binder_renamed
  : lk_terms alpha_reindexed = [V 6; V 6].
Proof.
  vm_compute. reflexivity.
Qed.

Example binder_renaming_trace
  : lk_profile alpha_reindexed = lk_profile duplicate_left.
Proof.
  vm_compute. reflexivity.
Qed.

Example contracted_terms
  : lk_terms contracted = [V 6; V 6].
Proof.
  vm_compute. reflexivity.
Qed.

Example contracted_trace
  : lk_profile contracted = lk_profile duplicate_left.
Proof.
  vm_compute. reflexivity.
Qed.

Example new_context_eigen
  : lk_terms all_reindexed = [V 7; V 4; V 7].
Proof.
  vm_compute. reflexivity.
Qed.

Example new_context_profile
  : lk_profile all_reindexed = lk_profile all_left.
Proof.
  vm_compute. reflexivity.
Qed.

Example substitute_cut_terms
  : lk_terms (lk_substitute true _ _ _ all_cut (one_subst 5 (V 3))) = [V 5; V 4; V 5; V 3].
Proof.
  vm_compute. reflexivity.
Qed.

Example substitute_cut_profile
  : lk_profile (lk_substitute true _ _ _ all_cut (one_subst 5 (V 3))) = lk_profile all_cut.
Proof.
  vm_compute. reflexivity.
Qed.

Example substitute_cut_output
  : probe (eliminate (lk_substitute true _ _ _ all_cut (one_subst 5 (V 3)))) = (2, [R_ALL_L; R_ALL_L; R_AX], [V 4; V 3]).
Proof.
  vm_compute. reflexivity.
Qed.

Example duplicate_cut_branch
  : principal C duplicate_left duplicate_right = (true, false).
Proof.
  vm_compute. reflexivity.
Qed.

Example duplicate_cut_output
  : probe (eliminate (cut C duplicate_left duplicate_right)) = (1, [R_ALL_L; R_AX], [V 5]).
Proof.
  vm_compute. reflexivity.
Qed.

Example principal_implication
  : principal (Imp_frm P U) imp_left imp_right = (true, true).
Proof.
  vm_compute. reflexivity.
Qed.

Example implication_cut_output
  : probe (eliminate imp_cut) = (2, [R_IMP_L; R_AX; R_IMP_L; R_AX; R_AX], []).
Proof.
  vm_compute. reflexivity.
Qed.

Example principal_negation
  : principal (Neg_frm P) neg_left neg_right = (true, true).
Proof.
  vm_compute. reflexivity.
Qed.

Example negation_cut_input
  : lk_profile neg_cut = (4, [R_CUT; R_NEG_R; R_IMP_L; R_AX; R_NEG_L; R_AX; R_NEG_L; R_NEG_L; R_NEG_R; R_AX]).
Proof.
  vm_compute. reflexivity.
Qed.

Example negation_cut_output
  : probe (eliminate neg_cut) = (4, [R_NEG_L; R_NEG_R; R_IMP_L; R_AX; R_NEG_L; R_AX], []).
Proof.
  vm_compute. reflexivity.
Qed.

Example nested_cut_input
  : lk_profile nested_cut = (5, [R_CUT; R_AX; R_CUT; R_IMP_R; R_IMP_L; R_AX; R_IMP_L; R_AX; R_AX; R_IMP_L; R_AX; R_AX]).
Proof.
  vm_compute. reflexivity.
Qed.

Example nested_cut_output
  : probe (eliminate nested_cut) = (2, [R_IMP_L; R_AX; R_IMP_L; R_AX; R_AX], []).
Proof.
  vm_compute. reflexivity.
Qed.

Example ax_bound
  : (projT1 (eliminate wide_ax), probe (eliminate wide_ax)) = (9, (0, [R_AX], [])).
Proof.
  vm_compute. reflexivity.
Qed.

Example bot_with_reflexivity
  : probe derive_bot = (3, [R_NEG_L; R_ALL_R; R_ALL_L; R_AX], [V 1; V 1]).
Proof.
  vm_compute. reflexivity.
Qed.

Example repeated_gen_result
  : (projT1 repeated, visit_hp repeated) = ([], 32).
Proof.
  vm_compute. reflexivity.
Qed.

Example unused_gen_result
  : (projT1 permitted, visit_hp permitted) = ([P], 4).
Proof.
  vm_compute. reflexivity.
Qed.

Example replacement_avoids_capture
  : subst_frm (one_subst 1 (V 0)) (Imp_frm (R 3) Q) = Imp_frm (R 3) P.
Proof.
  vm_compute. reflexivity.
Qed.

Example replacement_tree
  : visit_nd renamed = 9.
Proof.
  vm_compute. reflexivity.
Qed.

Example replacement_hilbert
  : visit_hp (nd_to_hilbert _ _ renamed) = 349.
Proof.
  vm_compute. reflexivity.
Qed.

Example function_congruence_nd
  : visit_nd (hilbert_to_nd _ _ (@EQN_FUN L_arith Plus_sym)) = 15.
Proof.
  vm_compute. reflexivity.
Qed.

Example relation_congruence_nd
  : visit_nd (hilbert_to_nd _ _ (@EQN_REL L_arith Lt_sym)) = 11.
Proof.
  vm_compute. reflexivity.
Qed.

Example symmetry_nd_hilbert
  : visit_hp (nd_to_hilbert _ _ (hilbert_to_nd _ _ (@EQN_SYM L_arith))) = 149.
Proof.
  vm_compute. reflexivity.
Qed.

Example function_congruence_lk
  : probe (projT2 (cuts_removed (@EQN_FUN L_arith Plus_sym))) = (8, [R_ALL_L; R_ALL_L; R_ALL_L; R_ALL_L; R_IMP_R; R_IMP_L; R_AX; R_IMP_R; R_IMP_L; R_AX; R_AX], [V 2; V 0; V 3; V 1]).
Proof.
  vm_compute. reflexivity.
Qed.

Example relation_congruence_lk
  : probe (projT2 (cuts_removed (@EQN_REL L_arith Lt_sym))) = (10, [R_ALL_L; R_ALL_L; R_ALL_L; R_ALL_L; R_IMP_R; R_IMP_L; R_AX; R_IMP_R; R_IMP_L; R_AX; R_IMP_R; R_IMP_L; R_AX; R_AX], [V 2; V 0; V 3; V 1]).
Proof.
  vm_compute. reflexivity.
Qed.

Example symmetry_code
  : projT1 (cuts_removed (@EQN_SYM L_arith)) = [EqnSym].
Proof.
  vm_compute. reflexivity.
Qed.

Example symmetry_lk
  : probe (projT2 (cuts_removed (@EQN_SYM L_arith))) = (4, [R_ALL_L; R_ALL_L; R_IMP_R; R_IMP_L; R_AX; R_AX], [V 1; V 0]).
Proof.
  vm_compute. reflexivity.
Qed.

Example symmetry_round_trip
  : (projT1 (round_trip (@EQN_SYM L_arith)), visit_hp (round_trip (@EQN_SYM L_arith))) = ([], 1760).
Proof.
  vm_compute. reflexivity.
Qed.

Example reflexivity_round_trip
  : (projT1 (round_trip (@EQN_REFL L_arith)), visit_hp (round_trip (@EQN_REFL L_arith))) = ([], 577).
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_nd
  : visit_nd (hilbert_to_nd _ _ instance_pf) = 73.
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_lk
  : probe (projT2 (hilbert_to_lk _ _ instance_pf)) = (7, [R_CUT; R_CUT; R_IMP_R; R_ALL_L; R_IMP_R; R_IMP_L; R_AX; R_AX; R_IMP_L; R_ALL_R; R_ALL_L; R_IMP_R; R_IMP_L; R_AX; R_AX; R_IMP_R; R_IMP_L; R_AX; R_AX; R_IMP_L; R_AX; R_AX], [V 1; V 2; V 2]).
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_lk_cutfree
  : probe (projT2 (cuts_removed instance_pf)) = (2, [R_ALL_L; R_IMP_L; R_AX; R_AX], [V 1]).
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_support
  : projT1 (round_trip instance_pf) = [Q; instance_rule].
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_round_trip
  : visit_hp (round_trip instance_pf) = 1087.
Proof.
  vm_compute. reflexivity.
Qed.

Example gen_round_trip
  : visit_hp (round_trip repeated_gen) = 1061.
Proof.
  vm_compute. reflexivity.
Qed.

Definition eigen_left
  : lk_proof false 3 [Eqn_frm (V 4) (V 3)] [Exs_frm 2 (Eqn_frm (V 4) (V 2))].
Proof.
  eapply LK_NEG_R; [now left | ].
  eapply LK_ALL_L with (t := V 3); [now left | ].
  eapply LK_NEG_L; [now left | ].
  apply LK_AX with (P := Eqn_frm (V 4) (V 3)); [reflexivity | | now left].
  right. right. now left.
Defined.

Definition eigen_left_instance
  : lk_proof false 3 [Eqn_frm (V 4) (Succ (V 3))] [Exs_frm 2 (Eqn_frm (V 4) (V 2))].
Proof.
  apply lk_eigen_instantiate_left with (x := 2) (y := 3) (A := Eqn_frm (V 4) (V 2)) (t := Succ (V 3)); [exact eigen_left | easy | unused | reflexivity].
Defined.

Example eigen_left_result
  : (lk_profile eigen_left_instance, lk_terms eigen_left_instance) = (3, [R_NEG_R; R_ALL_L; R_NEG_L; R_AX], [Succ (V 3)]).
Proof.
  vm_compute. reflexivity.
Qed.

(** The cut formula is principal on both sides, but the end sequent
    already contains a common atom. *)
Definition cut_neg_ax
  : lk_proof true 2 [P] [P].
Proof.
  apply LK_CUT with (A := Neg_frm P); [reflexivity | | ].
  - eapply LK_NEG_R; [now left | ax P].
  - eapply LK_NEG_L; [now left | ax P].
Defined.

Example principal_neg_ax
  : probe (eliminate cut_neg_ax) = (0, [R_AX], []).
Proof.
  vm_compute. reflexivity.
Qed.

Definition nested_ax
  : lk_proof true 3 [P] [P].
Proof.
  apply LK_CUT with (A := P); [reflexivity | | ax P].
  eapply lk_weaken; [exact cut_neg_ax | apply L.incl_refl | now apply L.incl_tl].
Defined.

Example nested_reduction_ax
  : probe (eliminate nested_ax) = (0, [R_AX], []).
Proof.
  vm_compute. reflexivity.
Qed.

Definition duplicate_nonprincipal
  : lk_proof false 1 [C] [C; D].
Proof.
  eapply LK_ALL_L with (t := V 5); [now left | ].
  apply LK_AX with (P := D); [reflexivity | now left | member].
Defined.

Example duplicate_nonprincipal_result
  : probe (eliminate (cut C duplicate_nonprincipal duplicate_right)) = (1, [R_ALL_L; R_AX], [V 5]).
Proof.
  vm_compute. reflexivity.
Qed.

Example discharge_symmetry_used
  : hproof_nodes (discharge [] (eq_axm_frm (@EqnSym L_arith)) [EqnSym] (hproof_hyp [eq_axm_frm EqnSym] (eq_axm_frm EqnSym) (or_introl eq_refl))) = 9.
Proof.
  rewrite hproof_nodes_discharge_singleton.
  reflexivity.
Qed.

Example discharge_symmetry_unused
  : hproof_nodes (discharge [] (Eqn_frm (@Var_trm L_arith 0) (Var_trm 0)) [EqnSym] (hproof_axiom [eq_axm_frm EqnSym] _ EQN_REFL)) = 7.
Proof.
  rewrite hproof_nodes_discharge_singleton.
  reflexivity.
Qed.

Example discharge_symmetry_duplicate
  : hproof_nodes (discharge [] (eq_axm_frm (@EqnSym L_arith)) [EqnSym; EqnSym] (hproof_hyp [eq_axm_frm EqnSym; eq_axm_frm EqnSym] (eq_axm_frm EqnSym) (or_introl eq_refl))) = 15.
Proof.
  reflexivity.
Qed.

Section COST.

Definition intermediate_hp_nodes {ps : list (frm L_arith)} {A : frm L_arith} (PF : proof ps A) : nat :=
  let '(@existT _ _ cs (@existT _ _ n pf)) := cuts_removed PF in visit_hp (nd_to_hilbert _ _ (lk_single_to_nd false n _ _ pf)).

Definition intermediate_lk_nodes {ps : list (frm L_arith)} {A : frm L_arith} (PF : proof ps A) : nat :=
  let '(@existT _ _ cs (@existT _ _ n pf)) := cuts_removed PF in L.length (lk_rule_trace pf).

Definition intermediate_nd_nodes {ps : list (frm L_arith)} {A : frm L_arith} (PF : proof ps A) : nat :=
  let '(@existT _ _ cs (@existT _ _ n pf)) := cuts_removed PF in visit_nd (lk_single_to_nd false n _ _ pf).

Definition intermediate_profile {ps : list (frm L_arith)} {A : frm L_arith} (PF : proof ps A) : (nat * nat * nat * nat * nat)%type :=
  let '(@existT _ _ cs (@existT _ _ n pf)) := cuts_removed PF in (L.length cs, L.length (lk_rule_trace pf), visit_nd (lk_single_to_nd false n _ _ pf), visit_hp (nd_to_hilbert _ _ (lk_single_to_nd false n _ _ pf)), visit_hp (round_trip PF)).

Lemma intermediate_profile_components (ps : list (frm L_arith)) (A : frm L_arith) (PF : proof ps A)
  : intermediate_profile PF = (L.length (projT1 (cuts_removed PF)), intermediate_lk_nodes PF, intermediate_nd_nodes PF, intermediate_hp_nodes PF, visit_hp (round_trip PF)).
Proof.
  unfold intermediate_profile, intermediate_lk_nodes, intermediate_nd_nodes, intermediate_hp_nodes.
  destruct (cuts_removed PF) as (cs & n & pf). reflexivity.
Qed.

Lemma intermediate_hp_nodes_round_trip (ps : list (frm L_arith)) (A : frm L_arith) (PF : proof ps A)
  (NIL : projT1 (cuts_removed PF) = [])
  : intermediate_hp_nodes PF = visit_hp (round_trip PF).
Proof.
  unfold intermediate_hp_nodes, round_trip.
  symmetry. apply lk_package_nil_nodes. exact NIL.
Qed.

Example instance_eq_axioms_nil
  : projT1 (cuts_removed instance_pf) = [].
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_intermediate_lk_nodes
  : intermediate_lk_nodes instance_pf = 4.
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_intermediate_nd_nodes
  : intermediate_nd_nodes instance_pf = 24.
Proof.
  vm_compute. reflexivity.
Qed.

#[local] Opaque intermediate_profile intermediate_lk_nodes intermediate_nd_nodes intermediate_hp_nodes cuts_removed round_trip nd_to_hilbert lk_single_to_nd.

Example instance_intermediate_hp_nodes
  : intermediate_hp_nodes instance_pf = 1087.
Proof.
  rewrite intermediate_hp_nodes_round_trip by exact instance_eq_axioms_nil.
  exact instance_round_trip.
Qed.

Example instance_intermediate_profile
  : intermediate_profile instance_pf = (0, 4, 24, 1087, 1087).
Proof.
  rewrite intermediate_profile_components, instance_eq_axioms_nil, instance_intermediate_lk_nodes, instance_intermediate_nd_nodes, instance_intermediate_hp_nodes, instance_round_trip.
  reflexivity.
Qed.

End COST.

Section DEDUCTION_COST.

Definition intermediate_deduction_nodes {ps : list (frm L_arith)} {A : frm L_arith} (c : eq_axm L_arith) (PF : proof ps A) : nat :=
  let '(@existT _ _ cs (@existT _ _ n pf)) := cuts_removed PF in hproof_deduction_nodes (eq_axm_frm c) (ps ++ L.map eq_axm_frm cs) A (nd_to_hilbert _ _ (lk_single_to_nd false n _ _ pf)).

Lemma intermediate_deduction_round_trip (ps : list (frm L_arith)) (A : frm L_arith) (c : eq_axm L_arith) (PF : proof ps A)
  (SINGLETON : projT1 (cuts_removed PF) = [c])
  : visit_hp (round_trip PF) = intermediate_deduction_nodes c PF + eq_axm_nodes c + 1.
Proof.
  unfold intermediate_deduction_nodes, round_trip.
  apply lk_package_singleton_nodes. exact SINGLETON.
Qed.

Lemma intermediate_deduction_lower (ps : list (frm L_arith)) (A : frm L_arith) (c : eq_axm L_arith) (PF : proof ps A)
  : intermediate_hp_nodes PF + 2 <= intermediate_deduction_nodes c PF.
Proof.
  unfold intermediate_hp_nodes, intermediate_deduction_nodes.
  destruct (cuts_removed PF) as (cs & n & pf).
  apply deduction_nodes_lower.
Qed.

Lemma intermediate_deduction_upper (ps : list (frm L_arith)) (A : frm L_arith) (c : eq_axm L_arith) (PF : proof ps A)
  : intermediate_deduction_nodes c PF + 8 <= 13 * intermediate_hp_nodes PF.
Proof.
  unfold intermediate_hp_nodes, intermediate_deduction_nodes.
  destruct (cuts_removed PF) as (cs & n & pf).
  apply deduction_nodes_upper.
Qed.

#[local] Opaque intermediate_hp_nodes intermediate_deduction_nodes cuts_removed round_trip nd_to_hilbert lk_single_to_nd.

Corollary symmetry_round_trip_nodes
  : visit_hp (round_trip (@EQN_SYM L_arith)) = 1760.
Proof.
  exact (f_equal snd symmetry_round_trip).
Qed.

Example symmetry_intermediate_deduction_nodes
  : intermediate_deduction_nodes EqnSym (@EQN_SYM L_arith) = 1756.
Proof.
  pose proof symmetry_code as CODE. obtain COST with CODE by intermediate_deduction_round_trip.
  rewrite symmetry_round_trip_nodes in COST.
  change (1760 = intermediate_deduction_nodes EqnSym (@EQN_SYM L_arith) + 3 + 1) in COST. lia.
Qed.

Example symmetry_intermediate_hp_bounds
  : 136 <= intermediate_hp_nodes (@EQN_SYM L_arith) /\ intermediate_hp_nodes (@EQN_SYM L_arith) <= 1754.
Proof.
  pose proof (intermediate_deduction_lower [] _ EqnSym (@EQN_SYM L_arith)) as LOWER.
  pose proof (intermediate_deduction_upper [] _ EqnSym (@EQN_SYM L_arith)) as UPPER.
  rewrite symmetry_intermediate_deduction_nodes in LOWER, UPPER. lia.
Qed.

End DEDUCTION_COST.

Example instance_hilbert_nodes
  : visit_h instance_pf = 5.
Proof.
  reflexivity.
Qed.

Example symmetry_intermediate_nd_nodes
  : intermediate_nd_nodes (@EQN_SYM L_arith) = 36.
Proof.
  vm_compute. reflexivity.
Qed.

(** Instantiating the universal left formula introduces f(c) although the
    end sequent contains only variable arguments. *)
Module Unary.

Definition L_unary : language :=
  {|
    InternalSyntax.function_symbols := unit;
    InternalSyntax.constant_symbols := unit;
    InternalSyntax.relation_symbols := unit;
    InternalSyntax.function_arity_table := fun _ => 1;
    InternalSyntax.relation_arity_table := fun _ => 1;
    InternalSyntax.function_arity_gt_0 := fun _ => le_n 1;
    InternalSyntax.relation_arity_gt_0 := fun _ => le_n 1;
  |}.

Definition atom (t : trm L_unary) : frm L_unary :=
  @Rel_frm L_unary tt (S_trms 0 t O_trms).

Definition witness : trm L_unary :=
  @Fun_trm L_unary tt (S_trms 0 (@Con_trm L_unary tt) O_trms).

Definition Gamma : list (frm L_unary) :=
  [All_frm 0 (atom (Var_trm 0)); atom (Var_trm 1)].

Definition Delta : list (frm L_unary) :=
  [atom (Var_trm 1)].

Definition derivation
  : lk_proof false 1 Gamma Delta.
Proof.
  eapply LK_ALL_L with (x := 0) (t := witness) (A := atom (Var_trm 0)); [now left | ].
  apply LK_AX with (P := atom (Var_trm 1)); [reflexivity | | now left].
  right. right. now left.
Defined.

Example new_argument
  : L.In (atom witness) (lk_formulae derivation).
Proof.
  right. right. right. left. reflexivity.
Qed.

Example relation_origin
  : exists phi : frm L_unary, L.In phi (Gamma ++ Delta) /\ @occurs_atom_head L_unary (Some tt) phi.
Proof.
  eapply lk_cutfree_occurs; [exact new_argument | reflexivity].
Qed.

Example equality_free
  : forall phi, L.In phi (lk_formulae derivation) -> ~ occurs_atom_head None phi.
Proof.
  apply lk_cutfree_equality_free. intros psi [<- | [<- | [<- | F]]]; [discriminate | discriminate | discriminate | contradiction].
Qed.

Inductive variable_arguments : frm L_unary -> Prop :=
  | variable_atom (x : ivar)
    : variable_arguments (atom (Var_trm x))
  | variable_all (x : ivar) (phi : frm L_unary)
    (BODY : variable_arguments phi)
    : variable_arguments (All_frm x phi).

Example end_sequent_variable_arguments
  : forall phi, L.In phi (Gamma ++ Delta) -> variable_arguments phi.
Proof.
  intros phi [<- | [<- | [<- | F]]]; [now repeat econs | econs | econs | contradiction].
Qed.

Example new_function_and_constant
  : ~ variable_arguments (atom witness).
Proof.
  intros VAR. inv VAR.
Qed.

End Unary.

End FolProofTheoryExamples.

Module NamedJudgments.

Import ListNotations.
Import FolHilbert.
Import FolProofMode.
Import FolProofTheory.
Import FolSequent.

#[local] Open Scope string_scope.

Section EXAMPLES.

Context {L : language}.
Context (Gamma : ensemble (frm L)) (x : ivar) (t : trm L) (phi : frm L) (psi : frm L).

Let A : frm L :=
  All_frm x (Imp_frm phi psi).

Let B : frm L :=
  subst_frm (one_subst x t) phi.

Let C : frm L :=
  subst_frm (one_subst x t) psi.

Let Delta : env L :=
  Esnoc (Esnoc Enil "rule" A) "hp" B.

Example used_hypotheses
  : proof [A; B] C.
Proof.
  exact (MP _ _ B C (MP _ _ _ _ (FA1 (Imp_frm phi psi) x t) (AXM A)) (AXM B)).
Defined.

Example support_order
  : env_formulae Delta = [B; A] /\ env_imp Delta C = Imp_frm A (Imp_frm B C).
Proof.
  split; reflexivity.
Qed.

Example support_inclusion
  : env_ctx Gamma Delta ⊢ C.
Proof.
  exists [A; B]. split; [ | exact (inhabits used_hypotheses)].
  intros p IN. rewrite env_ctx_iff. right. change (List.In p [B; A]). change (List.In p [A; B]) in IN. simpl in *. tauto.
Qed.

Example named_instance
  : envs_entails Gamma Delta C.
Proof.
  unfold Delta, A, B, C. iSpecializeRaw "rule" with t. iApply "rule". iExact "hp".
Qed.

Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.

Example named_nd
  : nd_proves (env_ctx Gamma Delta) C.
Proof.
  rewrite nd_proves_iff_proves'. change (envs_entails Gamma Delta C). exact named_instance.
Qed.

Example named_lk
  : lk_proves (env_ctx Gamma Delta) C.
Proof.
  rewrite lk_proves_iff_proves'. change (envs_entails Gamma Delta C). exact named_instance.
Qed.

Example named_cutfree
  : lk_cutfree_proves (env_ctx Gamma Delta) C.
Proof.
  rewrite <- proves_iff_lk_cutfree_proves'. change (envs_entails Gamma Delta C). exact named_instance.
Qed.

End EXAMPLES.

End NamedJudgments.
