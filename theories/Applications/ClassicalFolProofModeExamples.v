Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ClassicalFacts.
Require Import PnV.Prelude.X.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Math.SetTheory.
Require Import PnV.Math.ClassicalSetTheory.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.ClassicalAdvancedFol.
Require Import PnV.System.FolProofMode.
Require Import PnV.System.ClassicalFolProofMode.
Require Import PnV.Applications.FolProofModeExamples.

Module ClassicalFolProofModeExamples.

Import FolHilbert.
Import FolModel.
Import FolProofMode.
Import ClassicalFolProofMode.

#[local] Open Scope string_scope.
#[local] Infix "\in" := E.In.

Section TYPES.

Context {L : language}.

Example type_mp (xs : list ivar) (p : FolStone.t L xs) (phi : scoped_frm L xs) (psi : scoped_frm L xs)
  (STEP : sImp phi psi \in FolStone.theory p)
  (IN : phi \in FolStone.theory p)
  : psi \in FolStone.theory p.
Proof.
  rewrite FolStone.mem_iff_proves in STEP, IN |- *.
  iApply STEP. iExact IN.
Qed.

Example realized_type_proves (xs : list ivar) (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (phi : scoped_frm L xs)
  : satisfies_frm S rho (proj1_sig phi) <-> FolStone.of_type (FolStone.theory (FolStone.of_model (xs := xs) S rho)) ⊢ proj1_sig phi.
Proof.
  rewrite <- FolStone.mem_iff_proves. reflexivity.
Qed.

Lemma type_fresh (xs : list ivar) (P : ensemble (scoped_frm L xs)) (y : ivar)
  (OUT : ~ List.In y xs)
  : is_not_free_in_frms y (FolStone.of_type P).
Proof.
  intros phi IN. unfold FolStone.of_type in IN. rewrite E.in_image_iff in IN.
  destruct IN as (psi & -> & _). rewrite <- not_true_iff_false.
  intros FREE. exact (OUT (proj2_sig psi y FREE)).
Qed.

Example type_generalize (xs : list ivar) (p : FolStone.t L xs) (y : ivar) (phi : frm L)
  (OUT : ~ List.In y xs)
  : FolStone.of_type (FolStone.theory p) ⊢ All_frm y (Imp_frm phi phi).
Proof.
  assert (FRESH : is_not_free_in_frms y (FolStone.of_type (FolStone.theory p))) by now apply type_fresh.
  iForallRaw y. iIntro "hp". iExact "hp".
Qed.

Example partial_type_generalize (xs : list ivar) (P : ensemble (scoped_frm L xs)) (y : ivar) (phi : scoped_frm L xs)
  (OUT : ~ List.In y xs)
  (IN : phi \in P)
  : FolStone.of_type P ⊢ All_frm y (proj1_sig phi).
Proof.
  assert (FRESH : is_not_free_in_frms y (FolStone.of_type P)) by now apply type_fresh.
  assert (HYP : proj1_sig phi \in FolStone.of_type P).
  { apply E.In_image with (x := phi); [reflexivity | exact IN]. }
  iForallRaw y. eapply proves_alpha_proves with (p := proj1_sig phi).
  - now apply for_ByHyp.
  - symmetry. apply subst_nil_frm. intros x _. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x = y)); congruence.
Qed.

Example inserted_not_fresh (Gamma : ensemble (frm L)) (y : ivar) (y' : ivar)
  : ~ is_not_free_in_frms y (E.insert (Eqn_frm (Var_trm y) (Var_trm y')) Gamma).
Proof.
  intros FRESH.
  assert (IN : Eqn_frm (Var_trm y) (Var_trm y') \in E.insert (Eqn_frm (Var_trm y) (Var_trm y')) Gamma) by now left.
  obtain ABSURD with IN by FRESH. simpl in ABSURD. rewrite is_free_in_trm_unfold, Nat.eqb_refl in ABSURD. discriminate.
Qed.

Example type_generalize_avoid (xs : list ivar) (p : FolStone.t L xs) (y : ivar) (y' : ivar) (phi : frm L)
  : E.insert (Eqn_frm (Var_trm y) (Var_trm y')) (FolStone.of_type (FolStone.theory p)) ⊢ All_frm y (Imp_frm phi phi).
Proof.
  set (z := S (maxs (y :: y' :: xs) + last_ivar_frm (All_frm y (Imp_frm phi phi)))).
  assert (OUT : ~ List.In z (y :: y' :: xs)).
  { intros IN. obtain LE with IN by in_maxs_ge. unfold z in LE. lia. }
  assert (FRESH : is_not_free_in_frms z (E.insert (Eqn_frm (Var_trm y) (Var_trm y')) (FolStone.of_type (FolStone.theory p)))).
  { intros psi [-> | IN].
    - simpl in OUT |- *. rewrite !is_free_in_trm_unfold, Bool.orb_false_iff, !Nat.eqb_neq. intuition congruence.
    - eapply type_fresh; [ | exact IN]. intros IN'. apply OUT. right. now right.
  }
  assert (FREE : is_free_in_frm z (All_frm y (Imp_frm phi phi)) = false).
  { apply last_ivar_frm_gt. unfold z. lia. }
  Fail (iForallRaw y;
    lazymatch goal with
    | |- is_not_free_in_frms y (E.insert (Eqn_frm (Var_trm y) (Var_trm y')) (FolStone.of_type (FolStone.theory p))) => fail "open base"
    | _ => idtac
    end).
  iForallRaw z. iIntro "hp". iExact "hp".
Qed.

End TYPES.

Section MODELS.

Context {L : language}.
Context (M : FolModel.StructureOf L) (T : FolTheory.Theory L) (rho : ivar -> M.(domain_of_discourse)).

Example model_theorem (phi : frm L)
  (MODEL : FolModel.models M T)
  (RULE : FolTheory.ofTheory T ⊢ phi)
  : satisfies_frm M rho phi.
Proof.
  iModel MODEL. iExact RULE.
Qed.

Example model_rule (T' : FolTheory.Theory L) (phi : frm L) (psi : frm L)
  (MODEL : FolModel.models M T)
  (RULE : FolTheory.ofTheory T ⊢ Imp_frm phi psi)
  (RULE' : FolTheory.ofTheory T' ⊢ Imp_frm phi psi)
  (SAT : satisfies_frm M rho phi)
  : satisfies_frm M rho psi.
Proof.
  iModel MODEL using SAT as "hp".
  Fail iApply RULE'.
  iApply RULE. iExact "hp".
Qed.

Example model_exists_map (x : ivar) (phi : frm L) (psi : frm L)
  (MODEL : FolModel.models M T)
  (ALL : satisfies_frm M rho (All_frm x (Imp_frm phi psi)))
  (EX : satisfies_frm M rho (Exs_frm x phi))
  : satisfies_frm M rho (Exs_frm x psi).
Proof.
  mObtain EX as d SAT.
  mSpecialize ALL with d as STEP.
  mWitness d.
  Fail iModel MODEL using SAT ALL as "hp hstep".
  Fail iModel MODEL using SAT STEP as "hp hp".
  Fail iModel MODEL using SAT STEP as "hp".
  Fail iModel MODEL using SAT as "hp hstep".
  iModel MODEL using SAT STEP as "hp hstep".
  iApply "hstep". iExact "hp".
Qed.

Example model_instance_mp (x : ivar) (d : M.(domain_of_discourse)) (phi : frm L) (psi : frm L)
  (MODEL : FolModel.models M T)
  (ALL : satisfies_frm M rho (All_frm x (Imp_frm phi psi)))
  (SAT : satisfies_frm M (upd_env x d rho) phi)
  : satisfies_frm M (upd_env x d rho) psi.
Proof.
  mSpecialize ALL with d as STEP.
  iModel MODEL using SAT STEP as "hp hstep".
  iApply "hstep". iExact "hp".
Qed.

Example model_change_assignment (x : ivar) (d : M.(domain_of_discourse)) (phi : frm L) (psi : frm L)
  (MODEL : FolModel.models M T)
  (SAT : satisfies_frm M rho phi)
  (STEP : satisfies_frm M (upd_env x d rho) (Imp_frm phi psi))
  (FREE : is_free_in_frm x phi = false)
  : satisfies_frm M (upd_env x d rho) psi.
Proof.
  Fail iModel MODEL using SAT as "hp".
  assert (SAT' : satisfies_frm M (upd_env x d rho) phi).
  { unfold satisfies_frm. rewrite <- not_free_no_effect_on_interpret_frm by exact FREE. exact SAT. }
  iModel MODEL using SAT' STEP as "hp hstep".
  iApply "hstep". iExact "hp".
Qed.

End MODELS.

Section OPEN_BASE.

Context {L : language}.
Context (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (Gamma : ensemble (frm L)).

Example open_base_mp (rho' : ivar -> S.(domain_of_discourse)) (phi : frm L) (psi : frm L)
  (BASE : satisfies_frms S rho Gamma)
  (BASE' : satisfies_frms S rho' Gamma)
  (SAT : satisfies_frm S rho phi)
  (STEP : satisfies_frm S rho (Imp_frm phi psi))
  : satisfies_frm S rho psi.
Proof.
  Fail iModel BASE'.
  Fail iModel BASE using SAT BASE as "hp hstep".
  iModel BASE using SAT SAT STEP as "hp hp' hstep".
  iApply "hstep". iExact "hp'".
Qed.

Example finite_contradiction (phi : frm L) (psi : frm L)
  (RULE : Gamma ⊢ Imp_frm phi psi)
  : ~ (satisfies_frms S rho Gamma /\ satisfies_frm S rho phi /\ satisfies_frm S rho (Neg_frm psi)).
Proof.
  intros (BASE & SAT & NEG).
  set (Delta := Esnoc (Esnoc Enil "hp" phi) "hneg" (Neg_frm psi)).
  assert (MODEL : satisfies_frms S rho (env_ctx Gamma Delta)).
  { rewrite satisfies_env_ctx_iff. split; [exact BASE | ].
    econs; [exact NEG | ].
    econs; [exact SAT | econs].
  }
  apply AdvancedFol2.satisfiable_consistent with (Gamma := env_ctx Gamma Delta) (M := S) (env := rho); [exact MODEL | ].
  change (envs_entails Gamma Delta Bot_frm). unfold Delta.
  iApply "hneg". iApply RULE. iExact "hp".
Qed.

End OPEN_BASE.

End ClassicalFolProofModeExamples.

Module FolModelTheoryExamples.

Import FolModel.
Import FolHilbert.
Import FolProofMode.
Import ClassicalFolProofMode.
Import FolDiagram.
Import FolHull.
Import TypeTheoreticImplementation.
Import ListNotations.

#[local] Open Scope string_scope.
#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Definition pure_equality : language :=
  {|
    function_symbols := Empty_set;
    constant_symbols := Empty_set;
    relation_symbols := Empty_set;
    function_arity_table := @Empty_set_rect _;
    relation_arity_table := @Empty_set_rect _;
    function_arity_gt_0 := @Empty_set_rect _;
    relation_arity_gt_0 := @Empty_set_rect _;
  |}.

Definition equality_model (D : Type@{Set_u}) (d : D) : StructureOf pure_equality :=
  {|
    structure := @Build_isStructureOf pure_equality D mkSetoid_from_eq (@Empty_set_rect _) (@Empty_set_rect _) (@Empty_set_rect _) (inhabits d) (@Empty_set_rect _) (@Empty_set_rect _);
    eqProp_eq := fun _ => fun _ => fun EQ => EQ;
  |}.

Definition one : StructureOf pure_equality :=
  equality_model unit tt.

Definition two : StructureOf pure_equality :=
  equality_model bool true.

Definition point (_ : unit) : bool :=
  true.

Example one_embeds_two
  : isEmbedding one two point.
Proof.
  econs; [intros [] [] | intros [] | intros [] | intros []]. reflexivity.
Qed.

Definition singleton_frm (L : language) : frm L :=
  All_frm 0 (All_frm 1 (Eqn_frm (Var_trm 0) (Var_trm 1))).

Example one_satisfies_singleton
  : satisfies_frm one (fun _ => tt) (singleton_frm pure_equality).
Proof.
  intros [] []. reflexivity.
Qed.

Example two_refutes_singleton
  : ~ satisfies_frm two (fun _ => true) (singleton_frm pure_equality).
Proof.
  intros ALL. pose proof (ALL true false) as EQ. discriminate EQ.
Qed.

Example local_truth_not_consequence
  : satisfies_frm one (fun _ => tt) (singleton_frm pure_equality) /\ ~ entails E.empty (singleton_frm pure_equality).
Proof.
  split; [exact one_satisfies_singleton | ].
  intros GLOBAL. apply two_refutes_singleton. apply GLOBAL. intros phi [].
Qed.

Example point_not_elementary
  : ~ isElementary one two point.
Proof.
  intros ELEMENTARY. apply two_refutes_singleton.
  exact (proj1 (ELEMENTARY (fun _ => tt) _) one_satisfies_singleton).
Qed.

Example atomic_not_elementary
  : expand two point ⊧ atomic_diagram one /\ ~ expand two point ⊧ elementary_diagram one.
Proof.
  split.
  - exact (isEmbedding_models_atomic_diagram one two point one_embeds_two).
  - intros MODEL. apply point_not_elementary. exact (elementary_diagram_isElementary one (expand two point) MODEL).
Qed.

Definition singleton_name : sentence (named_language one) :=
  @exist _ _ (singleton_frm (named_language one)) eq_refl.

Example singleton_in_diagram
  : proj1_sig singleton_name \in FolTheory.ofTheory (elementary_diagram one).
Proof.
  apply E.In_image with (x := singleton_name); [reflexivity | ]. exists (fun _ => tt).
  intros [] []. reflexivity.
Qed.

Example specialize_singleton (x : ivar) (y : ivar)
  : FolTheory.ofTheory (elementary_diagram one) ⊢ Eqn_frm (Var_trm x) (Var_trm y).
Proof.
  pose proof singleton_in_diagram as IN.
  change (All_frm 0 (All_frm 1 (Eqn_frm (Var_trm 0) (Var_trm 1))) \in FolTheory.ofTheory (elementary_diagram one)) in IN.
  iPoseBase IN as "all".
  iSpecializeRaw "all" with (@Var_trm (named_language one) x).
  rewrite subst_frm_unfold. cbn zeta.
  iSpecializeRaw "all" with (@Var_trm (named_language one) y).
  set (z := chi_frm (one_subst 0 (@Var_trm (named_language one) x)) (All_frm 1 (Eqn_frm (Var_trm 0) (Var_trm 1)))).
  assert (NE : x ≠ z).
  { pose proof (chi_frm_not_free (one_subst 0 (@Var_trm (named_language one) x)) (All_frm 1 (Eqn_frm (Var_trm 0) (Var_trm 1))) 0 eq_refl) as FREE.
    change (is_free_in_trm z (@Var_trm (named_language one) x) = false) in FREE.
    rewrite is_free_in_trm_unfold in FREE. now rewrite Nat.eqb_neq in FREE.
  }
  change (envs_entails (FolTheory.ofTheory (elementary_diagram one)) (Esnoc Enil "all" (subst_frm (one_subst z (Var_trm y)) (Eqn_frm (@Var_trm (named_language one) x) (Var_trm z)))) (Eqn_frm (Var_trm x) (Var_trm y))).
  rewrite subst_frm_unfold. cbn zeta. rewrite !subst_trm_unfold. unfold one_subst, cons_subst.
  destruct (B.decide (x = z)), (B.decide (z = z)); try contradiction.
  iExact "all".
Qed.

Definition binary_language : language :=
  {|
    function_symbols := Empty_set;
    constant_symbols := Empty_set;
    relation_symbols := unit;
    function_arity_table := @Empty_set_rect _;
    relation_arity_table := fun _ => 2;
    function_arity_gt_0 := @Empty_set_rect _;
    relation_arity_gt_0 := fun _ => Nat.lt_0_succ 1;
  |}.

Section REPEATED.

Context (M : StructureOf binary_language) (d : M.(domain_of_discourse)).

Definition twice : frm (named_language M) :=
  let phi := @Rel_frm (named_language M) tt (S_trms 1 (@Con_trm (named_language M) (inr d)) (S_trms 0 (Var_trm 0) O_trms)) in
  All_frm 0 (Imp_frm phi phi).

Example repeated_name
  : erase_names 0 twice = All_frm 0 (Imp_frm (@Rel_frm binary_language tt (S_trms 1 (Var_trm 1) (S_trms 0 (Var_trm 0) O_trms))) (@Rel_frm binary_language tt (S_trms 1 (Var_trm 3) (S_trms 0 (Var_trm 0) O_trms)))).
Proof.
  unfold twice. simpl. unfold named_language. rewrite accum_HCs_trms_S_trms, accum_HCs_trm_Con_trm, accum_HCs_trms_S_trms, accum_HCs_trm_Var_trm, accum_HCs_trms_O_trms. reflexivity.
Qed.

Example repeated_name_env (rho : ivar -> M.(domain_of_discourse))
  : name_env M id rho [d; d] 1 = d /\ name_env M id rho [d; d] 3 = d.
Proof.
  split; reflexivity.
Qed.

Example repeated_name_spec (rho : ivar -> M.(domain_of_discourse))
  : satisfies_frm M (name_env M id rho [d; d]) (erase_names 0 twice) <-> satisfies_frm (expand M id) rho twice.
Proof.
  apply erase_names_spec; [apply name_env_even | ].
  unfold twice. simpl. unfold named_language.
  rewrite !accum_HCs_trms_S_trms, !accum_HCs_trm_Con_trm, !accum_HCs_trm_Var_trm, !accum_HCs_trms_O_trms.
  apply name_env_odd.
Qed.

End REPEATED.

Section THEORY.

Context {L : language}.

Example elementary_mp (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)) (rho : ivar -> M.(domain_of_discourse)) (T : FolTheory.Theory L) (phi : frm L) (psi : frm L) (x : ivar) (t : trm L)
  (ELEMENTARY : isElementary M M' h)
  (MODEL : M ⊧ T)
  (ALL : satisfies_frm M rho (All_frm x (Imp_frm phi psi)))
  (SAT : satisfies_frm M rho (subst_frm (one_subst x t) phi))
  : satisfies_frm M' (fun y => h (rho y)) (subst_frm (one_subst x t) psi).
Proof.
  rewrite isElementary_models with (M' := M') (h := h) in MODEL by exact ELEMENTARY.
  unfold isElementary in ELEMENTARY. rewrite ELEMENTARY in ALL, SAT.
  iModel MODEL using ALL SAT as "rule hp".
  rewrite envs_entails_iff_imp. apply FolProofModeExamples.instance_mp.
Qed.

Example named_instance_mp (M : StructureOf L) (phi : frm (named_language M)) (psi : frm (named_language M)) (x : ivar) (t : trm (named_language M))
  : FolTheory.ofTheory (elementary_diagram M) ⊢ Imp_frm (All_frm x (Imp_frm phi psi)) (Imp_frm (subst_frm (one_subst x t) phi) (subst_frm (one_subst x t) psi)).
Proof.
  apply FolProofModeExamples.instance_mp.
Qed.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Example extensions_mp (xs : list ivar) (P : ensemble (scoped_frm L xs)) (phi : scoped_frm L xs) (psi : scoped_frm L xs)
  (STEP : FolStone.extensions P \subseteq FolStone.basic (sImp phi psi))
  (IN : FolStone.extensions P \subseteq FolStone.basic phi)
  : FolStone.extensions P \subseteq FolStone.basic psi.
Proof.
  rewrite FolStone.extensions_proves_iff in STEP, IN |- *.
  iApply STEP. iExact IN.
Qed.

Example upward_same_size (M : StructureOf L)
  (BOUND : Cardinality.ofType (frm L) =< size_of M)
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), isElementary M N h /\ size_of N == size_of M.
Proof.
  eapply upward_Löwenheim_Skolem_extension; [exact Axms | | exact BOUND | reflexivity].
  transitivity (Cardinality.ofType (frm L)); [apply FolCardinal.frm_nat_le | exact BOUND].
Qed.

Example upward_model_type (M : StructureOf L) (lambda : Cardinality.t)
  (INFINITE : Cardinality.ofType nat =< size_of M)
  (FRM_LE : Cardinality.ofType (frm L) =< lambda)
  (MODEL_LE : size_of M =< lambda)
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), size_of N == lambda /\ (forall xs, forall rho, forall phi : scoped_frm L xs, phi \in FolStone.model_type M rho <-> phi \in FolStone.model_type N (fun x => h (rho x))).
Proof.
  obtain (N & h & ELEMENTARY & SIZE) with INFINITE FRM_LE MODEL_LE by upward_Löwenheim_Skolem_extension.
  exists N, h. split; [exact SIZE | ]. intros xs rho phi. now apply isElementary_model_type.
Qed.

Example downward_model_type (M : StructureOf L) (kappa : Cardinality.t) (A : ensemble M.(domain_of_discourse)) (xs : list ivar) (rho : ivar -> M.(domain_of_discourse))
  (FRM_LE : Cardinality.ofType (frm L) =< kappa)
  (A_LE : Cardinality.ofType { d : M.(domain_of_discourse) | d \in A } =< kappa)
  (LE_M : kappa =< size_of M)
  (PARAMS : forall x, List.In x xs -> rho x \in A)
  : exists N : StructureOf L, exists h : N.(domain_of_discourse) -> M.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), size_of N == kappa /\ (forall x, List.In x xs -> h (eta x) = rho x) /\ (forall phi : scoped_frm L xs, phi \in FolStone.model_type N eta <-> phi \in FolStone.model_type M rho).
Proof.
  obtain (N & h & ELEMENTARY & IMAGE & SIZE) with FRM_LE A_LE LE_M by downward_Löwenheim_Skolem_exact.
  assert (IN : forall x, List.In x xs -> rho x \in E.image h E.full).
  { intros x MEM. now apply IMAGE, PARAMS. }
  obtain (eta & AGREES & EQUIV) with ELEMENTARY IN by isElementary_lift_type.
  exists N, h, eta. now splits.
Qed.

Example empty_hull
  : exists H : ensemble one.(domain_of_discourse), isSubuniverse one H /\ TarskiVaught_subset one H /\ tt \in H.
Proof.
  assert (BOUND : Cardinality.ofType { d : one.(domain_of_discourse) | d \in E.empty } =< Cardinality.ofType (frm pure_equality)).
  { apply Cardinal2.Cardinality_ofType_le_ofType with (f := fun _ => singleton_frm pure_equality). intros [d []]. }
  pose proof (downward_Löwenheim_Skolem_subset one _ (reflexivity _) E.empty BOUND) as (H & _ & SUB & TV & _).
  exists H. splits; [exact SUB | exact TV | ]. destruct SUB as [([] & IN) _ _]. exact IN.
Qed.

End THEORY.

End FolModelTheoryExamples.
