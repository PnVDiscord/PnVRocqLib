Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.System.FolFramework.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUInvariants.
Require Import PnV.System.HOPUSolver.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.Kleene.
Require Import PnV.Godel.Godel2.
Require Import PnV.Godel.PeanoDerivability.
Require Import PnV.Logic.LinearArithmetic.
Require Import PnV.Godel.PeanoLinearArithmetic.

Import ListNotations.
Import ChurchStyleStlc1.
Import FolNotations.
Import FolHilbert.
Import (notations) FolModel.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.
#[local] Opaque ChurchStyleStlc1.NbE.

#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.

#[local] Abbreviation L_H := (ExternalSyntax.fol_hoas (V := vocabulary_of L_arith)).
#[local] Abbreviation L_E := (HOPU.extended_language (L := L_H)).
#[local] Abbreviation trm_type := (FolViewer.trm_type (L := L_arith)).
#[local] Abbreviation frm_type := (FolViewer.frm_type (L := L_arith)).

(** * Peano arithmetic from contextual axiom schemata

    Parameters are deduplicated only in the formal metavariable context and its
    actual arguments. The theory retains the original list for universal closure.
    Induction images are open encoded formulae. [PA_iff] transfers the existing
    arithmetic proofs and proof checker from [PA_rec] to the generated theory.
*)

Definition ind_var (ws : list InternalSyntax.ivar) : InternalSyntax.ivar :=
  S (ThN.maxs ws).

Corollary ind_var_fresh (ws : list InternalSyntax.ivar)
  : ~ In (ind_var ws) ws.
Proof.
  intros IN. obtain LE with IN by in_maxs_ge. unfold ind_var in LE. lia.
Qed.

Lemma ind_context_nodup (ws : list InternalSyntax.ivar)
  : NoDup (map fst (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws]))).
Proof.
  unfold FolViewer.variable_context. rewrite map_map.
  apply NoDup_map_inj.
  - apply NoDup_app. splits.
    + apply SchemaTheory.parameter_vars_nodup.
    + repeat econs. tauto.
    + intros x IN IN'. simpl in IN'. destruct IN' as [EQ | IN']; [ | contradiction]. subst x.
      rewrite SchemaTheory.in_parameter_vars in IN. exact (ind_var_fresh ws IN).
  - intros x x' IN IN' EQ. now injection EQ.
Qed.

Definition ind_meta_in (ws : list InternalSyntax.ivar) : HOPU.meta (L := L_H) :=
  (0, (HOPU.meta_context_of_nodup (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (ind_context_nodup ws), frm_type)).

Definition quote_trm (t : InternalSyntax.trm L_arith) : trm L_E :=
  HOPU.embed (FolViewer.encode_trm t).

Definition quote_frm (p : InternalSyntax.frm L_arith) : trm L_E :=
  HOPU.embed (FolViewer.encode_frm p).

Definition ind_actuals (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith) : list (trm L_E) :=
  map (fun x : InternalSyntax.ivar => Var_trm (mk_name x)) (SchemaTheory.parameter_vars ws) ++ [quote_trm t].

Definition ind_hole (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith) : trm L_E :=
  HOPU.apps (@Con_trm L_E (HOPU.flexible (ind_meta_in ws))) (ind_actuals ws t).

Definition imp_body (M : trm L_E) : trm L_E -> trm L_E :=
  App_trm (App_trm (@Con_trm L_E (@HOPU.external L_H ExternalSyntax.Implication_symbol)) M).

Definition all_body (x : InternalSyntax.ivar) (M : trm L_E) : trm L_E :=
  App_trm (@Con_trm L_E (@HOPU.external L_H ExternalSyntax.UniversalQuantifier_symbol)) (Lam_trm (mk_name x) trm_type M).

Definition ind_body_in (ws : list InternalSyntax.ivar) : trm L_E :=
  imp_body (ind_hole ws Zero) (imp_body (all_body (ind_var ws) (imp_body (ind_hole ws (InternalSyntax.Var_trm (ind_var ws))) (ind_hole ws (Succ (InternalSyntax.Var_trm (ind_var ws)))))) (all_body (ind_var ws) (ind_hole ws (InternalSyntax.Var_trm (ind_var ws))))).

Corollary quote_trm_typing (Gamma : ctx L_E) (t : InternalSyntax.trm L_arith)
  (COVERS : FolViewer.covers (L := L_arith) Gamma (InternalSyntax.fvs_trm t))
  : @Typing L_E Gamma (quote_trm t) trm_type.
Proof.
  apply HOPU.embed_typing. now apply FolViewer.encode_trm_typing.
Qed.

Corollary quote_frm_typing (Gamma : ctx L_E) (p : InternalSyntax.frm L_arith)
  (COVERS : FolViewer.covers (L := L_arith) Gamma (InternalSyntax.fvs_frm p))
  : @Typing L_E Gamma (quote_frm p) frm_type.
Proof.
  apply HOPU.embed_typing. now apply FolViewer.encode_frm_typing.
Qed.

Lemma ind_arguments_typing (Gamma : ctx L_E) (xs : list InternalSyntax.ivar) (x : InternalSyntax.ivar) (t : InternalSyntax.trm L_arith)
  (COVERS : FolViewer.covers (L := L_arith) Gamma xs)
  (TYPING : @Typing L_E Gamma (quote_trm t) trm_type)
  : Forall2 (fun p : name * typ L_E => fun u : trm L_E => inhabited (@Typing L_E Gamma u (snd p))) (FolViewer.variable_context (L := L_arith) (xs ++ [x])) (map (fun z : InternalSyntax.ivar => Var_trm (mk_name z)) xs ++ [quote_trm t]).
Proof.
  induction xs as [ | x' xs IH]; simpl.
  - econs; [now econs | econs].
  - econs.
    + econs. econs. apply HOPU.embed_lookup. exact (COVERS x' (or_introl eq_refl)).
    + apply IH. intros z IN. apply COVERS. now right.
Qed.

Corollary parameter_covers (Gamma : ctx L_E) (ws : list InternalSyntax.ivar)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  : FolViewer.covers (L := L_arith) Gamma (SchemaTheory.parameter_vars ws).
Proof.
  intros x IN. apply COVERS. now rewrite <- SchemaTheory.in_parameter_vars.
Qed.

Lemma ind_hole_typing (Gamma : ctx L_E) (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  (TYPING : @Typing L_E Gamma (quote_trm t) trm_type)
  : @Typing L_E Gamma (ind_hole ws t) frm_type.
Proof.
  assert (COVERS' : FolViewer.covers (L := L_arith) Gamma (SchemaTheory.parameter_vars ws)).
  { now apply parameter_covers. }
  pose proof (ind_arguments_typing Gamma (SchemaTheory.parameter_vars ws) (ind_var ws) t COVERS' TYPING) as ARGUMENTS.
  apply Typing_retraction.
  pose proof (HOPU.context_arguments_spine Gamma (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (ind_actuals ws t) frm_type ARGUMENTS) as [SPINE].
  econs. eapply HOPU.spine_typing_apps; [exact SPINE | ]. econs.
Defined.

Lemma covers_cons (Gamma : ctx L_E) (ws : list InternalSyntax.ivar) (x : InternalSyntax.ivar)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  : FolViewer.covers (L := L_arith) ((mk_name x, trm_type) :: Gamma) ws.
Proof.
  intros x' IN. destruct (Nat.eq_dec x' x) as [EQ | NE].
  - subst x'. econs 1; reflexivity.
  - econs 2; [ | exact (COVERS x' IN)]. rewrite Name.ne_iff. congruence.
Defined.

Corollary quote_var_typing (Gamma : ctx L_E) (x : InternalSyntax.ivar)
  : @Typing L_E ((mk_name x, trm_type) :: Gamma) (quote_trm (InternalSyntax.Var_trm x)) trm_type.
Proof.
  apply quote_trm_typing. intros z IN. econs 1; [ | reflexivity]. f_equal. rewrite InternalSyntax.fv_is_free_in_trm, is_free_in_trm_Var, Nat.eqb_eq in IN. congruence.
Defined.

Corollary quote_succ_typing (Gamma : ctx L_E) (x : InternalSyntax.ivar)
  : @Typing L_E ((mk_name x, trm_type) :: Gamma) (quote_trm (Succ (InternalSyntax.Var_trm x))) trm_type.
Proof.
  apply quote_trm_typing. intros z IN. econs 1; [ | reflexivity]. f_equal. rewrite InternalSyntax.fv_is_free_in_trm, is_free_in_trm_Succ, is_free_in_trm_Var, Nat.eqb_eq in IN. congruence.
Defined.

Lemma imp_body_typing (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E)
  (TYPING : @Typing L_E Gamma M frm_type)
  (TYPING' : @Typing L_E Gamma M' frm_type)
  : @Typing L_E Gamma (imp_body M M') frm_type.
Proof.
  eapply @App_typ with (L := L_E) (ty1 := frm_type); [ | exact TYPING']. eapply @App_typ with (L := L_E) (ty1 := frm_type); [ | exact TYPING].
  exact (@Con_typ L_E Gamma (@HOPU.external L_H ExternalSyntax.Implication_symbol)).
Defined.

Lemma all_body_typing (Gamma : ctx L_E) (x : InternalSyntax.ivar) (M : trm L_E)
  (TYPING : @Typing L_E ((mk_name x, trm_type) :: Gamma) M frm_type)
  : @Typing L_E Gamma (all_body x M) frm_type.
Proof.
  eapply @App_typ with (L := L_E) (ty1 := (trm_type -> frm_type)%typ).
  - exact (@Con_typ L_E Gamma (@HOPU.external L_H ExternalSyntax.UniversalQuantifier_symbol)).
  - eapply @Lam_typ with (L := L_E). exact TYPING.
Defined.

Lemma ind_body_typing (ws : list InternalSyntax.ivar)
  : @Typing L_E (FolViewer.variable_context (L := L_arith) ws) (ind_body_in ws) frm_type.
Proof.
  unfold ind_body_in. apply imp_body_typing.
  - apply ind_hole_typing; [apply FolViewer.variable_context_covers | ].
    apply quote_trm_typing. intros x IN. rewrite InternalSyntax.fv_is_free_in_trm in IN. discriminate IN.
  - apply imp_body_typing.
    + apply all_body_typing. apply imp_body_typing.
      * apply ind_hole_typing; [ | apply quote_var_typing]. apply covers_cons. apply FolViewer.variable_context_covers.
      * apply ind_hole_typing; [ | apply quote_succ_typing]. apply covers_cons. apply FolViewer.variable_context_covers.
    + apply all_body_typing. apply ind_hole_typing; [ | apply quote_var_typing]. apply covers_cons. apply FolViewer.variable_context_covers.
Defined.

Definition ind_assignment (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith) : HOPU.assignment (L := L_H) :=
  HOPU.single_assignment (ind_meta_in ws) (quote_frm p).

Corollary ind_assignment_same (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  : ind_assignment ws p (ind_meta_in ws) = quote_frm p.
Proof.
  apply HOPU.assignment_update_same.
Qed.

Corollary ind_assignment_typed (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (COVERS : FolViewer.covers (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (InternalSyntax.fvs_frm p))
  : HOPU.assignment_typed (ind_assignment ws p).
Proof.
  apply HOPU.single_assignment_typed. now apply quote_frm_typing.
Defined.

Corollary ind_assignment_ground (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  : HOPU.metas (ind_assignment ws p (ind_meta_in ws)) = [].
Proof.
  rewrite ind_assignment_same. apply HOPU.embed_metas.
Qed.

Lemma context_subst_parameters (xs : list InternalSyntax.ivar) (x : InternalSyntax.ivar) (t : InternalSyntax.trm L_arith) (z : InternalSyntax.ivar)
  (FRESH : ~ In x xs)
  : @HOPU.context_subst L_E (FolViewer.variable_context (L := L_arith) (xs ++ [x])) (map (fun x' : InternalSyntax.ivar => @Var_trm L_E (mk_name x')) xs ++ [quote_trm t]) (mk_name z) = quote_trm (InternalSyntax.one_subst x t z).
Proof.
  induction xs as [ | x' xs IH]; cbn [app map FolViewer.variable_context].
  - rewrite @HOPU.context_subst_cons with (L := L_E).
    unfold cons_subst, InternalSyntax.one_subst, InternalSyntax.cons_subst.
    des_ifs; try congruence; reflexivity.
  - rewrite @HOPU.context_subst_cons with (L := L_E). unfold cons_subst.
    destruct (B.decide (mk_name z = mk_name x')) as [EQ | NE].
    + injection EQ as ->. unfold InternalSyntax.one_subst. rewrite cons_subst_other; [reflexivity | ].
      intros EQ. subst x'. apply FRESH. now left.
    + apply IH. intros IN. apply FRESH. now right.
Qed.

Lemma ind_context_subst (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith) (p : InternalSyntax.frm L_arith)
  : subst_trm (@HOPU.context_subst L_E (HOPU.meta_context (ind_meta_in ws)) (ind_actuals ws t)) (quote_frm p) = quote_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst (ind_var ws) t) p).
Proof.
  unfold quote_frm. rewrite FolViewer.encode_subst_frm, HOPU.embed_subst.
  apply equiv_subst_implies_subst_same. intros [z] FREE. unfold FolViewer.lift_subst. simpl un_name.
  apply context_subst_parameters. intros IN. rewrite SchemaTheory.in_parameter_vars in IN. exact (ind_var_fresh ws IN).
Qed.

Corollary instantiate_ind_actuals (sigma : HOPU.assignment (L := L_H)) (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith)
  : map (HOPU.instantiate sigma) (ind_actuals ws t) = ind_actuals ws t.
Proof.
  unfold ind_actuals, quote_trm. rewrite map_app, map_map. cbn [map]. rewrite HOPU.instantiate_embed. reflexivity.
Qed.

Lemma instantiate_ind_hole (sigma : HOPU.assignment (L := L_H)) (Gamma : ctx L_E) (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith) (t : InternalSyntax.trm L_arith)
  (TYPED : HOPU.assignment_typed sigma)
  (IMAGE : sigma (ind_meta_in ws) = quote_frm p)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  (TYPING : @Typing L_E Gamma (quote_trm t) trm_type)
  : Gamma ⊢ HOPU.instantiate sigma (ind_hole ws t) = quote_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst (ind_var ws) t) p) ⦂ frm_type.
Proof.
  pose proof (ind_hole_typing Gamma ws t COVERS TYPING) as HOLE.
  assert (LEN : length (HOPU.meta_context (ind_meta_in ws)) = length (ind_actuals ws t)).
  { unfold ind_actuals, ind_meta_in, HOPU.meta_context, HOPU.meta_context_of_nodup, FolViewer.variable_context. simpl proj1_sig.
    rewrite length_map, length_app, length_app, length_map. reflexivity.
  }
  pose proof (HOPU.instantiate_spine sigma Gamma (ind_meta_in ws) (ind_actuals ws t) TYPED HOLE LEN) as EQUAL.
  rewrite instantiate_ind_actuals, IMAGE, ind_context_subst in EQUAL. exact EQUAL.
Qed.

Lemma imp_body_cong (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (N : trm L_E) (N' : trm L_E)
  (EQUAL : Gamma ⊢ M = M' ⦂ frm_type)
  (EQUAL' : Gamma ⊢ N = N' ⦂ frm_type)
  : Gamma ⊢ imp_body M N = imp_body M' N' ⦂ frm_type.
Proof.
  unfold imp_body. eapply equality_App; [ | exact EQUAL'].
  eapply equality_App; [ | exact EQUAL]. apply equality_refl.
  exact (@Con_typ L_E Gamma (@HOPU.external L_H ExternalSyntax.Implication_symbol)).
Qed.

Lemma all_body_cong (Gamma : ctx L_E) (x : InternalSyntax.ivar) (M : trm L_E) (M' : trm L_E)
  (EQUAL : @equality L_E ((mk_name x, trm_type) :: Gamma) M M' frm_type)
  : Gamma ⊢ all_body x M = all_body x M' ⦂ frm_type.
Proof.
  unfold all_body. eapply equality_App.
  - apply equality_refl. exact (@Con_typ L_E Gamma (@HOPU.external L_H ExternalSyntax.UniversalQuantifier_symbol)).
  - eapply @equality_Lam_same with (L := L_E). exact EQUAL.
Qed.

Lemma instantiate_ind_var (sigma : HOPU.assignment (L := L_H)) (Gamma : ctx L_E) (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (TYPED : HOPU.assignment_typed sigma)
  (IMAGE : sigma (ind_meta_in ws) = quote_frm p)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  : @equality L_E ((mk_name (ind_var ws), trm_type) :: Gamma) (HOPU.instantiate sigma (ind_hole ws (InternalSyntax.Var_trm (ind_var ws)))) (quote_frm p) frm_type.
Proof.
  eapply HOPU.equality_alpha_endpoints.
  - eapply instantiate_ind_hole; [exact TYPED | exact IMAGE | | apply quote_var_typing]. now apply covers_cons.
  - reflexivity.
  - setoid_rewrite HOPU.embed_alpha_iff. rewrite FolViewer.encode_frm_alpha_iff.
    rewrite InternalSyntax.trivial_subst. apply InternalSyntax.subst_nil_frm. intros x FREE. reflexivity.
Qed.

Corollary quote_frm_Ind (x : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  : quote_frm (Ind_frm x p) = imp_body (quote_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst x Zero) p)) (imp_body (all_body x (imp_body (quote_frm p) (quote_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst x (Succ (InternalSyntax.Var_trm x))) p)))) (all_body x (quote_frm p))).
Proof.
  reflexivity.
Qed.

Corollary instantiate_ind_body (sigma : HOPU.assignment (L := L_H)) (ws : list InternalSyntax.ivar)
  : HOPU.instantiate sigma (ind_body_in ws) = imp_body (HOPU.instantiate sigma (ind_hole ws Zero)) (imp_body (all_body (ind_var ws) (imp_body (HOPU.instantiate sigma (ind_hole ws (InternalSyntax.Var_trm (ind_var ws)))) (HOPU.instantiate sigma (ind_hole ws (Succ (InternalSyntax.Var_trm (ind_var ws))))))) (all_body (ind_var ws) (HOPU.instantiate sigma (ind_hole ws (InternalSyntax.Var_trm (ind_var ws)))))).
Proof.
  reflexivity.
Qed.

Lemma instantiate_ind_quote (sigma : HOPU.assignment (L := L_H)) (Gamma : ctx L_E) (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (TYPED : HOPU.assignment_typed sigma)
  (IMAGE : sigma (ind_meta_in ws) = quote_frm p)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  : Gamma ⊢ HOPU.instantiate sigma (ind_body_in ws) = quote_frm (Ind_frm (ind_var ws) p) ⦂ frm_type.
Proof.
  rewrite instantiate_ind_body, quote_frm_Ind. apply imp_body_cong.
  - eapply instantiate_ind_hole; [exact TYPED | exact IMAGE | exact COVERS | ].
    apply quote_trm_typing. intros x IN. rewrite InternalSyntax.fv_is_free_in_trm in IN. discriminate IN.
  - apply imp_body_cong.
    + apply all_body_cong. apply imp_body_cong.
      * eapply instantiate_ind_var; assumption.
      * eapply instantiate_ind_hole; [exact TYPED | exact IMAGE | | apply quote_succ_typing]. now apply covers_cons.
    + apply all_body_cong. eapply instantiate_ind_var; assumption.
Qed.

Corollary ind_instance_betaeta (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (COVERS : FolViewer.covers (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (InternalSyntax.fvs_frm p))
  : @equality L_E (FolViewer.variable_context (L := L_arith) ws) (HOPU.instantiate (ind_assignment ws p) (ind_body_in ws)) (quote_frm (Ind_frm (ind_var ws) p)) frm_type.
Proof.
  apply instantiate_ind_quote; [now apply ind_assignment_typed | apply ind_assignment_same | apply FolViewer.variable_context_covers].
Qed.

Lemma subst_after_rename (x : InternalSyntax.ivar) (x' : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith) (t : InternalSyntax.trm L_arith)
  (FRESH : InternalSyntax.is_free_in_frm x' p = true -> x' = x)
  : InternalSyntax.subst_frm (InternalSyntax.one_subst x' t) (InternalSyntax.subst_frm (InternalSyntax.one_subst x (InternalSyntax.Var_trm x')) p) = InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p.
Proof.
  rewrite <- InternalSyntax.subst_compose_frm_spec. apply InternalSyntax.equiv_subst_in_frm_implies_subst_frm_same.
  intros z FREE. unfold InternalSyntax.subst_compose. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. rewrite one_subst_same, subst_trm_Var, one_subst_same, one_subst_same. reflexivity.
  - unfold InternalSyntax.one_subst. rewrite cons_subst_other with (t := InternalSyntax.Var_trm x') by exact NE. rewrite subst_trm_Var.
    rewrite cons_subst_other with (y := x) by exact NE. rewrite cons_subst_other; [reflexivity | ].
    intros EQ. subst z. obtain EQ' with FREE by FRESH. contradiction (NE EQ').
Qed.

Lemma rename_after_succ (x : InternalSyntax.ivar) (x' : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  : InternalSyntax.subst_frm (InternalSyntax.one_subst x (InternalSyntax.Var_trm x')) (InternalSyntax.subst_frm (InternalSyntax.one_subst x (Succ (InternalSyntax.Var_trm x))) p) = InternalSyntax.subst_frm (InternalSyntax.one_subst x (Succ (InternalSyntax.Var_trm x'))) p.
Proof.
  rewrite <- InternalSyntax.subst_compose_frm_spec. apply InternalSyntax.equiv_subst_in_frm_implies_subst_frm_same.
  intros z FREE. unfold InternalSyntax.subst_compose. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. rewrite one_subst_same, one_subst_same, subst_trm_Succ, subst_trm_Var, one_subst_same. reflexivity.
  - unfold InternalSyntax.one_subst. rewrite cons_subst_other with (t := Succ (InternalSyntax.Var_trm x)) by exact NE. rewrite subst_trm_Var.
    rewrite cons_subst_other with (t := InternalSyntax.Var_trm x') by exact NE.
    rewrite cons_subst_other with (t := Succ (InternalSyntax.Var_trm x')) by exact NE. reflexivity.
Qed.

Lemma alpha_rename_all (x : InternalSyntax.ivar) (x' : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (FRESH : InternalSyntax.is_free_in_frm x' p = true -> x' = x)
  : InternalSyntax.alpha_equiv (InternalSyntax.All_frm x' (InternalSyntax.subst_frm (InternalSyntax.one_subst x (InternalSyntax.Var_trm x')) p)) (InternalSyntax.All_frm x p).
Proof.
  eapply InternalSyntax.alpha_All_frm with (z := x').
  - rewrite InternalSyntax.trivial_subst. apply InternalSyntax.subst_nil_frm. intros z FREE. reflexivity.
  - simpl. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
  - simpl. destruct (InternalSyntax.is_free_in_frm x' p) eqn: FREE; [ | reflexivity].
    assert (EQ : x' = x) by now apply FRESH. subst x'. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma rename_induction_alpha (x : InternalSyntax.ivar) (x' : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (FRESH : InternalSyntax.is_free_in_frm x' p = true -> x' = x)
  : InternalSyntax.alpha_equiv (Ind_frm x' (InternalSyntax.subst_frm (InternalSyntax.one_subst x (InternalSyntax.Var_trm x')) p)) (Ind_frm x p).
Proof.
  assert (STEP_FRESH : InternalSyntax.is_free_in_frm x' (InternalSyntax.Imp_frm p (InternalSyntax.subst_frm (InternalSyntax.one_subst x (Succ (InternalSyntax.Var_trm x))) p)) = true -> x' = x).
  { intros FREE. simpl in FREE. rewrite orb_true_iff in FREE. destruct FREE as [FREE | FREE]; [now apply FRESH | ].
    rewrite <- InternalSyntax.free_in_frm_wrt_iff in FREE. destruct FREE as (z & FREE & FREE').
    destruct (Nat.eq_dec z x) as [EQ | NE].
    - subst z. rewrite one_subst_same, is_free_in_trm_Succ, is_free_in_trm_Var, Nat.eqb_eq in FREE'. congruence.
    - unfold InternalSyntax.one_subst in FREE'. rewrite cons_subst_other in FREE' by exact NE.
      rewrite is_free_in_trm_Var, Nat.eqb_eq in FREE'. subst z. now apply FRESH.
  }
  unfold Ind_frm. rewrite subst_after_rename by exact FRESH.
  apply InternalSyntax.alpha_Imp_frm; [reflexivity | ]. apply InternalSyntax.alpha_Imp_frm.
  - rewrite subst_after_rename by exact FRESH. rewrite <- rename_after_succ.
    rewrite <- subst_frm_Imp. apply alpha_rename_all. exact STEP_FRESH.
  - now apply alpha_rename_all.
Qed.

Definition ind_params (x : ivar) (p : frm L_arith) : list ivar :=
  filter (fun z : ivar => negb (Nat.eqb z x)) (fvs_frm p).

Corollary in_ind_params (x : ivar) (p : frm L_arith) (z : ivar)
  : In z (ind_params x p) <-> (z <> x /\ is_free_in_frm z p = true).
Proof.
  unfold ind_params. rewrite filter_In. rewrite negb_true_iff. rewrite Nat.eqb_neq. rewrite fv_is_free_in_frm. tauto.
Qed.

Definition renamed_ind_formula (x : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith) : InternalSyntax.frm L_arith :=
  InternalSyntax.subst_frm (InternalSyntax.one_subst x (InternalSyntax.Var_trm (ind_var (ind_params x p)))) p.

Lemma ind_var_param_fresh (x : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (FREE : InternalSyntax.is_free_in_frm (ind_var (ind_params x p)) p = true)
  : ind_var (ind_params x p) = x.
Proof.
  destruct (Nat.eq_dec (ind_var (ind_params x p)) x) as [EQ | NE]; [exact EQ | ].
  exfalso. apply ind_var_fresh with (ws := ind_params x p). rewrite in_ind_params. split; assumption.
Qed.

Lemma renamed_ind_formula_covers (x : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  : FolViewer.covers (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars (ind_params x p) ++ [ind_var (ind_params x p)])) (InternalSyntax.fvs_frm (renamed_ind_formula x p)).
Proof.
  intros z IN. apply FolViewer.variable_context_covers. rewrite in_app_iff. unfold renamed_ind_formula in IN.
  rewrite InternalSyntax.fv_is_free_in_frm in IN. rewrite <- InternalSyntax.free_in_frm_wrt_iff in IN.
  destruct IN as (z' & FREE & FREE'). destruct (Nat.eq_dec z' x) as [EQ | NE].
  - subst z'. rewrite one_subst_same, is_free_in_trm_Var, Nat.eqb_eq in FREE'. right. simpl. tauto.
  - unfold InternalSyntax.one_subst in FREE'. rewrite cons_subst_other in FREE' by exact NE.
    rewrite is_free_in_trm_Var, Nat.eqb_eq in FREE'. subst z'. left. rewrite SchemaTheory.in_parameter_vars, in_ind_params. split; assumption.
Defined.

Lemma renamed_ind_formula_roundtrip (x : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  : InternalSyntax.alpha_equiv (InternalSyntax.subst_frm (InternalSyntax.one_subst (ind_var (ind_params x p)) (InternalSyntax.Var_trm x)) (renamed_ind_formula x p)) p.
Proof.
  unfold renamed_ind_formula. rewrite subst_after_rename by now apply ind_var_param_fresh.
  rewrite InternalSyntax.trivial_subst. apply InternalSyntax.subst_nil_frm. intros z FREE. reflexivity.
Qed.

Lemma arbitrary_ind_instance_betaeta (x : InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  : @equality L_E (FolViewer.variable_context (L := L_arith) (ind_params x p)) (HOPU.instantiate (ind_assignment (ind_params x p) (renamed_ind_formula x p)) (ind_body_in (ind_params x p))) (quote_frm (Ind_frm x p)) frm_type.
Proof.
  eapply HOPU.equality_alpha_endpoints.
  - apply ind_instance_betaeta. apply renamed_ind_formula_covers.
  - reflexivity.
  - setoid_rewrite HOPU.embed_alpha_iff. rewrite FolViewer.encode_frm_alpha_iff.
    unfold renamed_ind_formula. apply rename_induction_alpha. apply ind_var_param_fresh.
Qed.

Lemma ind_formula_covers (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (SCOPE : forall z : InternalSyntax.ivar, InternalSyntax.is_free_in_frm z p = true -> In z ws \/ z = ind_var ws)
  : FolViewer.covers (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (InternalSyntax.fvs_frm p).
Proof.
  intros z IN. apply FolViewer.variable_context_covers. rewrite in_app_iff.
  rewrite InternalSyntax.fv_is_free_in_frm in IN. obtain [PARAM | BOUND] with IN by SCOPE.
  - left. now rewrite SchemaTheory.in_parameter_vars.
  - right. simpl. now left.
Defined.

Corollary ind_instance_scope_betaeta (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (SCOPE : forall z : InternalSyntax.ivar, InternalSyntax.is_free_in_frm z p = true -> In z ws \/ z = ind_var ws)
  : @equality L_E (FolViewer.variable_context (L := L_arith) ws) (HOPU.instantiate (ind_assignment ws p) (ind_body_in ws)) (quote_frm (Ind_frm (ind_var ws) p)) frm_type.
Proof.
  apply ind_instance_betaeta. now apply ind_formula_covers.
Qed.

Definition ind_condition (ws : list InternalSyntax.ivar) (sigma : HOPU.assignment (L := L_H)) : Prop :=
  HOPU.metas (sigma (ind_meta_in ws)) = [].

Definition ind_schema_in (ws : list InternalSyntax.ivar) : AxiomSchema.schema (L := L_arith) ws :=
  {| AxiomSchema.schema_body := ind_body_in ws; AxiomSchema.schema_typing := ind_body_typing ws; AxiomSchema.schema_condition := ind_condition ws |}.

Lemma ind_result_covers (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (COVERS : FolViewer.covers (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (InternalSyntax.fvs_frm p))
  : FolViewer.covers (FolViewer.variable_context (L := L_arith) ws) (InternalSyntax.fvs_frm (Ind_frm (ind_var ws) p)).
Proof.
  apply AxiomSchema.encoded_formula_covers. apply Typing_retraction.
  obtain EQUAL with COVERS by ind_instance_betaeta.
  obtain (_ & [TYPING]) with EQUAL by equality_typing. now econs.
Defined.

Lemma ind_instance_in_intro (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L_arith)
  (COVERS : FolViewer.covers (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (InternalSyntax.fvs_frm p))
  : AxiomSchema.instance_of ws (ind_schema_in ws) (Ind_frm (ind_var ws) p).
Proof.
  pose proof (ind_assignment_typed ws p COVERS) as TYPED.
  pose proof (ind_result_covers ws p COVERS) as RESULT_COVERS.
  eapply AxiomSchema.matching_instance with (sigma := ind_assignment ws p) (COVERS := RESULT_COVERS) (TYPED := TYPED).
  - apply ind_assignment_ground.
  - rewrite AxiomSchema.schema_equation_solves by exact TYPED.
    change (@equality L_E (FolViewer.variable_context (L := L_arith) ws) (HOPU.instantiate (ind_assignment ws p) (ind_body_in ws)) (HOPU.instantiate (ind_assignment ws p) (HOPU.embed (FolViewer.encode_frm (Ind_frm (ind_var ws) p)))) frm_type).
    rewrite HOPU.instantiate_embed. apply ind_instance_betaeta. exact COVERS.
Qed.

Lemma expand_ind_hole (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith)
  : FolCanonical.expand (ind_hole ws t) = ind_hole ws t.
Proof.
  unfold ind_hole. rewrite FolCanonical.expand_apps. simpl FolCanonical.expand.
  f_equal. unfold ind_actuals, quote_trm. rewrite map_app, map_map. cbn [map].
  rewrite FolViewer.expand_embed_encode_trm. reflexivity.
Qed.

Corollary expand_ind_body (ws : list InternalSyntax.ivar)
  : FolCanonical.expand (ind_body_in ws) = ind_body_in ws.
Proof.
  unfold ind_body_in, imp_body, all_body. cbn [FolCanonical.expand FolCanonical.symbol_expansion].
  repeat rewrite expand_ind_hole. reflexivity.
Qed.

Lemma ind_hole_metas (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith)
  : HOPU.metas (ind_hole ws t) = [ind_meta_in ws].
Proof.
  unfold ind_hole, ind_actuals.
  assert (PARAMS : map (fun x : InternalSyntax.ivar => @Var_trm L_E (mk_name x)) (SchemaTheory.parameter_vars ws) = map Var_trm (map mk_name (SchemaTheory.parameter_vars ws))) by now rewrite map_map.
  rewrite PARAMS, HOPU.apps_app. simpl HOPU.apps. simpl HOPU.metas.
  rewrite HOPU.metas_apps_variables. unfold quote_trm. rewrite HOPU.embed_metas. reflexivity.
Qed.

Corollary ind_body_metas (ws : list InternalSyntax.ivar)
  : HOPU.metas (ind_body_in ws) = [ind_meta_in ws; ind_meta_in ws; ind_meta_in ws; ind_meta_in ws].
Proof.
  unfold ind_body_in, imp_body, all_body. cbn [HOPU.metas]. repeat rewrite ind_hole_metas. reflexivity.
Qed.

Lemma ind_arguments_normal (Gamma : ctx L_E) (xs : list InternalSyntax.ivar) (x : InternalSyntax.ivar) (t : InternalSyntax.trm L_arith)
  (COVERS : FolViewer.covers (L := L_arith) Gamma xs)
  (NORMAL : @typNf L_E Gamma (quote_trm t) trm_type)
  : HOPU.spine_normal Gamma (arrows (map snd (FolViewer.variable_context (L := L_arith) (xs ++ [x]))) frm_type) (map (fun z : InternalSyntax.ivar => Var_trm (mk_name z)) xs ++ [quote_trm t]) frm_type.
Proof.
  induction xs as [ | x' xs IH]; simpl.
  - econs; [exact NORMAL | econs].
  - econs.
    + econs 1; [ | reflexivity]. econs 1. apply HOPU.embed_lookup. exact (COVERS x' (or_introl eq_refl)).
    + apply IH. intros z IN. apply COVERS. now right.
Defined.

Lemma ind_hole_normal (Gamma : ctx L_E) (ws : list InternalSyntax.ivar) (t : InternalSyntax.trm L_arith)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  (NORMAL : @typNf L_E Gamma (quote_trm t) trm_type)
  : @typNf L_E Gamma (ind_hole ws t) frm_type.
Proof.
  econs 1; [ | reflexivity]. unfold ind_hole.
  eapply HOPU.spine_normal_neutral.
  - apply ind_arguments_normal; [now apply parameter_covers | exact NORMAL].
  - econs 3. reflexivity.
Qed.

Corollary imp_body_normal (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E)
  (NORMAL : @typNf L_E Gamma M frm_type)
  (NORMAL' : @typNf L_E Gamma M' frm_type)
  : @typNf L_E Gamma (imp_body M M') frm_type.
Proof.
  econs 1; [ | reflexivity]. econs 2; [ | exact NORMAL']. econs 2; [ | exact NORMAL]. econs 3. reflexivity.
Qed.

Lemma all_body_normal (Gamma : ctx L_E) (x : InternalSyntax.ivar) (M : trm L_E)
  (NORMAL : @typNf L_E ((mk_name x, trm_type) :: Gamma) M frm_type)
  : @typNf L_E Gamma (all_body x M) frm_type.
Proof.
  econs 1; [ | reflexivity]. econs 2.
  - econs 3. reflexivity.
  - now econs 2.
Qed.

Lemma ind_body_normal (ws : list InternalSyntax.ivar)
  : @typNf L_E (FolViewer.variable_context (L := L_arith) ws) (ind_body_in ws) frm_type.
Proof.
  unfold ind_body_in. apply imp_body_normal.
  - apply ind_hole_normal; [apply FolViewer.variable_context_covers | ].
    apply HOPU.embed_typNf. apply FolViewer.encode_trm_normal. intros x IN.
    rewrite InternalSyntax.fv_is_free_in_trm in IN. discriminate IN.
  - apply imp_body_normal.
    + apply all_body_normal. apply imp_body_normal; apply ind_hole_normal.
      * apply covers_cons. apply FolViewer.variable_context_covers.
      * apply HOPU.embed_typNf. apply FolViewer.encode_trm_normal. intros x IN.
        rewrite InternalSyntax.fv_is_free_in_trm, is_free_in_trm_Var, Nat.eqb_eq in IN. subst x. econs 1; reflexivity.
      * apply covers_cons. apply FolViewer.variable_context_covers.
      * apply HOPU.embed_typNf. apply FolViewer.encode_trm_normal. intros x IN.
        rewrite InternalSyntax.fv_is_free_in_trm, is_free_in_trm_Succ, is_free_in_trm_Var, Nat.eqb_eq in IN. subst x. econs 1; reflexivity.
    + apply all_body_normal. apply ind_hole_normal.
      * apply covers_cons. apply FolViewer.variable_context_covers.
      * apply HOPU.embed_typNf. apply FolViewer.encode_trm_normal. intros x IN.
        rewrite InternalSyntax.fv_is_free_in_trm, is_free_in_trm_Var, Nat.eqb_eq in IN. subst x. econs 1; reflexivity.
Qed.

Lemma ind_matching_normal_alpha (ws : list InternalSyntax.ivar)
  : ChurchStyleStlc.alpha_equiv (AxiomSchema.normal_schema_body ws (AxiomSchema.expanded_schema ws (ind_schema_in ws))) (ind_body_in ws).
Proof.
  unfold AxiomSchema.normal_schema_body, ExternalSchema.normal_schema_body.
  rewrite <- typNf_equality_iff_alpha with (Gamma := AxiomSchema.schema_context ws) (A := frm_type).
  - eapply equality_transitive.
    + apply equality_symmetric. apply semantic_normalise_sound.
    + change (@equality L_E (FolViewer.variable_context (L := L_arith) ws) (FolCanonical.expand (ind_body_in ws)) (ind_body_in ws) frm_type).
      rewrite expand_ind_body. apply equality_refl. apply ind_body_typing.
  - apply semantic_normalise_normal.
  - apply ind_body_normal.
Qed.

Lemma ind_hole_anchor (Gamma : ctx L_E) (ws : list InternalSyntax.ivar)
  (COVERS : FolViewer.covers (L := L_arith) Gamma ws)
  (TYPING : @Typing L_E Gamma (quote_trm (InternalSyntax.Var_trm (ind_var ws))) trm_type)
  : HOPUSolver.accessible_anchor Gamma (ind_meta_in ws) (ind_hole ws (InternalSyntax.Var_trm (ind_var ws))).
Proof.
  set (xs := map mk_name (SchemaTheory.parameter_vars ws ++ [ind_var ws])).
  assert (ARGS : ind_actuals ws (InternalSyntax.Var_trm (ind_var ws)) = map (@Var_trm L_E) xs).
  { unfold ind_actuals, xs. rewrite map_map, map_app. reflexivity. }
  assert (DISTINCT : NoDup xs).
  { pose proof (ind_context_nodup ws) as DISTINCT. unfold FolViewer.variable_context in DISTINCT. now rewrite map_map in DISTINCT. }
  pose proof (ind_hole_typing Gamma ws (InternalSyntax.Var_trm (ind_var ws)) COVERS TYPING) as TYPING'.
  unfold ind_hole in TYPING' |- *. rewrite ARGS in TYPING' |- *.
  obtain [A HEAD ARGUMENTS] with TYPING' by HOPU.typing_apps.
  eapply HOPUSolver.pattern_shape_accessible_anchor with (xs := xs).
  - change (HOPU.pattern_shape (L := L_E) HOPU.is_flexible_symbol Gamma (HOPU.context_names Gamma) (HOPU.apps (@Con_trm L_E (HOPU.flexible (ind_meta_in ws))) (map Var_trm xs)) (HOPU.flexible_pattern_view ([] ++ xs))).
    eapply HOPUInvariants.pattern_shape_apps_variables; [now econs 3 | exact ARGUMENTS | exact DISTINCT].
  - rewrite HOPU.spine_apps. reflexivity.
  - rewrite HOPU.meta_signature_arity.
    change (length xs = length (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) + 0).
    unfold xs, FolViewer.variable_context. rewrite !length_map. lia.
Qed.

Lemma ind_body_anchor (ws : list InternalSyntax.ivar)
  : HOPUSolver.accessible_anchor (L := L_H) (FolViewer.variable_context (L := L_arith) ws) (ind_meta_in ws) (ind_body_in ws).
Proof.
  unfold ind_body_in, imp_body, all_body.
  eapply HOPUSolver.accessible_anchor_app_right; [reflexivity | ].
  eapply HOPUSolver.accessible_anchor_app_right; [reflexivity | ].
  eapply HOPUSolver.accessible_anchor_app_right; [reflexivity | ].
  apply HOPUSolver.accessible_anchor_lam. apply ind_hole_anchor.
  - apply covers_cons. apply FolViewer.variable_context_covers.
  - apply quote_var_typing.
Qed.

Corollary ind_matching_anchor (ws : list InternalSyntax.ivar)
  : HOPUSolver.accessible_anchor (L := L_H) (FolViewer.variable_context (L := L_arith) ws) (ind_meta_in ws) (AxiomSchema.normal_schema_body ws (AxiomSchema.expanded_schema ws (ind_schema_in ws))).
Proof.
  eapply HOPUSolver.accessible_anchor_alpha; [apply ind_body_anchor | ]. symmetry. apply ind_matching_normal_alpha.
Qed.

Lemma ind_matching_anchoredb (ws : list InternalSyntax.ivar)
  : AxiomSchema.matching_anchoredb ws (ind_schema_in ws) = true.
Proof.
  rewrite AxiomSchema.matching_anchoredb_spec. intros X IN.
  change (In X (HOPU.metas (AxiomSchema.normal_schema_body ws (AxiomSchema.expanded_schema ws (ind_schema_in ws))))) in IN.
  rewrite HOPU.metas_alpha with (M' := ind_body_in ws) in IN by apply ind_matching_normal_alpha.
  rewrite ind_body_metas in IN. simpl in IN.
  assert (EQ : X = ind_meta_in ws) by intuition congruence. subst X. apply ind_matching_anchor.
Qed.

Lemma ind_meta_matching_support (ws : list InternalSyntax.ivar)
  : In (ind_meta_in ws) (AxiomSchema.matching_support ws (ind_schema_in ws)).
Proof.
  rewrite AxiomSchema.in_matching_support.
  rewrite HOPU.metas_alpha with (M' := ind_body_in ws) by apply ind_matching_normal_alpha.
  rewrite ind_body_metas. simpl. now left.
Qed.

#[global]
Instance ind_condition_checker (ws : list InternalSyntax.ivar) : AxiomSchema.condition_checker ws (ind_schema_in ws).
Proof.
  refine {| AxiomSchema.conditionb := fun theta : HOPU.finite_assignment (L := L_H) => L.null (HOPU.metas (HOPU.assignment_of_list theta (ind_meta_in ws))) |}.
  intros theta TYPED. apply L.null_spec.
Defined.

#[global]
Instance ind_automatic_condition (ws : list InternalSyntax.ivar) : AxiomSchema.automatic_condition ws (ind_schema_in ws).
Proof.
  refine {| AxiomSchema.automatic_checker := ind_condition_checker ws |}.
  - intros sigma TYPED CONDITION.
    change (HOPU.metas (sigma (ind_meta_in ws)) = []) in CONDITION.
    change (HOPU.metas (HOPU.assignment_of_list (AxiomSchema.canonical_assignment ws (ind_schema_in ws) sigma TYPED) (ind_meta_in ws)) = []).
    rewrite AxiomSchema.canonical_assignment_lookup by apply ind_meta_matching_support.
    unfold AxiomSchema.canonical_image, ExternalSchema.normal_assignment.
    apply HOPUInvariants.semantic_normalise_ground. change (HOPU.metas (FolCanonical.expand (sigma (ind_meta_in ws))) = []).
    rewrite FolCanonical.expand_metas. exact CONDITION.
  - intros sigma sigma' TYPED TYPED' ALPHA CONDITION.
    change (HOPU.metas (sigma (ind_meta_in ws)) = []) in CONDITION.
    change (HOPU.metas (sigma' (ind_meta_in ws)) = []).
    rewrite <- HOPU.metas_alpha with (M := sigma (ind_meta_in ws)); [exact CONDITION | ].
    apply ALPHA. apply ind_meta_matching_support.
Defined.

Lemma ind_instance_in_elim_covers (ws : list InternalSyntax.ivar) (q : InternalSyntax.frm L_arith)
  (INSTANCE : AxiomSchema.instance_of ws (ind_schema_in ws) q)
  : exists p : InternalSyntax.frm L_arith, inhabited (FolViewer.covers (FolViewer.variable_context (L := L_arith) (SchemaTheory.parameter_vars ws ++ [ind_var ws])) (InternalSyntax.fvs_frm p)) /\ InternalSyntax.alpha_equiv q (Ind_frm (ind_var ws) p).
Proof.
  destruct INSTANCE as [sigma TYPED q' CONDITION RESULT ALPHA].
  change (HOPU.metas (sigma (ind_meta_in ws)) = []) in CONDITION.
  pose proof (TYPED (ind_meta_in ws)) as TYPING.
  pose proof (NbE_typNf _ _ _ TYPING) as NORMAL.
  pose proof (HOPUInvariants.NbE_ground _ _ _ TYPING CONDITION) as GROUND.
  pose proof (NbE_sound _ _ _ TYPING) as SOUND.
  obtain (p & READBACK) with NORMAL GROUND by AxiomSchema.ground_normal_materialise.
  obtain [NORMAL_TYPED] with NORMAL by typNf_Typing.
  obtain DECODE with NORMAL_TYPED READBACK by AxiomSchema.materialise_expand.
  obtain (_ & [QUOTE_TYPED]) with DECODE by equality_typing.
  pose proof (AxiomSchema.encoded_formula_covers (SchemaTheory.parameter_vars ws ++ [ind_var ws]) p QUOTE_TYPED) as COVERS.
  assert (IMAGE_EQUAL : @equality L_E (HOPU.meta_context (ind_meta_in ws)) (FolCanonical.expand (sigma (ind_meta_in ws))) (quote_frm p) frm_type).
  { eapply equality_transitive; [ | exact DECODE]. apply FolCanonical.expand_equality. exact SOUND. }
  set (sigma' := HOPU.assignment_update (ind_meta_in ws) (quote_frm p) (FolCanonical.expand_assignment sigma)).
  assert (TYPED' : HOPU.assignment_typed sigma').
  { apply HOPU.assignment_update_typed; [exact QUOTE_TYPED | ]. now apply FolCanonical.expand_assignment_typed. }
  assert (IMAGE' : sigma' (ind_meta_in ws) = quote_frm p) by apply HOPU.assignment_update_same.
  assert (AGREE : HOPU.assignment_equiv_on (HOPU.metas (ind_body_in ws)) (FolCanonical.expand_assignment sigma) sigma').
  { intros X IN. rewrite ind_body_metas in IN. simpl in IN. destruct IN as [EQ | [EQ | [EQ | [EQ | IN]]]]; try contradiction; subst X; rewrite IMAGE'; exact IMAGE_EQUAL. }
  assert (CORE : @equality L_E (FolViewer.variable_context (L := L_arith) ws) (FolCanonical.expand (HOPU.instantiate sigma (ind_body_in ws))) (quote_frm (Ind_frm (ind_var ws) p)) frm_type).
  { eapply equality_transitive.
    - apply FolCanonical.expand_instantiate; [exact TYPED | apply ind_body_typing].
    - rewrite expand_ind_body. eapply equality_transitive.
      + apply HOPU.instantiate_equiv_on; [now apply FolCanonical.expand_assignment_typed | exact TYPED' | apply ind_body_typing | exact AGREE].
      + apply instantiate_ind_quote; [exact TYPED' | exact IMAGE' | apply FolViewer.variable_context_covers].
  }
  pose proof (AxiomSchema.normal_instance_normal ws (ind_schema_in ws) sigma TYPED) as RESULT_NORMAL.
  assert (EQUAL : @equality L_E (AxiomSchema.schema_context (L := L_arith) ws) (FolCanonical.expand (AxiomSchema.normal_instance ws (ind_schema_in ws) sigma TYPED)) (quote_frm (Ind_frm (ind_var ws) p)) frm_type).
  { eapply equality_transitive; [ | exact CORE]. apply FolCanonical.expand_equality. apply equality_symmetric. exact (AxiomSchema.normal_instance_sound ws (ind_schema_in ws) sigma TYPED). }
  pose proof (ind_result_covers ws p COVERS) as RESULT_COVERS.
  obtain (q'' & RESULT' & ALPHA') with RESULT_COVERS RESULT_NORMAL EQUAL by AxiomSchema.materialise_expanded_normal.
  change (AxiomSchema.materialise (AxiomSchema.normal_instance ws (ind_schema_in ws) sigma TYPED) = Some q') in RESULT.
  rewrite RESULT' in RESULT. injection RESULT as EQ. subst q''.
  exists p. split; [now econs | ]. etransitivity; [ | exact ALPHA']. now symmetry.
Qed.
Import InternalSyntax.

Lemma ind_instance_in_elim (ws : list ivar) (q : frm L_arith)
  (INSTANCE : AxiomSchema.instance_of ws (ind_schema_in ws) q)
  : exists p : frm L_arith, (forall z : ivar, is_free_in_frm z p = true -> In z ws \/ z = ind_var ws) /\ q ≡ Ind_frm (ind_var ws) p.
Proof.
  obtain (p & [COVERS] & ALPHA) with INSTANCE by ind_instance_in_elim_covers.
  exists p. split; [ | exact ALPHA]. intros z FREE. rewrite <- fv_is_free_in_frm in FREE.
  obtain LOOKUP with FREE by COVERS. obtain IN with LOOKUP by HOPU.lookup_name_in.
  unfold FolViewer.variable_context in IN. rewrite map_map, in_map_iff in IN.
  destruct IN as (z' & EQ & IN). simpl in EQ. injection EQ as ->.
  rewrite in_app_iff in IN. destruct IN as [IN | IN].
  - left. now rewrite <- SchemaTheory.in_parameter_vars.
  - right. simpl in IN. intuition congruence.
Qed.

Lemma ind_instance_in_iff (ws : list ivar) (q : frm L_arith)
  : AxiomSchema.instance_of ws (ind_schema_in ws) q <-> (exists p : frm L_arith, (forall z : ivar, is_free_in_frm z p = true -> In z ws \/ z = ind_var ws) /\ q ≡ Ind_frm (ind_var ws) p).
Proof.
  split; [apply ind_instance_in_elim | ]. intros (p & SCOPE & ALPHA).
  eapply AxiomSchema.instance_of_alpha with (p' := Ind_frm (ind_var ws) p).
  - apply ind_instance_in_intro. now apply ind_formula_covers.
  - now symmetry.
Qed.

Lemma Q_covers (q : frm L_arith)
  (IN : In q Q_frms)
  : FolViewer.covers (FolViewer.variable_context (L := L_arith) []) (fvs_frm q).
Proof.
  intros x IN'. pose proof (Q_frms_closed q IN) as CLOSED.
  destruct (fvs_frm q) as [ | z zs]; [contradiction IN' | discriminate CLOSED].
Defined.

Variant PA_schemata : forall ws : list (ivar' L_arith), ensemble (AxiomSchema.schema ws) :=
  | PA_schemata_Q (q : frm L_arith)
    (IN : In q Q_frms)
    : AxiomSchema.of_formula_in [] q (Q_covers q IN) \in PA_schemata []
  | PA_schemata_ind (ws : list (ivar' L_arith))
    : ind_schema_in ws \in PA_schemata ws.

Definition PA : FolTheory.Theory L_arith :=
  SchemaTheory.theory PA_schemata.

Corollary close_ivars_closure (p : frm L_arith) (zs : list ivar)
  : close_ivars p zs = closure zs p.
Proof.
  reflexivity.
Qed.

Lemma Q_instance (q : frm L_arith)
  (IN : In q Q_frms)
  : AxiomSchema.instance_of [] (AxiomSchema.of_formula_in [] q (Q_covers q IN)) q.
Proof.
  eapply AxiomSchema.instance_of_intro with (sigma := HOPU.identity_assignment) (TYPED := HOPU.identity_assignment_typed).
  - exact I.
  - apply AxiomSchema.instantiate_of_formula_in.
  - apply subst_nil_frm. intros z FREE. reflexivity.
Qed.

Lemma Q_instance_elim (q : frm L_arith) (p : frm L_arith)
  (IN : In q Q_frms)
  (INSTANCE : AxiomSchema.instance_of [] (AxiomSchema.of_formula_in [] q (Q_covers q IN)) p)
  : p ≡ q.
Proof.
  destruct INSTANCE as [sigma TYPED p' CONDITION RESULT ALPHA].
  rewrite AxiomSchema.instantiate_of_formula_in in RESULT. injection RESULT as EQ. subst p'.
  etransitivity.
  - symmetry. exact ALPHA.
  - apply subst_nil_frm. intros z FREE. reflexivity.
Qed.

Lemma Q_subseteq_PA
  : Q \subseteq PA.
Proof.
  intros [q CLOSED] IN. unfold PA. simpl in IN.
  eapply SchemaTheory.theory_intro with (ws := []) (S := AxiomSchema.of_formula_in [] q (Q_covers q IN)) (q := q).
  - econs.
  - apply Q_instance.
  - reflexivity.
Qed.

Lemma PA_proves_Ind (x : ivar) (p : frm L_arith)
  : FolTheory.ofTheory PA ⊢ Ind_frm x p.
Proof.
  eapply proves_alpha_proves with (p := Ind_frm (ind_var (ind_params x p)) (renamed_ind_formula x p)).
  - unfold PA. eapply SchemaTheory.proves_instance with (ws := ind_params x p) (S := ind_schema_in (ind_params x p)).
    + econs.
    + apply ind_instance_in_intro. apply renamed_ind_formula_covers.
  - unfold renamed_ind_formula. apply rename_induction_alpha. apply ind_var_param_fresh.
Qed.

Theorem N_models_PA
  : N_model ⊧ PA.
Proof.
  apply SchemaTheory.models_intro. intros ws S MEMBER phi INSTANCE env.
  destruct MEMBER as [psi IN | ws].
  - obtain ALPHA with IN INSTANCE by Q_instance_elim.
    unfold satisfies_frm. rewrite alpha_equiv_compat_interpret_frm with (psi := psi) by exact ALPHA.
    apply N_models_Q. now rewrite in_ofTheory_Q_iff.
  - obtain (psi & SCOPE & ALPHA) with INSTANCE by ind_instance_in_elim.
    unfold satisfies_frm. rewrite alpha_equiv_compat_interpret_frm with (psi := Ind_frm (ind_var ws) psi) by exact ALPHA. apply interpret_Ind.
Qed.

Lemma PA_rec_proves_PA_axiom (p : frm L_arith)
  (IN : p \in FolTheory.ofTheory PA)
  : FolTheory.ofTheory PA_rec ⊢ p.
Proof.
  unfold FolTheory.ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as (s & EQ & MEMBER). subst p.
  destruct MEMBER as [ws S q MEMBER INSTANCE ALPHA].
  eapply proves_alpha_proves with (p := close_ivars q ws); [ | exact ALPHA].
  apply SchemaTheory.close_ivars_intro_theory. destruct MEMBER as [q' IN | ws].
  - obtain ALPHA' with IN INSTANCE by Q_instance_elim.
    eapply alpha_hyp with (p := q').
    + rewrite in_ofTheory_PA_rec_iff. split; [now apply PA_rec_axiom_Q | now apply Q_frms_closed].
    + now symmetry.
  - obtain (theta & SCOPE & ALPHA') with INSTANCE by ind_instance_in_elim.
    eapply proves_alpha_proves with (p := Ind_frm (ind_var ws) theta); [apply PA_rec_proves_Ind | now symmetry].
Qed.

Lemma PA_proves_PA_rec_axiom (p : frm L_arith)
  (IN : p \in FolTheory.ofTheory PA_rec)
  : FolTheory.ofTheory PA ⊢ p.
Proof.
  rewrite in_ofTheory_PA_rec_iff in IN. destruct IN as [AXIOM CLOSED]. destruct AXIOM as [IN | zs x phi EQ].
  - unfold PA. eapply SchemaTheory.proves_instance with (ws := []) (S := AxiomSchema.of_formula_in [] p (Q_covers p IN)).
    + econs.
    + apply Q_instance.
  - subst p. rewrite <- close_ivars_closure. apply SchemaTheory.close_ivars_intro_theory. apply PA_proves_Ind.
Qed.

Theorem PA_iff (p : frm L_arith)
  : FolTheory.ofTheory PA ⊢ p <-> FolTheory.ofTheory PA_rec ⊢ p.
Proof.
  split; intros PROVE.
  - eapply proves_cut_all; [ | exact PROVE]. intros q IN. now apply PA_rec_proves_PA_axiom.
  - eapply proves_cut_all; [ | exact PROVE]. intros q IN. now apply PA_proves_PA_rec_axiom.
Qed.

Corollary PA_consistent_iff
  : FolTheory.consistent PA <-> FolTheory.consistent PA_rec.
Proof.
  unfold FolTheory.consistent. now rewrite PA_iff.
Qed.
Corollary Godel1_PA
  (CONSISTENT : FolTheory.consistent PA)
  : FolTheory.ofTheory PA ⊬ Godel_frm PA_axiomatization.
Proof.
  rewrite PA_iff. apply Godel1_PA_rec. now rewrite <- PA_consistent_iff.
Qed.

Corollary GodelRosser_PA
  (CONSISTENT : FolTheory.consistent PA)
  : FolTheory.ofTheory PA ⊬ Rosser_frm PA_axiomatization /\ FolTheory.ofTheory PA ⊬ Neg_frm (Rosser_frm PA_axiomatization).
Proof.
  do 2 rewrite PA_iff. apply GodelRosser_PA_rec. now rewrite <- PA_consistent_iff.
Qed.

Corollary Kleene_PA
  (CONSISTENT : FolTheory.consistent PA)
  : FolTheory.ofTheory PA ⊬ Kleene_frm PA_axiomatization /\ FolTheory.ofTheory PA ⊬ Neg_frm (Kleene_frm PA_axiomatization).
Proof.
  do 2 rewrite PA_iff. apply Kleene_PA_rec. now rewrite <- PA_consistent_iff.
Qed.

Lemma Church_PA (dec : MuRec 1)
  (CONSISTENT : FolTheory.consistent PA)
  (TOTAL : forall c : nat, exists y : nat, MuRecSpec 1 dec (VCons 0 c VNil) y)
  (DECIDES : forall p : frm L_arith, forall y : nat, MuRecSpec 1 dec (VCons 0 (code_frm p) VNil) y -> (y = 0 <-> FolTheory.ofTheory PA ⊢ p))
  : False.
Proof.
  eapply Church_PA_rec with (dec := dec).
  - now rewrite <- PA_consistent_iff.
  - exact TOTAL.
  - intros p y RUN. rewrite <- PA_iff. exact (DECIDES p y RUN).
Qed.

Corollary PA_Sigma1_complete (p : frm L_arith)
  (SIGMA1 : Sigma1 p)
  (CLOSED : forall x : ivar, is_free_in_frm x p = false)
  : FolTheory.ofTheory PA ⊢ Imp_frm p (Prov_at (Prov_frm PA_axiomatization) p).
Proof.
  rewrite PA_iff. now apply PA_rec_Sigma1_complete.
Qed.

Corollary PA_Prov_frm_D2 (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith) (p' : frm L_arith)
  : FolTheory.ofTheory PA ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')).
Proof.
  rewrite PA_iff. apply PA_rec_Prov_frm_D2.
Qed.

Corollary PA_Prov_frm_D3 (p : frm L_arith)
  : FolTheory.ofTheory PA ⊢ Imp_frm (Prov_at (Prov_frm PA_axiomatization) p) (Prov_at (Prov_frm PA_axiomatization) (Prov_at (Prov_frm PA_axiomatization) p)).
Proof.
  rewrite PA_iff. apply PA_rec_Prov_frm_D3.
Qed.

Corollary PA_Prov_frm_HBL
  : derivability_conditions PA (Prov_frm PA_axiomatization).
Proof.
  rewrite derivability_conditions_proves_iff with (T' := PA_rec) by exact PA_iff. apply PA_rec_Prov_frm_HBL.
Qed.

Corollary Godel2_PA
  (CONSISTENT : FolTheory.consistent PA)
  : FolTheory.ofTheory PA ⊬ Consis_frm (Prov_frm PA_axiomatization).
Proof.
  rewrite PA_iff. apply Godel2_PA_rec. now rewrite <- PA_consistent_iff.
Qed.

(** PA automation uses the common HOPU matcher and CopySolver substitution
    runner. Induction predicates and parameters are inferred from the goal. *)
Module PASolver.

Lemma ordinary_axiom (p : frm L_arith)
  (IN : In p Q_frms)
  : FolTheory.ofTheory PA ⊢ p.
Proof.
  eapply extend_proves.
  - apply ofTheory_mono. exact Q_subseteq_PA.
  - now apply Q_axiom.
Qed.

Lemma induction_rule (Gamma : ensemble (frm L_arith)) (x : ivar) (p : frm L_arith) (p' : frm L_arith) (p'' : frm L_arith)
  (FRESH : is_not_free_in_frms x Gamma)
  (AXIOM : Gamma ⊢ Imp_frm p' (Imp_frm (All_frm x (Imp_frm p p'')) (All_frm x p)))
  (BASE : Gamma ⊢ p')
  (STEP : E.insert p Gamma ⊢ p'')
  : Gamma ⊢ All_frm x p.
Proof.
  eapply ImplicationE with (A := All_frm x (Imp_frm p p'')).
  - eapply ImplicationE; [exact AXIOM | exact BASE].
  - eapply for_All_I; [exact FRESH | ]. apply ImplicationI. exact STEP.
Qed.

Ltac _pa_inclusion :=
  lazymatch goal with
  | |- E.isSubsetOf ?CTX ?CTX =>
    let q := fresh "q" in let IN := fresh "IN" in intros q IN; exact IN
  | |- E.isSubsetOf ?CTX (E.insert ?p ?CTX') =>
    let q := fresh "q" in
    let IN := fresh "IN" in
    let SUBSET := fresh "SUBSET" in
    assert (SUBSET : E.isSubsetOf CTX CTX') by _pa_inclusion;
    intros q IN; apply E.in_insert_iff; right; exact (SUBSET q IN)
  end.

Ltac _pa_closed_formula p :=
  subst p; AxiomSchema._schema_compute.

Ltac _pa_closed :=
  let p := fresh "p" in
  let IN := fresh "IN" in
  intros p IN;
  repeat match type of IN with
  | E.In _ (E.insert _ _) =>
    rewrite E.in_insert_iff in IN;
    destruct IN as [IN | IN];
    [_pa_closed_formula p | ]
  end;
  eapply ofTheory_closed; exact IN.

Ltac _pa_member_here :=
  left; reflexivity.

Ltac _pa_member :=
  apply E.in_insert_iff; first [_pa_member_here | _pa_member_there]
with _pa_member_there :=
  right; _pa_member.

Ltac _pa_hyp :=
  apply for_ByHyp; _pa_member.

Ltac _pa_induction_axiom :=
  lazymatch goal with
  | |- ?CTX ⊢ ?p =>
    let ws := eval vm_compute in (nodup ivar_hasEqDec (fvs_frm p)) in
    eapply extend_proves with (Gamma := FolTheory.ofTheory PA);
    [_pa_inclusion | SchemaTheory.schema_proves_with_parameters (ind_schema_in ws) ws]
  end.

Ltac _pa_ordinary_axiom :=
  apply ordinary_axiom; simpl; tauto.

Ltac _pa_ordinary :=
  eapply extend_proves with (Gamma := FolTheory.ofTheory PA);
  [_pa_inclusion | _pa_ordinary_axiom].

Ltac _pa_apply_clear H :=
  FolSolver.fol_apply H; clear H.

Ltac _pa_Q q :=
  lazymatch goal with
  | |- ?CTX ⊢ _ =>
    let AX := fresh "AX" in
    assert (AX : CTX ⊢ q) by _pa_ordinary;
    _pa_apply_clear AX
  end.

Ltac _pa_try_axioms qs :=
  lazymatch qs with
  | ?q :: ?qs' => first [solve [_pa_Q q] | _pa_try_axioms qs']
  end.

Ltac pa_axiom :=
  let qs := eval cbv [Q_frms] in Q_frms in
  first [_pa_hyp | _pa_try_axioms qs | _pa_induction_axiom].

Ltac _pa_unseen t ts :=
  lazymatch ts with
  | [] => idtac
  | ?t' :: ?ts' => tryif constr_eq t t' then fail 0 else _pa_unseen t ts'
  end.

Ltac _pa_view_term t :=
  let t' := eval hnf in t in
  lazymatch t' with
  | @InternalSyntax.Fun_trm _ Succ_sym (S_trms _ ?u O_trms) =>
    let u' := _pa_view_term u in constr:(Succ u')
  | @InternalSyntax.Fun_trm _ Plus_sym (S_trms _ ?u (S_trms _ ?u' O_trms)) =>
    let v := _pa_view_term u in let v' := _pa_view_term u' in constr:(Plus v v')
  | @InternalSyntax.Fun_trm _ Mult_sym (S_trms _ ?u (S_trms _ ?u' O_trms)) =>
    let v := _pa_view_term u in let v' := _pa_view_term u' in constr:(Mult v v')
  | @InternalSyntax.Con_trm _ Zero_sym => constr:(Zero)
  | _ => constr:(t')
  end.

Ltac _pa_hyp_rhs CTX t :=
  lazymatch CTX with
  | E.insert (Eqn_frm ?u ?u') ?CTX' =>
    let v := _pa_view_term u in
    lazymatch v with
    | t => constr:(u')
    | _ => _pa_hyp_rhs CTX' t
    end
  | E.insert _ ?CTX' => _pa_hyp_rhs CTX' t
  end.

Ltac _pa_unused_hint H used :=
  lazymatch used with
  | tt => idtac
  | (?H', ?used') => tryif constr_eq H H' then fail 0 else _pa_unused_hint H used'
  end.

Ltac _pa_hint_member H hints :=
  lazymatch hints with
  | tt => constr:(false)
  | (?H', ?hints') =>
    lazymatch H with
    | H' => constr:(true)
    | _ => _pa_hint_member H hints'
    end
  end.

Ltac _pa_collect_hints hints :=
  match goal with
  | H : _ ⊢ _ |- _ =>
    let member := _pa_hint_member H hints in
    lazymatch member with
    | false => _pa_collect_hints constr:((H, hints))
    | true => fail 0
    end
  | _ => hints
  end.

Ltac _pa_reverse_hints hints acc :=
  lazymatch hints with
  | tt => acc
  | (?H, ?hints') => _pa_reverse_hints hints' constr:((H, acc))
  end.

Ltac _pa_weaken H :=
  let P := type of H in
  lazymatch P with
  | ?CTX ⊢ _ =>
    eapply extend_proves with (Gamma := CTX); [_pa_inclusion | exact H]
  end.

(** Arbitrary equations are applied during the initial traversal only. After
    congruence rebuilds a term, arithmetic cleanup cannot re-enter those
    equations in children whose rewrite histories are no longer available. *)
Ltac _pa_rewrites_enabled allow_rewrites :=
  lazymatch allow_rewrites with
  | true => idtac
  | false => fail 0
  end.

Ltac _pa_normalise allow_rewrites seen used hints :=
  lazymatch goal with
  | |- ?CTX ⊢ Eqn_frm ?M _ =>
    let M' := _pa_view_term M in
    first
    [ _pa_rewrites_enabled allow_rewrites;
      _pa_unseen M' seen;
      let M'' := _pa_hyp_rhs CTX M' in
      eapply proves_transitivity with (t2 := M'');
      [_pa_hyp | _pa_normalise allow_rewrites constr:(M' :: seen) used hints]
    | _pa_rewrites_enabled allow_rewrites;
      _pa_try_hints hints M' seen used hints
    | lazymatch M' with
      | Plus ?t Zero =>
        eapply proves_transitivity with (t2 := t); [_pa_Q Q3_frm | _pa_normalise allow_rewrites seen used hints]
      | Plus ?t (Succ ?t') =>
        eapply proves_transitivity with (t2 := Succ (Plus t t')); [_pa_Q Q4_frm | _pa_normalise allow_rewrites seen used hints]
      | Mult ?t Zero =>
        eapply proves_transitivity with (t2 := Zero); [_pa_Q Q5_frm | _pa_normalise allow_rewrites seen used hints]
      | Mult ?t (Succ ?t') =>
        eapply proves_transitivity with (t2 := Plus (Mult t t') t); [_pa_Q Q6_frm | _pa_normalise allow_rewrites seen used hints]
      | Succ ?t => eapply Succ_cong; _pa_normalise allow_rewrites seen used hints
      | Plus ?t ?t' =>
        eapply proves_transitivity;
        [_pa_congruence Plus_cong allow_rewrites seen used hints | _pa_resume M' seen used hints]
      | Mult ?t ?t' =>
        eapply proves_transitivity;
        [_pa_congruence Mult_cong allow_rewrites seen used hints | _pa_resume M' seen used hints]
      | _ => apply EquationI
      end
    ]
  end
with _pa_congruence congruence_rule allow_rewrites seen used hints :=
  eapply congruence_rule; _pa_normalise allow_rewrites seen used hints
with _pa_resume M seen used hints :=
  lazymatch goal with
  | |- _ ⊢ Eqn_frm ?M' _ =>
    let M'' := _pa_view_term M' in
    tryif constr_eq M M'' then apply EquationI else _pa_normalise constr:(false) seen used hints
  end
with _pa_use_hint H M seen used hints :=
  _pa_unused_hint H used;
  _pa_unseen M seen;
  let ts := FolSolver.fol_match_equation H M in
  FolSolver.fol_specialize_list H ts ltac:(fun H' =>
    let P := type of H' in
    lazymatch P with
    | ?CTX ⊢ Eqn_frm _ ?M' =>
      eapply proves_transitivity with (t2 := M');
      [_pa_weaken H' | _pa_normalise constr:(true) constr:(M :: seen) constr:((H, used)) hints]
    end)
with _pa_try_hints candidates M seen used hints :=
  lazymatch candidates with
  | (?H, ?candidates') => first [_pa_use_hint H M seen used hints | _pa_try_hints candidates' M seen used hints]
  end.

Ltac _pa_normalise_reverse hints :=
  apply proves_symmetry; _pa_normalise constr:(true) constr:(@nil (InternalSyntax.trm L_arith)) constr:(tt) hints.

Ltac pa_simpl :=
  let collected := _pa_collect_hints constr:(tt) in
  let hints := _pa_reverse_hints collected constr:(tt) in
  eapply proves_transitivity;
  [_pa_normalise constr:(true) constr:(@nil (InternalSyntax.trm L_arith)) constr:(tt) hints | _pa_normalise_reverse hints].

Ltac _pa_induction_all :=
  lazymatch goal with
  | |- ?CTX ⊢ All_frm ?v ?body =>
    let BASE := eval vm_compute in (FolCopy.substitute v Zero body) in
    let STEP := eval vm_compute in (FolCopy.substitute v (Succ (InternalSyntax.Var_trm v)) body) in
    lazymatch BASE with
    | Some ?body' =>
      lazymatch STEP with
      | Some ?body'' =>
        eapply induction_rule with (p' := body') (p'' := body'');
        [_pa_closed | _pa_induction_axiom | | ]
      | None => fail "pa_induction: CopySolver could not compute the successor instance"
      end
    | None => fail "pa_induction: CopySolver could not compute the zero instance"
    end
  end.

Ltac _pa_induction_at v :=
  lazymatch goal with
  | |- ?CTX ⊢ ?body =>
    let ALL := fresh "INDUCTION" in
    assert (ALL : CTX ⊢ All_frm v body);
    [_pa_induction_all | _pa_apply_clear ALL]
  end.

Tactic Notation "pa_induction" :=
  _pa_induction_all.

Tactic Notation "pa_induction" constr(v) :=
  _pa_induction_at v.

Ltac _pa_try_induction vs :=
  lazymatch vs with
  | ?v :: ?vs' => first [solve [_pa_induction_at v; pa_simpl] | _pa_try_induction vs']
  end.

Ltac pa_solve :=
  first
  [ solve [pa_simpl]
  | solve [pa_axiom]
  | lazymatch goal with
    | |- _ ⊢ All_frm _ _ => eapply for_All_I; [_pa_closed | pa_solve]
    | |- _ ⊢ Imp_frm _ _ => apply ImplicationI; pa_solve
    | |- FolTheory.ofTheory PA ⊢ ?body =>
      let vs := eval vm_compute in (nodup ivar_hasEqDec (fvs_frm body)) in
      _pa_try_induction vs
    end
  ].

Import PeanoLinearArithmetic.

Corollary search_pa_refutes_PA (phi : frm L_arith) (vs : list BinNums.Z)
  (FOUND : search_pa_full phi = Some (inl vs))
  : ~ FolTheory.ofTheory PA ⊢ phi.
Proof.
  rewrite PA_iff. now apply search_pa_refutes with (vs := vs).
Qed.

Corollary search_pa_columns_refutes_PA (phi : frm L_arith) (vs : list BinNums.Z)
  (FOUND : search_pa_full_columns phi = Some (inl vs))
  : ~ FolTheory.ofTheory PA ⊢ phi.
Proof.
  rewrite PA_iff. now apply search_pa_columns_refutes with (vs := vs).
Qed.

Ltac _pa_lia_run full :=
  lazymatch goal with
  | |- proves (E.insert _ _) _ => rewrite <- Deduction_theorem; _pa_lia_run full
  | |- proves ?G ?phi =>
    tryif has_evar G then fail "pa_lia: unresolved base" else
    (tryif unify G (FolTheory.ofTheory PA_rec) then idtac else
     tryif unify G (FolTheory.ofTheory PA) then rewrite PA_iff else
     fail "pa_lia: expected PA or PA_rec");
    LinearArithmetic.solve_linear_using full true read_pa LinearArithmetic.Residue.search_full_columns check_pa_proves check_pa_full_columns_proves phi
  end.

Tactic Notation "pa_lia" := _pa_lia_run false.
Tactic Notation "pa_lia" "complete" := _pa_lia_run true.

End PASolver.

Module Examples.

Import AxiomSchema.
Import SchemaTheory.

Definition addition_zero_formula : frm L_arith :=
  Eqn_frm (Plus (InternalSyntax.Var_trm 0) Zero) (InternalSyntax.Var_trm 0).

Example induction_addition_zero_instance
  : AxiomSchema.instance_of [] (ind_schema_in []) (Ind_frm 0 addition_zero_formula).
Proof.
  schema_instance (ind_schema_in []).
Qed.

Example induction_addition_zero_axiom
  : Ind_frm 0 addition_zero_formula \in FolTheory.ofTheory PA.
Proof.
  schema_axiom (ind_schema_in []) (ws := []).
Qed.

Definition parameter_addition_formula : frm L_arith :=
  Eqn_frm (Plus (InternalSyntax.Var_trm 7) (InternalSyntax.Var_trm 0)) (InternalSyntax.Var_trm 0).

(** Duplicate parameters remain in the closure; the induction variable is
    chosen independently of both the parameters and the generated binder. *)
Example induction_duplicate_parameters
  : close_ivars (Ind_frm 7 parameter_addition_formula) [0; 0] \in FolTheory.ofTheory PA.
Proof.
  schema_axiom (ind_schema_in [0; 0]) (ws := [0; 0]).
Qed.

Example induction_open_parameters
  : FolTheory.ofTheory PA ⊢ Ind_frm 7 parameter_addition_formula.
Proof.
  schema_proves (ind_schema_in [0; 0]) (ws := [0; 0]).
Qed.

Example induction_parameter_alpha
  : All_frm 5 (Ind_frm 7 (Eqn_frm (Plus (InternalSyntax.Var_trm 7) (InternalSyntax.Var_trm 5)) (InternalSyntax.Var_trm 5))) \in FolTheory.ofTheory PA.
Proof.
  schema_axiom (ind_schema_in [0]) (ws := [0]).
Qed.

End Examples.
