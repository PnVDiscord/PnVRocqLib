Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.LinearArithmetic.
Require Import PnV.Logic.IntegerFol.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoLinearArithmetic.
Require Import PnV.Godel.PeanoSchema.
Require Import PnV.System.FolProofMode.

Module FolLiaProofMode.

Import ListNotations.
Import FolProofMode.
Import FolHilbert.
Import IntegerFol.
Import ZSolver.
Import PeanoLinearArithmetic.
Import PASolver.

#[local] Infix "\subseteq" := E.isSubsetOf.

Section SELECTION.

Context {L : language}.

Fixpoint env_names (Delta : env L) : list string :=
  match Delta with
  | Enil => []
  | Esnoc Delta' h _ => h :: env_names Delta'
  end.

Definition requested (hs : list string) (h : string) : bool :=
  List.existsb (String.eqb h) hs.

Definition restrict (hs : list string) : env L -> env L :=
  fix go (Delta : env L) : env L :=
    match Delta with
    | Enil => Enil
    | Esnoc Delta' h phi => if requested hs h then Esnoc (go Delta') h phi else go Delta'
    end.

Lemma requested_spec (hs : list string) (h : string)
  : requested hs h = true <-> List.In h hs.
Proof.
  unfold requested. rewrite List.existsb_exists. split.
  - intros (h' & MEM & EQ). now rewrite String.eqb_eq in EQ; subst h'.
  - intros MEM. exists h. split; [exact MEM | apply String.eqb_refl].
Qed.

Lemma restrict_lookup (hs : list string) (Delta : env L) (h : string)
  : env_lookup h (restrict hs Delta) = if requested hs h then env_lookup h Delta else None.
Proof.
  induction Delta as [ | Delta IH h' phi]; simpl.
  - now destruct (requested hs h).
  - destruct (String.eqb h h') eqn: EQ.
    + rewrite String.eqb_eq in EQ. subst h'. destruct (requested hs h) eqn: REQ.
      * simpl. now rewrite String.eqb_refl.
      * exact IH.
    + destruct (requested hs h'); [ | exact IH]. simpl. now rewrite EQ.
Qed.

Lemma restrict_names (hs : list string) (Delta : env L)
  : env_names (restrict hs Delta) = List.filter (requested hs) (env_names Delta).
Proof.
  induction Delta as [ | Delta IH h phi]; [reflexivity | ].
  simpl. destruct (requested hs h); simpl; now rewrite IH.
Qed.

Lemma restrict_incl (hs : list string) (Delta : env L)
  : List.incl (env_formulae (restrict hs Delta)) (env_formulae Delta).
Proof.
  induction Delta as [ | Delta IH h phi]; [apply List.incl_refl | ].
  simpl. destruct (requested hs h).
  - apply List.incl_cons; [now left | ]. now apply List.incl_tl.
  - now apply List.incl_tl.
Qed.

Lemma valid_names_NoDup (hs : list string)
  (VALID : valid_names hs = true)
  : List.NoDup hs.
Proof.
  induction hs as [ | h hs IH]; [econs | ].
  simpl in VALID. rewrite !andb_true_iff, negb_true_iff in VALID. destruct VALID as ((_ & MISS) & VALID).
  econs; [ | now apply IH]. rewrite <- requested_spec. unfold requested. congruence.
Qed.

Context (supported : frm L -> bool).

Definition select (Delta : env L) (hs : list string) : option (env L) :=
  let ok := fun h => maybe false supported (env_lookup h Delta) in
  if (valid_names (env_names Delta) && valid_names hs && List.forallb ok hs)%bool then Some (restrict hs Delta) else None.

Lemma select_exact (Delta : env L) (hs : list string) (Delta' : env L)
  (SELECT : select Delta hs = Some Delta')
  : List.NoDup hs /\ List.NoDup (env_names Delta') /\ (forall h, List.In h (env_names Delta') <-> List.In h hs) /\ (forall h, List.In h hs -> exists phi, env_lookup h Delta = Some phi /\ env_lookup h Delta' = Some phi /\ supported phi = true).
Proof.
  unfold select in SELECT. destruct (_ && _)%bool eqn: OK; inv SELECT.
  rewrite !andb_true_iff, List.forallb_forall in OK. destruct OK as ((VALID & DISTINCT) & FOUND).
  assert (MEM : forall h, List.In h hs -> List.In h (env_names Delta)).
  { intros h IN. obtain CHECK with IN by FOUND.
    clear FOUND VALID. induction Delta as [ | Delta IH h' phi]; [discriminate | ].
    simpl in *. destruct (String.eqb h h') eqn: EQ; [left | right].
    - now rewrite String.eqb_eq in EQ.
    - now apply IH.
  }
  rewrite restrict_names. split; [now apply valid_names_NoDup | ]. split.
  - apply List.NoDup_filter. now apply valid_names_NoDup.
  - split.
    + intros h. rewrite List.filter_In, requested_spec. intuition.
    + intros h IN. obtain CHECK with IN by FOUND. rewrite restrict_lookup.
      rewrite <- requested_spec in IN. rewrite IN.
      destruct (env_lookup h Delta) as [phi | ]; [ | discriminate]. exists phi. now repeat split.
Qed.

Lemma select_subset (Gamma : ensemble (frm L)) (Delta : env L) (hs : list string) (Delta' : env L)
  (SELECT : select Delta hs = Some Delta')
  : env_ctx Gamma Delta' \subseteq env_ctx Gamma Delta.
Proof.
  unfold select in SELECT. destruct (_ && _)%bool; inv SELECT.
  intros phi IN. rewrite env_ctx_iff in IN |- *. destruct IN as [IN | IN]; [now left | ].
  right. now apply restrict_incl with (hs := hs).
Qed.

Theorem select_sound (Gamma : ensemble (frm L)) (Delta : env L) (hs : list string) (Delta' : env L) (phi : frm L)
  (SELECT : select Delta hs = Some Delta')
  (PROVE : envs_entails Gamma Delta' phi)
  : envs_entails Gamma Delta phi.
Proof.
  eapply envs_entails_mono; [ | exact PROVE].
  now apply select_subset with (hs := hs).
Qed.

End SELECTION.

Definition check_pa (Delta : env L_arith) (phi : frm L_arith) : LinearArithmetic.certificate -> bool :=
  check_pa_raw (env_imp Delta phi).

Theorem pa_rec_lia_sound (Delta : env L_arith) (phi : frm L_arith) (c : LinearArithmetic.certificate)
  (CHECK : check_pa Delta phi c = true)
  : envs_entails (FolTheory.ofTheory PA_rec) Delta phi.
Proof.
  rewrite envs_entails_iff_imp.
  now apply check_pa_proves with (c := c).
Qed.

Theorem pa_lia_sound (Delta : env L_arith) (phi : frm L_arith) (c : LinearArithmetic.certificate)
  (CHECK : check_pa Delta phi c = true)
  : envs_entails (FolTheory.ofTheory PA) Delta phi.
Proof.
  rewrite envs_entails_iff_imp, PA_iff, <- envs_entails_iff_imp.
  now apply pa_rec_lia_sound with (c := c).
Qed.

Corollary pa_lia_selected (Delta : env L_arith) (hs : list string) (Delta' : env L_arith) (phi : frm L_arith) (c : LinearArithmetic.certificate)
  (SELECT : select supported_pa Delta hs = Some Delta')
  (CHECK : check_pa Delta' phi c = true)
  : envs_entails (FolTheory.ofTheory PA) Delta phi.
Proof.
  eapply select_sound; [exact SELECT | now apply pa_lia_sound with (c := c)].
Qed.

Definition check_z (Delta : env L_Z) (phi : frm L_Z) : LinearArithmetic.certificate -> bool :=
  check_z_raw (env_imp Delta phi).

Theorem z_lia_sound (Delta : env L_Z) (phi : frm L_Z) (c : LinearArithmetic.certificate)
  (CHECK : check_z Delta phi c = true)
  : envs_entails (FolTheory.ofTheory T_Z) Delta phi.
Proof.
  rewrite envs_entails_iff_imp.
  now apply check_z_proves with (c := c).
Qed.

Corollary z_lia_selected (Delta : env L_Z) (hs : list string) (Delta' : env L_Z) (phi : frm L_Z) (c : LinearArithmetic.certificate)
  (SELECT : select supported_z Delta hs = Some Delta')
  (CHECK : check_z Delta' phi c = true)
  : envs_entails (FolTheory.ofTheory T_Z) Delta phi.
Proof.
  eapply select_sound; [exact SELECT | now apply z_lia_sound with (c := c)].
Qed.

(** Evaluate each finite formula separately. Unrelated open hypotheses can
    stay in the environment even when they have no computable coefficients. *)
Ltac _lia_report D hs :=
  lazymatch D with
  | Enil => idtac
  | Esnoc ?D' ?h ?phi =>
    let keep := eval vm_compute in (requested hs h) in
    lazymatch keep with
    | false => idtac "iLia: skipped unsupported or open hypothesis" h phi
    | true => idtac
    end;
    _lia_report D' hs
  end.

Ltac _lia_select test D names solver full :=
  let result := eval vm_compute in (select test D names) in
  lazymatch result with
  | Some ?Ds =>
    tryif fol_computable Ds then
      apply select_sound with (supported := test) (hs := names) (Delta' := Ds);
      [vm_compute; reflexivity | rewrite envs_entails_iff_imp; solver full]
    else fail "iLia: unresolved formula or coefficient" Ds
  | _ => fail "iLia: invalid, missing, duplicate or unsupported hypothesis" names
  end.

Ltac _lia_auto test D rest names solver full :=
  lazymatch rest with
  | Enil =>
    tryif _lia_select test D names solver full then idtac
    else (_lia_report D names; _lia_select test D names solver full)
  | Esnoc ?D' ?h ?phi =>
    tryif fol_computable phi then
      let ok := eval vm_compute in (test phi) in
      lazymatch ok with
      | true => _lia_auto test D D' (h :: names) solver full
      | _ => _lia_auto test D D' names solver full
      end
    else _lia_auto test D D' names solver full
  end.

Ltac _lia_dispatch test D request solver full :=
  lazymatch request with
  | None => _lia_auto test D D (@nil string) solver full
  | Some ?names => _lia_select test D names solver full
  end.

Ltac _ilia request full :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?phi =>
    tryif has_evar G then fail "iLia: unresolved base" else
    tryif unify G (FolTheory.ofTheory T_Z) then _lia_dispatch supported_z D request _z_run full else
    tryif unify G (FolTheory.ofTheory PA_rec) then _lia_dispatch supported_pa D request _pa_lia_run full else
    tryif unify G (FolTheory.ofTheory PA) then _lia_dispatch supported_pa D request _pa_lia_run full
    else fail "iLia: unsupported language or base"
  end.

Tactic Notation "iLia" := _ilia (@None (list string)) false.
Tactic Notation "iLia" "using" constr(s) :=
  let hs := pm_names s in _ilia (Some hs) false.
Tactic Notation "iLia" "only_goal" := _ilia (Some (@nil string)) false.
Tactic Notation "iLia" "complete" := _ilia (@None (list string)) true.
Tactic Notation "iLia" "complete" "using" constr(s) :=
  let hs := pm_names s in _ilia (Some hs) true.
Tactic Notation "iLia" "complete" "only_goal" := _ilia (Some (@nil string)) true.

End FolLiaProofMode.
