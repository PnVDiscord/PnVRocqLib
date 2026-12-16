Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ClassicalFacts.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.ClassicalFol.
Require Import PnV.System.FolProofMode.

Module ClassicalFolProofMode.

Import FolModel.
Import FolProofMode.
Import ListNotations.

Section SATISFACTION.

Context {L : language}.

Theorem envs_entails_sound_at (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (Gamma : ensemble (frm L)) (Delta : env L) (phi : frm L)
  (BASE : satisfies_frms S rho Gamma)
  (LOCAL : List.Forall (satisfies_frm S rho) (env_formulae Delta))
  (PROVE : envs_entails Gamma Delta phi)
  : satisfies_frm S rho phi.
Proof.
  eapply ClassicalFol.HilbertCalculus_sound with (Gamma := env_ctx Gamma Delta); [exact PROVE | ].
  rewrite satisfies_env_ctx_iff. now split.
Qed.

Corollary satisfies_exs_elim (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (x : ivar) (phi : frm L)
  (EX : satisfies_frm S rho (Exs_frm x phi))
  : exists d : S.(domain_of_discourse), satisfies_frm S (upd_env x d rho) phi.
Proof.
  apply NNPP. intros NEG. apply EX. intros d SAT. apply NEG. now exists d.
Qed.

End SATISFACTION.

Tactic Notation "mObtain" hyp(EX) "as" ident(d) ident(SAT) :=
  obtain [d SAT] with EX by satisfies_exs_elim.

(** [generalize] presents the selected facts as premises in input order.
    Keep their common structure and assignment fixed even for closed formulae. *)
Ltac pm_model base names prepare :=
  let rec collect S rho ctx BASE delta LOCAL hs :=
    lazymatch goal with
    | |- satisfies_frm ?S' ?rho' ?phi -> _ =>
      lazymatch hs with
      | ?h :: ?hs' =>
        unify S S'; unify rho rho';
        let SAT := fresh "SAT" in
        intro SAT;
        let delta' := constr:(Esnoc delta h phi) in
        let LOCAL' := constr:(@List.Forall_cons _ (satisfies_frm S rho) phi (env_formulae delta) SAT LOCAL) in
        collect S rho ctx BASE delta' LOCAL' hs';
        clear SAT
      | [] => fail "iModel: missing name"
      end
    | |- satisfies_frm _ _ _ =>
      lazymatch hs with
      | [] => apply envs_entails_sound_at with (Gamma := ctx) (Delta := delta); [exact BASE | exact LOCAL | ]
      | _ => fail "iModel: too many names"
      end
    | _ => fail "iModel: expected a satisfaction proof"
    end in
  lazymatch goal with
  | |- @satisfies_frm ?L ?S ?rho _ =>
    let BASE :=
      lazymatch type of base with
      | models _ _ => constr:(base rho)
      | satisfies_frms _ _ _ => constr:(base)
      | _ => fail "iModel: expected a model or satisfaction of the base context"
      end in
    lazymatch type of BASE with
    | satisfies_frms ?S' ?rho' ?ctx =>
      unify S S'; unify rho rho';
      prepare ();
      collect S rho ctx BASE constr:(@Enil L) constr:(List.Forall_nil (satisfies_frm S rho)) names
    end
  end.

Tactic Notation "iModel" constr(base) :=
  let prepare _ := idtac in pm_model base constr:(@nil string) prepare.

Tactic Notation "iModel" constr(base) "using" ne_hyp_list(facts) "as" constr(s) :=
  let names := pm_names s in
  let prepare _ := generalize facts in pm_model base names prepare.

End ClassicalFolProofMode.
