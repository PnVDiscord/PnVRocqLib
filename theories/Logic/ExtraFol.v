Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Math.SetTheory.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.

Section SCOPED.

Context {L : language}.

Definition scoped_trm (xs : list ivar) : Type@{Set_u} :=
  { t : trm L | forall z, is_free_in_trm z t = true -> In z xs }.

Definition scoped_trms (n : nat) (xs : list ivar) : Type@{Set_u} :=
  { ts : trms L n | forall z, is_free_in_trms z ts = true -> In z xs }.

Definition scoped_frm (xs : list ivar) : Type@{Set_u} :=
  { phi : frm L | forall z, is_free_in_frm z phi = true -> In z xs }.

#[program]
Definition sRel {xs : list ivar} (R : L.(relation_symbols)) (ts : scoped_trms (L.(relation_arity_table) R) xs) : scoped_frm xs :=
  @exist _ _ (Rel_frm R (proj1_sig ts)) (fun z : ivar => fun H => _).
Next Obligation.
  exact (proj2_sig ts z H).
Qed.

#[program]
Definition sEqn {xs : list ivar} (t1 : scoped_trm xs) (t2 : scoped_trm xs) : scoped_frm xs :=
  @exist _ _ (Eqn_frm t1 t2) (fun z : ivar => fun H => _).
Next Obligation.
  rewrite orb_true_iff in H. destruct H as [H | H].
  - exact (proj2_sig t1 z H).
  - exact (proj2_sig t2 z H).
Qed.

#[program]
Definition sNeg {xs : list ivar} (phi : scoped_frm xs) : scoped_frm xs :=
  @exist _ _ (Neg_frm (proj1_sig phi)) (fun z : ivar => fun H => _).
Next Obligation.
  exact (proj2_sig phi z H).
Qed.

#[program]
Definition sImp {xs : list ivar} (phi : scoped_frm xs) (psi : scoped_frm xs) : scoped_frm xs :=
  @exist _ _ (Imp_frm (proj1_sig phi) (proj1_sig psi)) (fun z : ivar => fun H => _).
Next Obligation.
  rewrite orb_true_iff in H. destruct H as [H | H].
  - exact (proj2_sig phi z H).
  - exact (proj2_sig psi z H).
Qed.

#[program]
Definition sAll {xs : list ivar} (y : ivar) (phi : scoped_frm (y :: xs)) : scoped_frm xs :=
  @exist _ _ (All_frm y (proj1_sig phi)) (fun z : ivar => fun H => _).
Next Obligation.
  s!. destruct H as [FREE NE]. pose proof (proj2_sig phi z FREE) as claim. simpl in claim.
  destruct claim as [EQ | IN]; [now contradiction NE | exact IN].
Qed.

#[program]
Definition Con_trm_nil_scoped (c : L.(constant_symbols)) : scoped_trm [] :=
  @exist _ _ (Con_trm c) _.

#[program]
Definition subst_one_frm_nil_scoped (y : ivar) (t : scoped_trm []) (phi : scoped_frm [y]) : scoped_frm [] :=
  @exist _ _ (subst_frm (one_subst y (proj1_sig t)) (proj1_sig phi)) _.
Next Obligation.
  revert z H.
  assert (claim1 : forall z : ivar, is_free_in_frm z (proj1_sig phi) = true -> z = y).
  { intros z FREE. now pose proof (proj2_sig phi z FREE) as [EQ | []]. }
  assert (claim2 : forall z : ivar, is_not_free_in_trm z (proj1_sig t)).
  { intros z. red. pose proof (proj2_sig t z). destruct (is_free_in_trm z (proj1_sig t)) as [ | ]; [now contradiction H | reflexivity]. }
  intros z H. pose proof (one_fv_frm_subst_closed_term_close_formula y (proj1_sig t) (proj1_sig phi) claim1 claim2 z) as claim3. red in claim3.
  enough (WTS : true = false) by discriminate. rewrite <- H. rewrite <- claim3. reflexivity.
Qed.

Lemma closed_frm_is_sentence (phi : frm L)
  : L.null (fvs_frm (closed_frm phi)) = true.
Proof.
  rewrite L.null_spec. destruct (fvs_frm (closed_frm phi)) as [ | z zs] eqn: H_OBS; trivial.
  contradiction (closed_frm_closed phi z). rewrite <- fv_is_free_in_frm. rewrite H_OBS; simpl; left; trivial.
Qed.

Definition sentence : Type@{Set_u} :=
  { phi : frm L | L.null (fvs_frm phi) = true }.

#[program]
Definition sentence_isEnumerable (enum_frm_L : isEnumerable (frm L)) : isEnumerable sentence :=
  {| enum n := @exist _ _ (closed_frm (enum n)) (closed_frm_is_sentence (enum n)) |}.
Next Obligation.
  unfold closed_frm. destruct x as [phi phi_eq]; simpl in *.
  assert (EQ : (close_ivars phi (nodup ivar_hasEqDec (fvs_frm phi))) = phi).
  { enough (WTS : (nodup ivar_hasEqDec (fvs_frm phi)) = []) by now rewrite WTS.
    destruct (nodup ivar_hasEqDec (fvs_frm phi)) as [ | z zs] eqn: H_OBS.
    - reflexivity.
    - assert (claim : L.In z (fvs_frm phi)).
      { rewrite <- L.nodup_In with (decA := ivar_hasEqDec). rewrite H_OBS. simpl. left. reflexivity. }
      rewrite L.null_spec in phi_eq. rewrite phi_eq in claim. contradiction claim.
  }
  exists (proj1_sig (enum_spec phi)). destruct (enum_spec phi) as [n n_eq]; simpl.
  rewrite <- n_eq in EQ. rewrite @exist_eq_bool with (A := frm L) (P := fun phi => L.null (fvs_frm phi)).
  rewrite EQ. exact n_eq.
Qed.

Definition neg_sentence (sigma : sentence) : sentence :=
  @exist (frm L) (fun phi => L.null (fvs_frm phi) = true) (Neg_frm (proj1_sig sigma)) (proj2_sig sigma).

End SCOPED.

#[global] Arguments scoped_trm : clear implicits.
#[global] Arguments scoped_trms : clear implicits.
#[global] Arguments scoped_frm : clear implicits.
#[global] Arguments sentence : clear implicits.

Module FolTheory.

Import FolHilbert.
Import TypeTheoreticImplementation.

Section METHODS.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Context `{L : !language}.

Definition Theory : Type@{Set_u} :=
  ensemble@{Set_u} (sentence L).

Definition ofTheory : Theory -> ensemble (frm L) :=
  E.image (@proj1_sig (frm L) (fun phi => L.null (fvs_frm phi) = true)).

Definition consistent (T : Theory) : Prop :=
  ofTheory T ⊬ Bot_frm.

Definition maximally_consistent (T : Theory) : Prop :=
  consistent T /\ ⟪ MAXIMAL : forall T' : Theory, forall CONSISTENT : consistent T', forall SUBSET : T \subseteq T', T' \subseteq T ⟫.

Definition Thm (T : Theory) : Theory :=
  { sigma : sentence L | ofTheory T ⊢ proj1_sig sigma }%function.

Definition complete (T : Theory) : Prop :=
  maximally_consistent (Thm T).

#[global]
Instance CardOf : hasSize Theory :=
  fun T : Theory => Cardinality.mk (@sig (sentence L) (Thm T)) (@subSetoid (sentence L) (@subSetoid (frm L) mkSetoid_from_eq (fun phi => L.null (fvs_frm phi) = true)) (fun sigma => ofTheory T ⊢ proj1_sig sigma)).

End METHODS.

#[global] Arguments Theory : clear implicits.

End FolTheory.

Module FolModel.

Import FolTheory.
Import TypeTheoreticImplementation.

#[local] Infix "\in" := E.In.

#[projections(primitive)]
Record StructureOf `{L : !language} : Type@{Set_V} :=
  { structure : isStructureOf L
  ; eqProp_eq (d : structure.(domain_of_discourse)) (d' : structure.(domain_of_discourse))
    (d_eq_d' : d == d')
    : d = d'
  } as M.

#[global] Arguments StructureOf : clear implicits.

#[global] Coercion structure : StructureOf >-> isStructureOf.
#[global] Existing Instance structure.

Section METHODS.

Context `{L : !language}.

#[projections(primitive)]
Record isomorphism (M : StructureOf L) (M' : StructureOf L) : Type :=
  { domain_equivalence : Equipotent M.(domain_of_discourse) M'.(domain_of_discourse)
  ; function_preserving (f : L.(function_symbols)) (vs : Vector.t M.(domain_of_discourse) (L.(function_arity_table) f))
    : domain_equivalence.(_rarr) (M.(function_interpret) f vs) = M'.(function_interpret) f (V.map domain_equivalence.(_rarr) vs)
  ; constant_preserving (c : L.(constant_symbols))
    : domain_equivalence.(_rarr) (M.(constant_interpret) c) = M'.(constant_interpret) c
  ; relation_preserving (R : L.(relation_symbols)) (vs : Vector.t M.(domain_of_discourse) (L.(relation_arity_table) R))
    : M.(relation_interpret) R vs <-> M'.(relation_interpret) R (V.map domain_equivalence.(_rarr) vs)
  } as ISO.

#[local] Arguments domain_equivalence {M} {M'}.
#[local] Arguments function_preserving {M} {M'}.
#[local] Arguments constant_preserving {M} {M'}.
#[local] Arguments relation_preserving {M} {M'}.

Definition isomorphism_refl (M : StructureOf L) : isomorphism M M.
Proof.
  refine (
    {|
      domain_equivalence := Equipotent_Reflexive;
      function_preserving := _;
      constant_preserving := _;
      relation_preserving := _;
    |}
  ).
  - intros f vs. change (M.(function_interpret) f vs = M.(function_interpret) f (V.map id vs)). now rewrite V.map_id.
  - intros c. reflexivity.
  - intros R vs. change (M.(relation_interpret) R vs <-> M.(relation_interpret) R (V.map id vs)). now rewrite V.map_id.
Defined.

Definition isomorphism_sym (M : StructureOf L) (M' : StructureOf L) (ISO : isomorphism M M') : isomorphism M' M.
Proof.
  assert (MAP : forall n : nat, forall vs : Vector.t M'.(domain_of_discourse) n, V.map ISO.(domain_equivalence).(_rarr) (V.map ISO.(domain_equivalence).(_larr) vs) = vs).
  { intros n vs. eapply V.vec_ext_eq. intros i. rewrite <- !V.map_spec. eapply _rarr_larr. }
  refine (
    {|
      domain_equivalence := Equipotent_Symmetric ISO.(domain_equivalence);
      function_preserving := _;
      constant_preserving := _;
      relation_preserving := _;
    |}
  ).
  - intros f vs. simpl. rewrite <- MAP at 1. rewrite <- ISO.(function_preserving). eapply _larr_rarr.
  - intros c. simpl. rewrite <- ISO.(constant_preserving). eapply _larr_rarr.
  - intros R vs. simpl. rewrite ISO.(relation_preserving), MAP. reflexivity.
Defined.

Definition isomorphism_trans (M : StructureOf L) (M' : StructureOf L) (M'' : StructureOf L) (ISO : isomorphism M M') (ISO' : isomorphism M' M'') : isomorphism M M''.
Proof.
  refine (
    {|
      domain_equivalence := Equipotent_Transitive ISO.(domain_equivalence) ISO'.(domain_equivalence);
      function_preserving := _;
      constant_preserving := _;
      relation_preserving := _;
    |}
  ).
  - intros f vs. simpl. rewrite ISO.(function_preserving), ISO'.(function_preserving), V.map_map. reflexivity.
  - intros c. simpl. rewrite ISO.(constant_preserving), ISO'.(constant_preserving). reflexivity.
  - intros R vs. simpl. rewrite ISO.(relation_preserving), ISO'.(relation_preserving), V.map_map. reflexivity.
Defined.

Definition isomorphic (M : StructureOf L) (M' : StructureOf L) : Prop :=
  inhabited (isomorphism M M').

#[global]
Instance isomorphic_Equivalence
  : Equivalence isomorphic.
Proof.
  split.
  - intros M. exact (inhabits (isomorphism_refl M)).
  - intros M M' [ISO]. exact (inhabits (isomorphism_sym M M' ISO)).
  - intros M M' M'' [ISO] [ISO']. exact (inhabits (isomorphism_trans M M' M'' ISO ISO')).
Qed.

#[global]
Instance StructureOf_isSetoid : isSetoid (StructureOf L) :=
  { eqProp := isomorphic
  ; eqProp_Equivalence := isomorphic_Equivalence
  }.

#[global]
Instance CardOf : hasSize (StructureOf L) :=
  fun M : StructureOf L => Cardinality.ofType M.(domain_of_discourse).

Definition Th (M : StructureOf L) : Theory L :=
  { sigma : sentence L | exists env : ivar -> M.(domain_of_discourse), satisfies_frm M env (proj1_sig sigma) }%function.

Definition models (M : StructureOf L) (T : Theory L) : Prop :=
  forall env : ivar -> M.(domain_of_discourse), satisfies_frms M env (ofTheory T).

#[local] Infix "⊧" := models.

Lemma sentence_env_irrelevant (M : isStructureOf L) (sigma : sentence L) (env : ivar -> M.(domain_of_discourse)) (env' : ivar -> M.(domain_of_discourse))
  : satisfies_frm M env (proj1_sig sigma) <-> satisfies_frm M env' (proj1_sig sigma).
Proof.
  unfold satisfies_frm. eapply interpret_frm_ext. intros z FREE.
  destruct sigma as [phi CLOSED]; simpl in *.
  rewrite <- fv_is_free_in_frm in FREE. rewrite L.null_spec in CLOSED.
  rewrite CLOSED in FREE. contradiction.
Qed.

Lemma satisfies_frms_models (M : StructureOf L) (T : Theory L) (env : ivar -> M.(domain_of_discourse))
  (MODEL : satisfies_frms M env (ofTheory T))
  : M ⊧ T.
Proof.
  intros env' phi IN. unfold ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as [sigma [? IN]]; subst phi.
  rewrite <- sentence_env_irrelevant with (env := env).
  eapply MODEL. unfold ofTheory. rewrite E.in_image_iff. exists sigma. split; trivial.
Qed.

Lemma models_Th (M : StructureOf L)
  : M ⊧ Th M.
Proof.
  pose proof M.(domain_is_nonempty) as [d0].
  eapply satisfies_frms_models with (env := fun _ : ivar => d0).
  ii. unfold ofTheory, Th in H_IN. ss!. subst phi.
  erewrite sentence_env_irrelevant; eauto.
Qed.

Lemma models_iff_exists_env (M : StructureOf L) (T : Theory L)
  : M ⊧ T <-> (exists env : ivar -> M.(domain_of_discourse), satisfies_frms M env (ofTheory T)).
Proof.
  split.
  - intros MODEL. pose proof M.(domain_is_nonempty) as [d0]. exists (fun _ : ivar => d0). eapply MODEL.
  - intros [env MODEL]. eapply satisfies_frms_models; eauto.
Qed.

Definition elementarily_equivalent (M : StructureOf L) (M' : StructureOf L) : Prop :=
  Th M == Th M'.

End METHODS.

#[global] Arguments domain_equivalence {L} {M} {M'}.
#[global] Arguments function_preserving {L} {M} {M'}.
#[global] Arguments constant_preserving {L} {M} {M'}.
#[global] Arguments relation_preserving {L} {M} {M'}.

Infix "⊧" := models.
Infix "≡ₑ" := elementarily_equivalent.
Infix "≅" := isomorphism.

Section ISOMORPHISM_INVARIANCE.

Context {L : language} {M : StructureOf L} {M' : StructureOf L} (ISO : M ≅ M').

#[local] Abbreviation to := ISO.(domain_equivalence).(_rarr).
#[local] Abbreviation from := ISO.(domain_equivalence).(_larr).

Lemma isomorphism_interpret_trm (t : trm L) (env : ivar -> M.(domain_of_discourse)) (env' : ivar -> M'.(domain_of_discourse))
  (ENV : forall x : ivar, to (env x) = env' x)
  : to (interpret_trm M env t) = interpret_trm M' env' t
with isomorphism_interpret_trms (n : nat) (ts : trms L n) (env : ivar -> M.(domain_of_discourse)) (env' : ivar -> M'.(domain_of_discourse))
  (ENV : forall x : ivar, to (env x) = env' x)
  : V.map to (interpret_trms M env ts) = interpret_trms M' env' ts.
Proof.
  - trm_ind t; simpl.
    + eapply ENV.
    + rewrite ISO.(function_preserving). erewrite isomorphism_interpret_trms by exact ENV. reflexivity.
    + eapply ISO.(constant_preserving).
  - trms_ind ts; simpl.
    + reflexivity.
    + erewrite isomorphism_interpret_trm by exact ENV. rewrite IH. reflexivity.
Qed.

Lemma isomorphism_satisfies_frm (phi : frm L) (env : ivar -> M.(domain_of_discourse)) (env' : ivar -> M'.(domain_of_discourse))
  (ENV : forall x : ivar, to (env x) = env' x)
  : satisfies_frm M env phi <-> satisfies_frm M' env' phi.
Proof.
  unfold satisfies_frm. revert env env' ENV. induction phi as [R ts | t1 t2 | phi' IH1 | phi' IH1 psi IH2 | y phi' IH1]; intros env env' ENV; simpl.
  - rewrite ISO.(relation_preserving), isomorphism_interpret_trms with (env' := env') by exact ENV. reflexivity.
  - rewrite <- !isomorphism_interpret_trm with (env := env) by exact ENV. split; intros EQ.
    + apply M.(eqProp_eq) in EQ. now rewrite EQ.
    + apply M'.(eqProp_eq) in EQ. apply f_equal with (f := from) in EQ.
      rewrite !_larr_rarr in EQ. now rewrite EQ.
  - now rewrite IH1 with (env' := env') by exact ENV.
  - now rewrite IH1 with (env' := env'), IH2 with (env' := env') by exact ENV.
  - assert (BODY : forall d : M.(domain_of_discourse), forall d' : M'.(domain_of_discourse), to d = d' -> (interpret_frm M (upd_env y d env) phi' <-> interpret_frm M' (upd_env y d' env') phi')).
    { intros d d' EQ. eapply IH1. intros x. unfold upd_env.
      destruct (B.decide (x = y)); [exact EQ | eapply ENV].
    }
    split; intros ALL d.
    + exact (proj1 (BODY (from d) d (ISO.(domain_equivalence).(_rarr_larr) d)) (ALL (from d))).
    + exact (proj2 (BODY d (to d) eq_refl) (ALL (to d))).
Qed.

Theorem isomorphism_models (T : Theory L)
  : M ⊧ T <-> M' ⊧ T.
Proof.
  split; intros MODEL env phi IN.
  - rewrite <- isomorphism_satisfies_frm with (env := fun x => from (env x)).
    + eapply MODEL. exact IN.
    + intros x. eapply _rarr_larr.
  - rewrite isomorphism_satisfies_frm with (env' := fun x => to (env x)) by reflexivity.
    eapply MODEL. exact IN.
Qed.

Theorem isomorphism_elementarily_equivalent
  : M ≡ₑ M'.
Proof.
  intros sigma. split; intros [env SAT].
  - exists (fun x => to (env x)). rewrite <- isomorphism_satisfies_frm with (env := env) by reflexivity. exact SAT.
  - exists (fun x => from (env x)). rewrite -> isomorphism_satisfies_frm with (env' := env).
    + exact SAT.
    + intros x. eapply _rarr_larr.
Qed.

End ISOMORPHISM_INVARIANCE.

Section ELEMENTARY.

Context {L : language}.

Fixpoint is_qf_frm (phi : frm L) {struct phi} : bool :=
  match phi with
  | All_frm _ _ => false
  | Neg_frm psi => is_qf_frm psi
  | Imp_frm psi psi' => is_qf_frm psi && is_qf_frm psi'
  | _ => true
  end.

Variant isEmbedding (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)) : Prop :=
  | isEmbedding_intro
    (INJECTIVE : forall d, forall d', h d = h d' -> d = d')
    (FUNCTIONS : forall f, forall vs, h (M.(function_interpret) f vs) = M'.(function_interpret) f (V.map h vs))
    (CONSTANTS : forall c, h (M.(constant_interpret) c) = M'.(constant_interpret) c)
    (RELATIONS : forall R, forall vs, M.(relation_interpret) R vs <-> M'.(relation_interpret) R (V.map h vs))
    : isEmbedding M M' h.

Definition isElementary (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)) : Prop :=
  forall rho : ivar -> M.(domain_of_discourse), forall phi : frm L, satisfies_frm M rho phi <-> satisfies_frm M' (fun x => h (rho x)) phi.

Definition TarskiVaught_map (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)) : Prop :=
  forall rho : ivar -> M.(domain_of_discourse), forall x : ivar, forall phi : frm L, (forall d, satisfies_frm M' (upd_env x (h d) (fun y => h (rho y))) phi) -> forall e, satisfies_frm M' (upd_env x e (fun y => h (rho y))) phi.

Variant isSubuniverse (M : StructureOf L) (A : ensemble M.(domain_of_discourse)) : Prop :=
  | isSubuniverse_intro
    (NONEMPTY : exists d, d \in A)
    (CONSTANTS : forall c, M.(constant_interpret) c \in A)
    (FUNCTIONS : forall f, forall vs, (forall i, V.nth vs i \in A) -> M.(function_interpret) f vs \in A)
    : isSubuniverse M A.

Definition TarskiVaught_subset (M : StructureOf L) (A : ensemble M.(domain_of_discourse)) : Prop :=
  forall rho : ivar -> M.(domain_of_discourse), (forall y, rho y \in A) -> forall x : ivar, forall phi : frm L, (forall d, d \in A -> satisfies_frm M (upd_env x d rho) phi) -> forall d, satisfies_frm M (upd_env x d rho) phi.

Fixpoint argument_vars (n : nat) (x : ivar) {struct n} : trms L n :=
  match n with
  | O => O_trms
  | S n' => S_trms n' (Var_trm x) (argument_vars n' (S x))
  end.

Lemma interpret_argument_vars (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)) (n : nat) (vs : Vector.t M.(domain_of_discourse) n) (d : M.(domain_of_discourse)) (rho : ivar -> M'.(domain_of_discourse)) (x : ivar)
  (ENV : forall i : nat, rho (x + i) = h (List.nth i (V.to_list vs) d))
  : interpret_trms M' rho (argument_vars n x) = V.map h vs.
Proof.
  revert x ENV. induction vs as [ | n d' vs IH]; intros x ENV; simpl.
  - reflexivity.
  - f_equal.
    + pose proof (ENV 0) as HEAD. now rewrite Nat.add_0_r in HEAD.
    + apply IH. intros i. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact (ENV (S i)).
Qed.

Section MAP.

Context (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)).

Lemma realize_arguments (n : nat) (vs : Vector.t M.(domain_of_discourse) n) (d : M.(domain_of_discourse))
  : exists rho : ivar -> M.(domain_of_discourse), rho 0 = d /\ interpret_trms M rho (argument_vars n 1) = vs /\ interpret_trms M' (fun x => h (rho x)) (argument_vars n 1) = V.map h vs.
Proof.
  exists (fun x => match x with O => d | S i => List.nth i (V.to_list vs) d end).
  splits; [reflexivity | | ].
  - transitivity (V.map id vs); [ | apply V.map_id]. apply interpret_argument_vars with (M := M) (d := d). reflexivity.
  - apply interpret_argument_vars with (M := M) (d := d). reflexivity.
Qed.

Lemma isEmbedding_of_atomic
  (ATOMIC : forall rho : ivar -> M.(domain_of_discourse), forall phi : frm L, is_atomic_frm phi = true -> (satisfies_frm M rho phi <-> satisfies_frm M' (fun x => h (rho x)) phi))
  : isEmbedding M M' h.
Proof.
  unfold satisfies_frm in ATOMIC. econs.
  - intros d d' EQ. apply M.(eqProp_eq).
    pose proof (ATOMIC (fun z => match z with O => d | S _ => d' end) (Eqn_frm (Var_trm 0) (Var_trm 1)) eq_refl) as SAME.
    simpl in SAME. rewrite SAME, EQ. reflexivity.
  - intros f vs. pose proof (realize_arguments _ vs (M.(function_interpret) f vs)) as (rho & RES & ARGS & ARGS').
    pose proof (ATOMIC rho (Eqn_frm (Var_trm 0) (Fun_trm f (argument_vars _ 1))) eq_refl) as SAME.
    simpl in SAME. rewrite ARGS, ARGS', RES in SAME. apply M'.(eqProp_eq). now rewrite <- SAME.
  - intros c. pose proof (ATOMIC (fun _ => M.(constant_interpret) c) (Eqn_frm (Var_trm 0) (Con_trm c)) eq_refl) as SAME.
    simpl in SAME. apply M'.(eqProp_eq). now rewrite <- SAME.
  - intros R vs. pose proof M.(domain_is_nonempty) as [d].
    pose proof (realize_arguments _ vs d) as (rho & _ & ARGS & ARGS').
    pose proof (ATOMIC rho (Rel_frm R (argument_vars _ 1)) eq_refl) as SAME.
    simpl in SAME. now rewrite ARGS, ARGS' in SAME.
Qed.

Corollary isElementary_isEmbedding
  (ELEMENTARY : isElementary M M' h)
  : isEmbedding M M' h.
Proof.
  apply isEmbedding_of_atomic. intros rho phi _. exact (ELEMENTARY rho phi).
Qed.

Section EMBEDDING.

Context (EMBED : isEmbedding M M' h).

Lemma isEmbedding_interpret_trm (rho : ivar -> M.(domain_of_discourse)) (t : trm L)
  : h (interpret_trm M rho t) = interpret_trm M' (fun x => h (rho x)) t
with isEmbedding_interpret_trms (rho : ivar -> M.(domain_of_discourse)) (n : nat) (ts : trms L n)
  : V.map h (interpret_trms M rho ts) = interpret_trms M' (fun x => h (rho x)) ts.
Proof.
  - destruct EMBED as [_ FUNCTIONS CONSTANTS _]. trm_ind t; simpl.
    + reflexivity.
    + now rewrite FUNCTIONS, isEmbedding_interpret_trms.
    + apply CONSTANTS.
  - trms_ind ts; simpl.
    + reflexivity.
    + now rewrite isEmbedding_interpret_trm, IH.
Qed.

Lemma isEmbedding_satisfies_qf (rho : ivar -> M.(domain_of_discourse)) (phi : frm L)
  (QF : is_qf_frm phi = true)
  : satisfies_frm M rho phi <-> satisfies_frm M' (fun x => h (rho x)) phi.
Proof.
  unfold satisfies_frm. induction phi as [R ts | t t' | phi IH | phi IH psi IH' | x phi IH]; simpl in *.
  - pose proof EMBED as [_ _ _ RELATIONS]. now rewrite RELATIONS, isEmbedding_interpret_trms.
  - pose proof EMBED as [INJECTIVE _ _ _]. rewrite <- !isEmbedding_interpret_trm. split; intros EQ.
    + apply M.(eqProp_eq) in EQ. now rewrite EQ.
    + apply M'.(eqProp_eq) in EQ. apply INJECTIVE in EQ. now rewrite EQ.
  - now rewrite IH.
  - rewrite Bool.andb_true_iff in QF. destruct QF as (QF & QF'). now rewrite IH, IH'.
  - discriminate.
Qed.

End EMBEDDING.

Lemma satisfies_map_upd (rho : ivar -> M.(domain_of_discourse)) (x : ivar) (d : M.(domain_of_discourse)) (phi : frm L)
  : satisfies_frm M' (fun y => h (upd_env x d rho y)) phi <-> satisfies_frm M' (upd_env x (h d) (fun y => h (rho y))) phi.
Proof.
  unfold satisfies_frm. apply interpret_frm_ext. intros y _. unfold upd_env.
  destruct (B.decide (y = x)); reflexivity.
Qed.

Theorem Tarski_Vaught_criterion
  (EMBED : isEmbedding M M' h)
  (TV : TarskiVaught_map M M' h)
  : isElementary M M' h.
Proof.
  intros rho phi. revert rho. induction phi as [R ts | t t' | phi IH | phi IH psi IH' | x phi IH]; intros rho.
  - apply isEmbedding_satisfies_qf; [exact EMBED | reflexivity].
  - apply isEmbedding_satisfies_qf; [exact EMBED | reflexivity].
  - unfold satisfies_frm in *. simpl. now rewrite IH.
  - unfold satisfies_frm in *. simpl. now rewrite IH, IH'.
  - split; intros ALL.
    + change (forall e, satisfies_frm M' (upd_env x e (fun y => h (rho y))) phi).
      apply TV. intros d. rewrite <- satisfies_map_upd, <- IH. exact (ALL d).
    + intros d. change (satisfies_frm M (upd_env x d rho) phi). rewrite IH, satisfies_map_upd. exact (ALL (h d)).
Qed.

Theorem Tarski_Vaught_criterion_converse
  (ELEMENTARY : isElementary M M' h)
  : TarskiVaught_map M M' h.
Proof.
  unfold isElementary in *.
  intros rho x phi IMAGE.
  change (satisfies_frm M' (fun y => h (rho y)) (All_frm x phi)).
  rewrite <- ELEMENTARY. intros d. change (satisfies_frm M (upd_env x d rho) phi). rewrite ELEMENTARY, satisfies_map_upd. apply IMAGE.
Qed.

Theorem isElementary_satisfies_frms (rho : ivar -> M.(domain_of_discourse)) (Gamma : ensemble (frm L))
  (ELEMENTARY : isElementary M M' h)
  : satisfies_frms M rho Gamma <-> satisfies_frms M' (fun x => h (rho x)) Gamma.
Proof.
  unfold isElementary in *.
  split; intros SAT phi IN.
  - rewrite <- ELEMENTARY. exact (SAT phi IN).
  - rewrite ELEMENTARY. exact (SAT phi IN).
Qed.

Theorem isElementary_models (T : FolTheory.Theory L)
  (ELEMENTARY : isElementary M M' h)
  : M ⊧ T <-> M' ⊧ T.
Proof.
  pose proof M.(domain_is_nonempty) as [d]. split; intros MODEL.
  - eapply satisfies_frms_models with (env := fun _ => h d).
    rewrite <- isElementary_satisfies_frms with (rho := fun _ => d) by exact ELEMENTARY. apply MODEL.
  - eapply satisfies_frms_models with (env := fun _ => d).
    rewrite isElementary_satisfies_frms by exact ELEMENTARY. apply MODEL.
Qed.

Theorem isElementary_elementarily_equivalent
  (ELEMENTARY : isElementary M M' h)
  : M ≡ₑ M'.
Proof.
  unfold isElementary in *.
  intros sigma. split; intros [rho SAT].
  - exists (fun x => h (rho x)). now rewrite <- ELEMENTARY.
  - pose proof M.(domain_is_nonempty) as [d]. exists (fun _ => d).
    rewrite ELEMENTARY, sentence_env_irrelevant with (env' := rho). exact SAT.
Qed.

Corollary isElementary_compose (M'' : StructureOf L) (h' : M'.(domain_of_discourse) -> M''.(domain_of_discourse))
  (ELEMENTARY : isElementary M M' h)
  (ELEMENTARY' : isElementary M' M'' h')
  : isElementary M M'' (fun d => h' (h d)).
Proof.
  unfold isElementary in *. intros rho phi. now rewrite ELEMENTARY, ELEMENTARY'.
Qed.

End MAP.

Corollary isomorphism_isElementary (M : StructureOf L) (M' : StructureOf L) (ISO : M ≅ M')
  : isElementary M M' ISO.(domain_equivalence).(_rarr).
Proof.
  intros rho phi. now apply isomorphism_satisfies_frm with (ISO := ISO).
Qed.

End ELEMENTARY.

Lemma proves_of_valid_in_model {L : language} (M : StructureOf L) (phi : frm L)
  (VALID : forall rho : ivar -> M.(domain_of_discourse), satisfies_frm M rho phi)
  : proves (FolTheory.ofTheory (Th M)) phi.
Proof.
  apply open_closed_frm, for_ByHyp. unfold FolTheory.ofTheory. rewrite E.in_image_iff.
  exists (@exist _ _ (closed_frm phi) (closed_frm_is_sentence phi)). split; [reflexivity | ].
  pose proof M.(domain_is_nonempty) as [d]. exists (fun _ => d).
  now apply interpret_close_ivars_intro.
Qed.

End FolModel.
