Require Import PnV.Prelude.Prelude.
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
  { p : frm L | forall z, is_free_in_frm z p = true -> In z xs }.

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
Definition sNeg {xs : list ivar} (s1 : scoped_frm xs) : scoped_frm xs :=
  @exist _ _ (Neg_frm (proj1_sig s1)) (fun z : ivar => fun H => _).
Next Obligation.
  exact (proj2_sig s1 z H).
Qed.

#[program]
Definition sImp {xs : list ivar} (s1 : scoped_frm xs) (s2 : scoped_frm xs) : scoped_frm xs :=
  @exist _ _ (Imp_frm (proj1_sig s1) (proj1_sig s2)) (fun z : ivar => fun H => _).
Next Obligation.
  rewrite orb_true_iff in H. destruct H as [H | H].
  - exact (proj2_sig s1 z H).
  - exact (proj2_sig s2 z H).
Qed.

#[program]
Definition sAll {xs : list ivar} (y : ivar) (s1 : scoped_frm (y :: xs)) : scoped_frm xs :=
  @exist _ _ (All_frm y (proj1_sig s1)) (fun z : ivar => fun H => _).
Next Obligation.
  s!. destruct H as [FREE NE]. pose proof (proj2_sig s1 z FREE) as claim. simpl in claim.
  destruct claim as [EQ | IN]; [now contradiction NE | exact IN].
Qed.

#[program]
Definition Con_trm_nil_scoped (c : L.(constant_symbols)) : scoped_trm [] :=
  @exist _ _ (Con_trm c) _.

#[program]
Definition subst_one_frm_nil_scoped (y : ivar) (t : scoped_trm []) (p : scoped_frm [y]) : scoped_frm [] :=
  @exist _ _ (subst_frm (one_subst y (proj1_sig t)) (proj1_sig p)) _.
Next Obligation.
  revert z H.
  assert (claim1 : forall z : ivar, is_free_in_frm z (proj1_sig p) = true -> z = y).
  { intros z FREE. now pose proof (proj2_sig p z FREE) as [EQ | []]. }
  assert (claim2 : forall z : ivar, is_not_free_in_trm z (proj1_sig t)).
  { intros z. red. pose proof (proj2_sig t z). destruct (is_free_in_trm z (proj1_sig t)) as [ | ]; [now contradiction H | reflexivity]. }
  intros z H. pose proof (one_fv_frm_subst_closed_term_close_formula y (proj1_sig t) (proj1_sig p) claim1 claim2 z) as claim3. red in claim3.
  enough (WTS : true = false) by discriminate. rewrite <- H. rewrite <- claim3. reflexivity.
Qed.

Lemma closed_frm_is_sentence (p : frm L)
  : L.null (fvs_frm (closed_frm p)) = true.
Proof.
  rewrite L.null_spec. destruct (fvs_frm (closed_frm p)) as [ | z zs] eqn: H_OBS; trivial.
  contradiction (closed_frm_closed p z). rewrite <- fv_is_free_in_frm. rewrite H_OBS; simpl; left; trivial.
Qed.

Definition sentence : Type@{Set_u} :=
  { varphi : frm L | L.null (fvs_frm varphi) = true }.

#[program]
Definition sentence_isEnumerable (enum_frm_L : isEnumerable (frm L)) : isEnumerable sentence :=
  {| enum n := @exist _ _ (closed_frm (enum n)) (closed_frm_is_sentence (enum n)) |}.
Next Obligation.
  unfold closed_frm. destruct x as [p p_eq]; simpl in *.
  assert (EQ : (close_ivars p (nodup ivar_hasEqDec (fvs_frm p))) = p).
  { enough (WTS : (nodup ivar_hasEqDec (fvs_frm p)) = []) by now rewrite WTS.
    destruct (nodup ivar_hasEqDec (fvs_frm p)) as [ | z zs] eqn: H_OBS.
    - reflexivity.
    - assert (claim : L.In z (fvs_frm p)).
      { rewrite <- L.nodup_In with (decA := ivar_hasEqDec). rewrite H_OBS. simpl. left. reflexivity. }
      rewrite L.null_spec in p_eq. rewrite p_eq in claim. contradiction claim.
  }
  exists (proj1_sig (enum_spec p)). destruct (enum_spec p) as [n n_eq]; simpl.
  rewrite <- n_eq in EQ. rewrite @exist_eq_bool with (A := frm L) (P := fun p => L.null (fvs_frm p)).
  rewrite EQ. exact n_eq.
Qed.

Definition neg_sentence (sigma : sentence) : sentence :=
  @exist (frm L) (fun varphi => L.null (fvs_frm varphi) = true) (Neg_frm (proj1_sig sigma)) (proj2_sig sigma).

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
  E.image (@proj1_sig (frm L) (fun varphi => L.null (fvs_frm varphi) = true)).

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
  fun T : Theory => Cardinality.mk (@sig (sentence L) (Thm T)) (@subSetoid (sentence L) (@subSetoid (frm L) mkSetoid_from_eq (fun varphi => L.null (fvs_frm varphi) = true)) (fun sigma => ofTheory T ⊢ proj1_sig sigma)).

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
  destruct sigma as [varphi CLOSED]; simpl in *.
  rewrite <- fv_is_free_in_frm in FREE. rewrite L.null_spec in CLOSED.
  rewrite CLOSED in FREE. contradiction.
Qed.

Lemma satisfies_frms_models (M : StructureOf L) (T : Theory L) (env : ivar -> M.(domain_of_discourse))
  (MODEL : satisfies_frms M env (ofTheory T))
  : M ⊧ T.
Proof.
  intros env' varphi IN. unfold ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as [varphi' [? IN]]; subst varphi.
  rewrite <- sentence_env_irrelevant with (env := env).
  eapply MODEL. unfold ofTheory. rewrite E.in_image_iff. exists varphi'. split; trivial.
Qed.

Lemma models_Th (M : StructureOf L)
  : M ⊧ Th M.
Proof.
  pose proof M.(domain_is_nonempty) as [d0].
  eapply satisfies_frms_models with (env := fun _ : ivar => d0).
  ii. unfold ofTheory, Th in H_IN. ss!. subst p.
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

Lemma isomorphism_satisfies_frm (p : frm L) (env : ivar -> M.(domain_of_discourse)) (env' : ivar -> M'.(domain_of_discourse))
  (ENV : forall x : ivar, to (env x) = env' x)
  : satisfies_frm M env p <-> satisfies_frm M' env' p.
Proof.
  unfold satisfies_frm. revert env env' ENV. frm_ind p; intros env env' ENV; simpl.
  - rewrite ISO.(relation_preserving), isomorphism_interpret_trms with (env' := env') by exact ENV. reflexivity.
  - rewrite <- !isomorphism_interpret_trm with (env := env) by exact ENV. split; intros EQ.
    + apply M.(eqProp_eq) in EQ. now rewrite EQ.
    + apply M'.(eqProp_eq) in EQ. apply f_equal with (f := from) in EQ.
      rewrite !_larr_rarr in EQ. now rewrite EQ.
  - now rewrite IH1 with (env' := env') by exact ENV.
  - now rewrite IH1 with (env' := env'), IH2 with (env' := env') by exact ENV.
  - assert (BODY : forall d : M.(domain_of_discourse), forall d' : M'.(domain_of_discourse), to d = d' -> (interpret_frm M (upd_env y d env) p1 <-> interpret_frm M' (upd_env y d' env') p1)).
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
  split; intros MODEL env p IN.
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

End FolModel.
