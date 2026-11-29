Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.ExtraFol.

Import ListNotations.
Import FolNotations.

Module FolEmbedding.

#[local] Infix "\in" := E.In.

(** A language inclusion preserves the sorts and arities of symbols. *)
#[projections(primitive)]
Record embedding (L : language) (L' : language) : Type :=
  { function_map : L.(function_symbols) -> L'.(function_symbols)
  ; constant_map : L.(constant_symbols) -> L'.(constant_symbols)
  ; relation_map : L.(relation_symbols) -> L'.(relation_symbols)
  ; function_arity : forall f : L.(function_symbols), L.(function_arity_table) f = L'.(function_arity_table) (function_map f)
  ; relation_arity : forall R : L.(relation_symbols), L.(relation_arity_table) R = L'.(relation_arity_table) (relation_map R)
  ; function_injective : forall f : L.(function_symbols), forall f' : L.(function_symbols), function_map f = function_map f' -> f = f'
  ; constant_injective : forall c : L.(constant_symbols), forall c' : L.(constant_symbols), constant_map c = constant_map c' -> c = c'
  ; relation_injective : forall R : L.(relation_symbols), forall R' : L.(relation_symbols), relation_map R = relation_map R' -> R = R'
  } as E.

#[global] Arguments function_map {L} {L'}.
#[global] Arguments constant_map {L} {L'}.
#[global] Arguments relation_map {L} {L'}.
#[global] Arguments function_arity {L} {L'}.
#[global] Arguments relation_arity {L} {L'}.
#[global] Arguments function_injective {L} {L'}.
#[global] Arguments constant_injective {L} {L'}.
#[global] Arguments relation_injective {L} {L'}.

Definition identity (L : language) : embedding L L :=
  {|
    function_map := fun f => f;
    constant_map := fun c => c;
    relation_map := fun R => R;
    function_arity := fun f => eq_refl;
    relation_arity := fun R => eq_refl;
    function_injective := fun f => fun f' => fun EQ => EQ;
    constant_injective := fun c => fun c' => fun EQ => EQ;
    relation_injective := fun R => fun R' => fun EQ => EQ;
  |}.

Definition cast_trms {L : language} {n : nat} {n' : nat} (EQ : n = n') (ts : trms L n) : trms L n' :=
  match EQ with eq_refl => ts end.

Definition _trm_function {L : language} (t : trm L) : option L.(function_symbols) :=
  match t with
  | Fun_trm f _ => Some f
  | _ => None
  end.

Definition _trm_arguments {L : language} (t : trm L) : {n : nat & trms L n} :=
  match t with
  | Fun_trm f ts => @existT _ _ _ ts
  | _ => @existT _ _ 0 O_trms
  end.

Definition _frm_relation {L : language} (p : frm L) : option L.(relation_symbols) :=
  match p with
  | Rel_frm R _ => Some R
  | _ => None
  end.

Definition _frm_arguments {L : language} (p : frm L) : {n : nat & trms L n} :=
  match p with
  | Rel_frm R ts => @existT _ _ _ ts
  | _ => @existT _ _ 0 O_trms
  end.

Lemma cast_trms_injective {L : language} {n : nat} {n' : nat} (EQ : n = n') (ts : trms L n) (ts' : trms L n)
  (EQ' : cast_trms EQ ts = cast_trms EQ ts')
  : ts = ts'.
Proof.
  destruct EQ. exact EQ'.
Qed.

Section MAP.

Context {L : language}.
Context {L' : language}.
Variable E : embedding L L'.

Fixpoint map_trm (t : trm L) : trm L' :=
  match t with
  | Var_trm x => Var_trm x
  | Fun_trm f ts => Fun_trm (E.(function_map) f) (cast_trms (E.(function_arity) f) (map_trms ts))
  | Con_trm c => Con_trm (E.(constant_map) c)
  end
with map_trms {n : nat} (ts : trms L n) : trms L' n :=
  match ts with
  | O_trms => O_trms
  | S_trms n t ts => S_trms n (map_trm t) (map_trms ts)
  end.

Fixpoint map_frm (p : frm L) : frm L' :=
  match p with
  | Rel_frm R ts => Rel_frm (E.(relation_map) R) (cast_trms (E.(relation_arity) R) (map_trms ts))
  | Eqn_frm t t' => Eqn_frm (map_trm t) (map_trm t')
  | Neg_frm p => Neg_frm (map_frm p)
  | Imp_frm p p' => Imp_frm (map_frm p) (map_frm p')
  | All_frm x p => All_frm x (map_frm p)
  end.

Fixpoint map_trm_injective (t : trm L) {struct t}
  : forall t' : trm L, map_trm t = map_trm t' -> t = t'
with map_trms_injective (n : nat) (ts : trms L n) {struct ts}
  : forall ts' : trms L n, map_trms ts = map_trms ts' -> ts = ts'.
Proof.
  - destruct t as [x | f ts | c]; intros [x' | f' ts' | c'] EQ; try discriminate EQ.
    + injection EQ as <-. reflexivity.
    + pose proof (f_equal _trm_function EQ) as EQ_F. simpl in EQ_F.
      injection EQ_F as EQ_F. obtain EQ_F' with EQ_F by function_injective. subst f'.
      pose proof (f_equal _trm_arguments EQ) as EQ_TS. simpl in EQ_TS.
      apply projT2_eq_fromEqDec in EQ_TS.
      obtain EQ_TS' with EQ_TS by cast_trms_injective.
      f_equal. eapply map_trms_injective. exact EQ_TS'.
    + injection EQ as EQ. obtain EQ' with EQ by constant_injective. subst c'. reflexivity.
  - destruct ts as [ | n t ts].
    + refine (@trms_case0 L (fun ts' => map_trms O_trms = map_trms ts' -> O_trms = ts') _). intros EQ. reflexivity.
    + refine (@trms_caseS L n (fun ts' => map_trms (S_trms n t ts) = map_trms ts' -> S_trms n t ts = ts') _). intros t' ts' EQ.
      pose proof (f_equal head EQ) as EQ_T. simpl in EQ_T.
      pose proof (f_equal tail EQ) as EQ_TS. simpl in EQ_TS.
      f_equal.
      * eapply map_trm_injective. exact EQ_T.
      * eapply map_trms_injective. exact EQ_TS.
Qed.

Lemma map_frm_injective (p : frm L) (p' : frm L)
  (EQ : map_frm p = map_frm p')
  : p = p'.
Proof.
  revert p' EQ. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros q EQ; destruct q as [R' ts' | u u' | q | q q' | y q]; try discriminate EQ.
  - pose proof (f_equal _frm_relation EQ) as EQ_R. simpl in EQ_R.
    injection EQ_R as EQ_R. obtain EQ_R' with EQ_R by relation_injective. subst R'.
    pose proof (f_equal _frm_arguments EQ) as EQ_TS. simpl in EQ_TS.
    apply projT2_eq_fromEqDec in EQ_TS.
    obtain EQ_TS' with EQ_TS by cast_trms_injective.
    f_equal. eapply map_trms_injective. exact EQ_TS'.
  - injection EQ as EQ EQ'. f_equal; eapply map_trm_injective; eassumption.
  - injection EQ as EQ. f_equal. eapply IH. exact EQ.
  - injection EQ as EQ EQ'. f_equal; [eapply IH | eapply IH']; eassumption.
  - injection EQ as <- EQ. f_equal. eapply IH. exact EQ.
Qed.

Lemma fvs_cast_trms (n : nat) (n' : nat) (EQ : n = n') (ts : trms L' n)
  : fvs_trms (cast_trms EQ ts) = fvs_trms ts.
Proof.
  destruct EQ. reflexivity.
Qed.

Fixpoint map_fvs_trm (t : trm L) {struct t}
  : fvs_trm (map_trm t) = fvs_trm t
with map_fvs_trms (n : nat) (ts : trms L n) {struct ts}
  : fvs_trms (map_trms ts) = fvs_trms ts.
Proof.
  - destruct t as [x | f ts | c]; cbn [map_trm fvs_trm]; [reflexivity | | reflexivity].
    rewrite fvs_cast_trms. eapply map_fvs_trms.
  - destruct ts as [ | n t ts]; cbn [map_trms fvs_trms]; [reflexivity | ].
    rewrite map_fvs_trm, map_fvs_trms. reflexivity.
Qed.

Lemma map_fvs_frm (p : frm L)
  : fvs_frm (map_frm p) = fvs_frm p.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; cbn [map_frm fvs_frm].
  - rewrite fvs_cast_trms. eapply map_fvs_trms.
  - rewrite !map_fvs_trm. reflexivity.
  - exact IH.
  - rewrite IH, IH'. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma map_is_free_in_frm (x : ivar) (p : frm L)
  : is_free_in_frm x (map_frm p) = is_free_in_frm x p.
Proof.
  destruct (is_free_in_frm x (map_frm p)) eqn: FREE; destruct (is_free_in_frm x p) eqn: FREE'; try reflexivity.
  - rewrite <- fv_is_free_in_frm in FREE. rewrite map_fvs_frm in FREE.
    rewrite fv_is_free_in_frm in FREE. congruence.
  - rewrite <- fv_is_free_in_frm in FREE'. rewrite <- map_fvs_frm in FREE'.
    rewrite fv_is_free_in_frm in FREE'. congruence.
Qed.

Lemma map_is_free_in_trm (x : ivar) (t : trm L)
  : is_free_in_trm x (map_trm t) = is_free_in_trm x t.
Proof.
  destruct (is_free_in_trm x (map_trm t)) eqn: FREE; destruct (is_free_in_trm x t) eqn: FREE'; try reflexivity.
  - rewrite <- fv_is_free_in_trm in FREE. rewrite map_fvs_trm in FREE.
    rewrite fv_is_free_in_trm in FREE. congruence.
  - rewrite <- fv_is_free_in_trm in FREE'. rewrite <- map_fvs_trm in FREE'.
    rewrite fv_is_free_in_trm in FREE'. congruence.
Qed.

Definition map_subst (s : subst L) : subst L' :=
  fun x => map_trm (s x).

Lemma subst_cast_trms (n : nat) (n' : nat) (EQ : n = n') (s : subst L') (ts : trms L' n)
  : subst_trms s (cast_trms EQ ts) = cast_trms EQ (subst_trms s ts).
Proof.
  destruct EQ. reflexivity.
Qed.

Fixpoint map_subst_trm (s : subst L) (t : trm L) {struct t}
  : map_trm (subst_trm s t) = subst_trm (map_subst s) (map_trm t)
with map_subst_trms (n : nat) (s : subst L) (ts : trms L n) {struct ts}
  : map_trms (subst_trms s ts) = subst_trms (map_subst s) (map_trms ts).
Proof.
  - destruct t as [x | f ts | c]; rewrite subst_trm_unfold with (s := s); simpl map_trm; rewrite subst_trm_unfold with (s := map_subst s).
    + reflexivity.
    + rewrite subst_cast_trms, map_subst_trms. reflexivity.
    + reflexivity.
  - destruct ts as [ | n t ts]; rewrite subst_trms_unfold with (s := s); simpl map_trms; rewrite subst_trms_unfold with (s := map_subst s).
    + reflexivity.
    + rewrite map_subst_trm, map_subst_trms. reflexivity.
Qed.

Lemma map_chi_frm (s : subst L) (p : frm L)
  : chi_frm (map_subst s) (map_frm p) = chi_frm s p.
Proof.
  unfold chi_frm. rewrite map_fvs_frm. f_equal. f_equal. f_equal. f_equal.
  eapply List.map_ext. intros x.
  change (maxs (fvs_trm (map_trm (s x))) = maxs (fvs_trm (s x))).
  rewrite map_fvs_trm. reflexivity.
Qed.

Lemma map_cons_subst (x : ivar) (t : trm L) (s : subst L) (z : ivar)
  : map_subst (cons_subst x t s) z = cons_subst x (map_trm t) (map_subst s) z.
Proof.
  unfold map_subst, cons_subst. destruct (B.decide (z = x)); reflexivity.
Qed.

Lemma map_subst_frm (s : subst L) (p : frm L)
  : map_frm (subst_frm s p) = subst_frm (map_subst s) (map_frm p).
Proof.
  revert s. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros s; rewrite subst_frm_unfold with (s := s); simpl map_frm; rewrite subst_frm_unfold with (s := map_subst s).
  - rewrite subst_cast_trms, map_subst_trms. reflexivity.
  - rewrite !map_subst_trm. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH, IH'. reflexivity.
  - change (All_frm x (map_frm p)) with (map_frm (All_frm x p)).
    rewrite map_chi_frm, IH. cbv zeta. f_equal.
    eapply equiv_subst_in_frm_implies_subst_frm_same. intros z.
    rewrite map_cons_subst. reflexivity.
Qed.

Corollary map_one_subst_frm (x : ivar) (t : trm L) (p : frm L)
  : map_frm (subst_frm (one_subst x t) p) = subst_frm (one_subst x (map_trm t)) (map_frm p).
Proof.
  rewrite map_subst_frm. eapply equiv_subst_in_frm_implies_subst_frm_same.
  intros z. unfold one_subst. rewrite map_cons_subst. reflexivity.
Qed.

Lemma map_varcouples (n : nat)
  : (map_trms (fst (@varcouples L n)), map_trms (snd (@varcouples L n))) = @varcouples L' n.
Proof.
  induction n as [ | n IH]; simpl; [reflexivity | ].
  destruct (@varcouples L n) as [ts ts'] eqn: COUPLES.
  destruct (@varcouples L' n) as [us us'] eqn: COUPLES'.
  simpl in IH |- *. injection IH as <- <-. reflexivity.
Qed.

Lemma cast_map_varcouples (n : nat) (n' : nat) (EQ : n = n')
  : (cast_trms EQ (map_trms (fst (@varcouples L n))), cast_trms EQ (map_trms (snd (@varcouples L n)))) = @varcouples L' n'.
Proof.
  destruct EQ. eapply map_varcouples.
Qed.

Lemma map_eqns_imp (p : frm L) (n : nat)
  : map_frm (eqns_imp p n) = eqns_imp (map_frm p) n.
Proof.
  induction n as [ | n IH]; simpl; [reflexivity | ].
  rewrite IH. reflexivity.
Qed.

Lemma eqns_imp_arity (p : frm L') (n : nat) (n' : nat)
  (EQ : n = n')
  : eqns_imp p n = eqns_imp p n'.
Proof.
  destruct EQ. reflexivity.
Qed.

Lemma map_Fun_eqAxm (f : L.(function_symbols))
  : map_frm (Fun_eqAxm f) = Fun_eqAxm (E.(function_map) f).
Proof.
  unfold Fun_eqAxm. rewrite map_eqns_imp. etransitivity.
  - eapply eqns_imp_arity. exact (E.(function_arity) f).
  - f_equal. rewrite <- cast_map_varcouples with (n := L.(function_arity_table) f) (EQ := E.(function_arity) f).
    destruct (@varcouples L (L.(function_arity_table) f)) as [ts ts']. reflexivity.
Qed.

Lemma map_Rel_eqAxm (R : L.(relation_symbols))
  : map_frm (Rel_eqAxm R) = Rel_eqAxm (E.(relation_map) R).
Proof.
  unfold Rel_eqAxm. rewrite map_eqns_imp. etransitivity.
  - eapply eqns_imp_arity. exact (E.(relation_arity) R).
  - f_equal. rewrite <- cast_map_varcouples with (n := L.(relation_arity_table) R) (EQ := E.(relation_arity) R).
    destruct (@varcouples L (L.(relation_arity_table) R)) as [ts ts']. reflexivity.
Qed.

Lemma map_proof (ps : list (frm L)) (p : frm L) (PF : proof ps p)
  : proof (List.map map_frm ps) (map_frm p).
Proof.
  induction PF; cbn [List.map map_frm].
  - eapply AXM.
  - rewrite List.map_app. eapply MP; [exact IHPF1 | exact IHPF2].
  - eapply GEN; [ | exact IHPF].
    intros p' IN. rewrite List.in_map_iff in IN. destruct IN as (p & <- & IN).
    unfold is_not_free_in_frm. rewrite map_is_free_in_frm. eapply NOT_FREE. exact IN.
  - eapply IMP1.
  - eapply IMP2.
  - eapply CP.
  - rewrite map_one_subst_frm. eapply FA1.
  - eapply FA2. unfold is_not_free_in_frm in *. rewrite map_is_free_in_frm. exact NOT_FREE.
  - eapply FA3.
  - eapply EQN_REFL.
  - eapply EQN_SYM.
  - eapply EQN_TRANS.
  - rewrite map_Fun_eqAxm. eapply EQN_FUN.
  - rewrite map_Rel_eqAxm. eapply EQN_REL.
Defined.

Lemma map_proves (Gamma : ensemble (frm L)) (p : frm L)
  (PROVE : proves Gamma p)
  : proves (E.image map_frm Gamma) (map_frm p).
Proof.
  destruct PROVE as (ps & INCL & [PF]). exists (List.map map_frm ps). split.
  - intros p' IN. change (List.In p' (List.map map_frm ps)) in IN.
    rewrite List.in_map_iff in IN. destruct IN as (p'' & <- & IN).
    rewrite E.in_image_iff. exists p''. split; [reflexivity | ]. eapply INCL. exact IN.
  - exact (inhabits (map_proof ps p PF)).
Qed.

Corollary map_sentence_closed (sigma : sentence L)
  : L.null (fvs_frm (map_frm (proj1_sig sigma))) = true.
Proof.
  rewrite map_fvs_frm. exact (proj2_sig sigma).
Qed.

Definition map_sentence (sigma : sentence L) : sentence L' :=
  @exist _ _ (map_frm (proj1_sig sigma)) (map_sentence_closed sigma).

Definition map_theory : FolTheory.Theory L -> FolTheory.Theory L' :=
  E.image map_sentence.

Lemma map_ofTheory (T : FolTheory.Theory L) (p : frm L')
  : p \in FolTheory.ofTheory (map_theory T) <-> p \in E.image map_frm (FolTheory.ofTheory T).
Proof.
  unfold FolTheory.ofTheory, map_theory. split.
  - intros IN. rewrite E.in_image_iff in IN. destruct IN as (sigma' & -> & IN).
    rewrite E.in_image_iff in IN. destruct IN as (sigma & -> & IN).
    rewrite E.in_image_iff. exists (proj1_sig sigma). split; [reflexivity | ].
    rewrite E.in_image_iff. exists sigma. split; [reflexivity | exact IN].
  - intros IN. rewrite E.in_image_iff in IN. destruct IN as (p' & -> & IN).
    rewrite E.in_image_iff in IN. destruct IN as (sigma & -> & IN).
    rewrite E.in_image_iff. exists (map_sentence sigma). split; [reflexivity | ].
    rewrite E.in_image_iff. exists sigma. split; [reflexivity | exact IN].
Qed.

Lemma map_theory_proves (T : FolTheory.Theory L) (p : frm L)
  (PROVE : proves (FolTheory.ofTheory T) p)
  : proves (FolTheory.ofTheory (map_theory T)) (map_frm p).
Proof.
  eapply extend_proves with (Gamma := E.image map_frm (FolTheory.ofTheory T)).
  - intros p' IN. rewrite map_ofTheory. exact IN.
  - eapply map_proves. exact PROVE.
Qed.

End MAP.

#[global] Arguments map_trm {L} {L'} (E) (t).
#[global] Arguments map_trms {L} {L'} (E) {n} (ts).
#[global] Arguments map_frm {L} {L'} (E) (p).
#[global] Arguments map_subst {L} {L'} (E) (s).

Fixpoint map_trm_identity (L : language) (t : trm L) {struct t}
  : map_trm (identity L) t = t
with map_trms_identity (L : language) (n : nat) (ts : trms L n) {struct ts}
  : map_trms (identity L) ts = ts.
Proof.
  - destruct t as [x | f ts | c]; simpl; [reflexivity | | reflexivity].
    rewrite map_trms_identity. reflexivity.
  - destruct ts as [ | n t ts]; simpl; [reflexivity | ].
    rewrite map_trm_identity, map_trms_identity. reflexivity.
Qed.

Lemma map_frm_identity (L : language) (p : frm L)
  : map_frm (identity L) p = p.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; simpl.
  - rewrite map_trms_identity. reflexivity.
  - rewrite !map_trm_identity. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH, IH'. reflexivity.
  - rewrite IH. reflexivity.
Qed.

End FolEmbedding.
