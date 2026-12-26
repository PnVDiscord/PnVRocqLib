Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.FolFramework.

Module FolHoas.

Import ListNotations.
Import InternalSyntax.
Import DoNotations.

#[local] Open Scope monad_scope.
#[local] Infix "\in" := E.In.

(** A binder is opened once, with a level. The meaning of a schema is the
    resulting contextual term. A client can inspect the outer constructor of
    an argument, so applying its Rocq function directly to a compound term
    need not agree with substituting into that contextual term. *)
Variant hsort : Set :=
  | hIndividual
  | hFormula.

Section INPUT.

Context {L : language} {V : Set} {M : Set}.

Inductive htrm : Type@{Set_u} :=
  | hVar (x : V)
  | hFree (x : ivar)
  | hCon (c : L.(constant_symbols))
  | hFun (f : L.(function_symbols)) (ts : htrms (L.(function_arity_table) f))
  | hMeta (i : M) (n : nat) (ts : htrms n)
with htrms : nat -> Type@{Set_u} :=
  | hNil : htrms O
  | hCons (n : nat) (t : htrm) (ts : htrms n) : htrms (S n).

Inductive hfrm : Type@{Set_u} :=
  | hRel (R : L.(relation_symbols)) (ts : htrms (L.(relation_arity_table) R))
  | hPred (i : M) (n : nat) (ts : htrms n)
  | hEq (t : htrm) (t' : htrm)
  | hNeg (p : hfrm)
  | hImp (p : hfrm) (p' : hfrm)
  | hAll (p : V -> hfrm).

Inductive hbinder : Type@{Set_u} :=
  | hBody (p : hfrm)
  | hBind (s : hsort) (n : nat) (b : M -> hbinder).

Definition hBot : hfrm :=
  hNeg (hAll (fun x => hEq (hVar x) (hVar x))).

Definition hAnd (p : hfrm) (p' : hfrm) : hfrm :=
  hNeg (hImp p (hNeg p')).

Definition hOr (p : hfrm) (p' : hfrm) : hfrm :=
  hNeg (hAnd (hNeg p) (hNeg p')).

Definition hIff (p : hfrm) (p' : hfrm) : hfrm :=
  hAnd (hImp p p') (hImp p' p).

Definition hForall (p : htrm -> hfrm) : hfrm :=
  hAll (fun x => p (hVar x)).

Definition hExists (p : htrm -> hfrm) : hfrm :=
  hNeg (hForall (fun x => hNeg (p x))).

Section CURRY.

Context {A : Type@{Set_u}}.

Fixpoint hcurried (n : nat) : Type@{Set_u} :=
  match n with
  | O => A
  | S n' => htrm -> hcurried n'
  end.

Fixpoint hcurry (n : nat) : (htrms n -> A) -> hcurried n :=
  match n as n' return (htrms n' -> A) -> hcurried n' with
  | O => fun f => f hNil
  | S n' => fun f => fun t => hcurry n' (fun ts => f (hCons n' t ts))
  end.

Fixpoint happly {n : nat} (ts : htrms n) : hcurried n -> A :=
  match ts in htrms n' return hcurried n' -> A with
  | hNil => id
  | hCons _ t ts' => fun f => happly ts' (f t)
  end.

Corollary happly_hcurry (n : nat) (ts : htrms n) (f : htrms n -> A)
  : happly ts (hcurry n f) = f ts.
Proof.
  induction ts as [ | n t ts IH]; simpl; [reflexivity | apply IH].
Qed.

End CURRY.

Definition hFunction (n : nat) (b : @hcurried htrm n -> hbinder) : hbinder :=
  hBind hIndividual n (fun i => b (hcurry n (hMeta i n))).

Definition hPredicate (n : nat) (b : @hcurried hfrm n -> hbinder) : hbinder :=
  hBind hFormula n (fun i => b (hcurry n (hPred i n))).

End INPUT.

#[global] Arguments htrm (L) (V) (M) : clear implicits.
#[global] Arguments htrms (L) (V) (M) (_) : clear implicits.
#[global] Arguments hfrm (L) (V) (M) : clear implicits.
#[global] Arguments hbinder (L) (V) (M) : clear implicits.

Module HoasNotations.

Notation "'∀ₕ' x , p" := (hForall (fun x => p)) (at level 200, x binder, right associativity).
Notation "'∃ₕ' x , p" := (hExists (fun x => p)) (at level 200, x binder, right associativity).

End HoasNotations.

Definition hschema (L : language) : Type :=
  forall V : Set, forall M : Set, hbinder L V M.

Definition declared (slots : list (hsort * nat)) (i : nat) (s : hsort) (n : nat) : bool :=
  match nth_error slots i, s with
  | Some (hIndividual, n'), hIndividual => Nat.eqb n n'
  | Some (hFormula, n'), hFormula => Nat.eqb n n'
  | _, _ => false
  end.

Section CHECK.

Context {L : language}.

Fixpoint telescope (b : hbinder L nat nat) (slots : list (hsort * nat)) {struct b} : list (hsort * nat) * hfrm L nat nat :=
  match b with
  | hBody p => (slots, p)
  | hBind s n b' => telescope (b' (length slots)) (slots ++ [(s, n)])
  end.

Section BODY.

Context (slots : list (hsort * nat)).

Section TERMS.

Context (d : nat).

Fixpoint htrm_wf (t : htrm L nat nat) : bool :=
  match t with
  | hVar i => Nat.ltb i d
  | hFree _ => false
  | hCon _ => true
  | hFun _ ts => htrms_wf ts
  | hMeta i n ts => declared slots i hIndividual n && htrms_wf ts
  end
with htrms_wf {n : nat} (ts : htrms L nat nat n) : bool :=
  match ts with
  | hNil => true
  | hCons _ t ts' => htrm_wf t && htrms_wf ts'
  end.

End TERMS.

Fixpoint hfrm_wf (d : nat) (p : hfrm L nat nat) {struct p} : bool :=
  match p with
  | hRel _ ts => htrms_wf d ts
  | hPred i n ts => declared slots i hFormula n && htrms_wf d ts
  | hEq t t' => htrm_wf d t && htrm_wf d t'
  | hNeg p => hfrm_wf d p
  | hImp p p' => hfrm_wf d p && hfrm_wf d p'
  | hAll p => hfrm_wf (S d) (p d)
  end.

End BODY.

Definition hschema_wf (b : hschema L) : bool :=
  let (slots, p) := telescope (b nat nat) [] in hfrm_wf slots 0 p.

#[projections(primitive)]
Record checked_schema : Type :=
  mk_checked_schema
  { source : hschema L
  ; checked : hschema_wf source = true
  } as h.

End CHECK.

#[global] Arguments checked_schema (L) : clear implicits.
#[global] Arguments source {L}.
#[global] Arguments checked {L}.

Definition bound_name (ws : list ivar) (i : nat) : ivar :=
  S (maxs ws) + i.

Definition formal_names (ws : list ivar) (n : nat) : list ivar :=
  SchemaTheory.parameter_vars ws ++ map (bound_name ws) (seq 0 n).

Lemma formal_names_nodup (ws : list ivar) (n : nat)
  : NoDup (formal_names ws n).
Proof.
  apply NoDup_app.
  - apply SchemaTheory.parameter_vars_nodup.
  - apply NoDup_map_inj; [apply seq_NoDup | ]. intros i i' IN IN' EQ. unfold bound_name in EQ. lia.
  - intros x IN IN'. rewrite SchemaTheory.in_parameter_vars in IN. rewrite in_map_iff in IN'.
    destruct IN' as (i & <- & IN'). obtain LE with IN by in_maxs_ge. unfold bound_name in LE. lia.
Qed.

(** Image arguments are ordinary first-order variables in telescope order.
    Before abstraction, collect their remaining free variables. This prevents
    a missing parameter from being captured by a generated formal name. *)
Variant himage (L : language) : Type :=
  | hTrmImage (xs : list ivar) (t : trm L)
  | hFrmImage (xs : list ivar) (p : frm L).

#[global] Arguments hTrmImage {L} (xs) (t).
#[global] Arguments hFrmImage {L} (xs) (p).

Definition image_parameters {L : language} (a : himage L) : list ivar :=
  let (xs, ys) := match a with hTrmImage xs t => (xs, fvs_trm t) | hFrmImage xs p => (xs, fvs_frm p) end in filter (fun x => negb (existsb (Nat.eqb x) xs)) ys.

Definition images_parameters {L : language} (as_ : list (himage L)) : list ivar :=
  SchemaTheory.parameter_vars (flat_map image_parameters as_).

Definition image_subst {L : language} (ws : list ivar) (xs : list ivar) (x : ivar) : trm L :=
  Var_trm (maybe x (bound_name ws) (list_index x xs)).

Section COMPILER.

Import ChurchStyleStlc1.
Import ExternalSyntax.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation L_H := (fol_hoas (V := vocabulary_of L)).
#[local] Abbreviation L_E := (AxiomSchema.schema_language (L := L)).
#[local] Abbreviation trm_type := (FolViewer.trm_type (L := L)).
#[local] Abbreviation trms_type := (FolViewer.trms_type (L := L)).
#[local] Abbreviation frm_type := (FolViewer.frm_type (L := L)).
#[local] Abbreviation var := (AxiomSchema.var (L := L)).
#[local] Abbreviation symbol := (AxiomSchema.symbol (L := L)).
#[local] Abbreviation schema_context := (AxiomSchema.schema_context (L := L)).
#[local] Abbreviation schema := (AxiomSchema.schema (L := L)).

Definition result_type (s : hsort) : typ L_H :=
  match s with hIndividual => trm_type | hFormula => frm_type end.

Fixpoint pack (n : nat) (ts : list (trm L_E)) {struct ts} : trm L_E :=
  match ts with
  | [] => symbol Nil_symbol
  | t :: ts' => App_trm (App_trm (symbol (Cons_symbol (Nat.pred n))) t) (pack (Nat.pred n) ts')
  end.

Section PARAMETERS.

Context (ws : list ivar).

Lemma formal_context_nodup (n : nat)
  : NoDup (map fst (schema_context (formal_names ws n))).
Proof.
  unfold AxiomSchema.schema_context, FolViewer.variable_context. rewrite map_map.
  apply NoDup_map_inj; [apply formal_names_nodup | ]. intros x x' IN IN' EQ. now injection EQ.
Qed.

Definition hmeta (i : nat) (s : hsort) (n : nat) : HOPU.meta (L := L_H) :=
  (i, (@HOPU.meta_context_of_nodup L_H (schema_context (formal_names ws n)) (formal_context_nodup n), result_type s)).

Definition hole (i : nat) (s : hsort) (n : nat) (ts : list (trm L_E)) : trm L_E :=
  HOPU.apps (@Con_trm L_E (@HOPU.flexible L_H (hmeta i s n))) (map var (SchemaTheory.parameter_vars ws) ++ ts).

Fixpoint ctrm (t : htrm L nat nat) : trm L_E :=
  match t with
  | hVar i => var (bound_name ws i)
  | hFree x => var x
  | hCon c => symbol (Constant_symbol c)
  | hFun f ts => App_trm (symbol (Function_symbol f)) (pack (L.(InternalSyntax.function_arity_table) f) (ctrms ts))
  | hMeta i n ts => hole i hIndividual n (ctrms ts)
  end
with ctrms {n : nat} (ts : htrms L nat nat n) : list (trm L_E) :=
  match ts with
  | hNil => []
  | hCons _ t ts' => ctrm t :: ctrms ts'
  end.

Fixpoint cfrm (d : nat) (p : hfrm L nat nat) {struct p} : trm L_E :=
  match p with
  | hRel R ts => App_trm (symbol (Relation_symbol R)) (pack (L.(InternalSyntax.relation_arity_table) R) (ctrms ts))
  | hPred i n ts => hole i hFormula n (ctrms ts)
  | hEq t t' => AxiomSchema.eq (ctrm t) (ctrm t')
  | hNeg p => FolCanonical.neg (cfrm d p)
  | hImp p p' => FolCanonical.imp (cfrm d p) (cfrm d p')
  | hAll p => FolCanonical.all (mk_name (bound_name ws d)) trm_type (cfrm (S d) (p d))
  end.

Definition compile (b : hschema L) : trm L_E :=
  cfrm 0 (snd (telescope (b nat nat) [])).

Variant in_scope (xs : list ivar) (d : nat) : Prop :=
  | in_scope_intro
    (PARAMETERS : incl ws xs)
    (BOUND : forall i : nat, i < d -> In (bound_name ws i) xs).

Lemma in_scope_cons (xs : list ivar) (d : nat)
  (SCOPE : in_scope xs d)
  : in_scope (bound_name ws d :: xs) (S d).
Proof.
  destruct SCOPE as (PARAMETERS & BOUND). econs.
  - intros x IN. right. now apply PARAMETERS.
  - intros i LT. destruct (Nat.eq_dec i d) as [-> | NE]; [now left | ].
    right. apply BOUND. lia.
Qed.

Inductive typed_arguments (xs : list ivar) : nat -> list (trm L_E) -> Prop :=
  | typed_arguments_nil : typed_arguments xs 0 []
  | typed_arguments_cons (n : nat) (t : trm L_E) (ts : list (trm L_E))
    (T : Typing (schema_context xs) t trm_type)
    (TS : typed_arguments xs n ts)
    : typed_arguments xs (S n) (t :: ts).

Lemma pack_typing (xs : list ivar) (n : nat) (ts : list (trm L_E))
  (TYPED : typed_arguments xs n ts)
  : inhabited (Typing (schema_context xs) (pack n ts) (trms_type n)).
Proof.
  induction TYPED as [ | n t ts T TS [IH]].
  - econs. econs 4.
  - econs. econs 2; [ | exact IH]. econs 2; [ | exact T]. econs 4.
Qed.

Corollary var_typing (xs : list ivar) (x : ivar)
  (IN : In x xs)
  : Typing (schema_context xs) (var x) trm_type.
Proof.
  apply Var_typ. apply HOPU.embed_lookup. now apply FolViewer.variable_context_covers.
Qed.

Lemma hole_typing (xs : list ivar) (i : nat) (s : hsort) (n : nat) (ts : list (trm L_E))
  (PARAMETERS : incl ws xs)
  (TYPED : typed_arguments xs n ts)
  : inhabited (Typing (schema_context xs) (hole i s n ts) (result_type s)).
Proof.
  assert (ARGS : Forall2 (fun p : name * typ L_E => fun t : trm L_E => inhabited (Typing (schema_context xs) t (snd p))) (schema_context (formal_names ws n)) (map var (SchemaTheory.parameter_vars ws) ++ ts)).
  { unfold formal_names, AxiomSchema.schema_context, FolViewer.variable_context. rewrite map_app.
    apply Forall2_app.
    - assert (INCL : incl (SchemaTheory.parameter_vars ws) xs).
      { intros x IN. apply PARAMETERS. now rewrite <- SchemaTheory.in_parameter_vars. }
      induction (SchemaTheory.parameter_vars ws) as [ | x xs' IH]; [econs | ].
      econs.
      + econs. apply var_typing. apply INCL. now left.
      + apply IH. intros x' IN. apply INCL. now right.
    - generalize 0 as j. induction TYPED as [ | n t ts T TS IH]; intros j; simpl.
      + econs.
      + econs; [now econs | apply IH].
  }
  pose proof (HOPU.context_arguments_spine (schema_context xs) (schema_context (formal_names ws n)) _ (result_type s) ARGS) as [SPINE].
  econs. eapply HOPU.spine_typing_apps; [exact SPINE | ]. econs 4.
Qed.

Section BODY.

Context (slots : list (hsort * nat)).

Section TERMS.

Context (xs : list ivar) (d : nat) (SCOPE : in_scope xs d).

Lemma ctrm_typing (t : htrm L nat nat)
  (WF : htrm_wf slots d t = true)
  : inhabited (Typing (schema_context xs) (ctrm t) trm_type)
with ctrms_typing (n : nat) (ts : htrms L nat nat n)
  (WF : htrms_wf slots d ts = true)
  : typed_arguments xs n (ctrms ts).
Proof.
  - destruct SCOPE as (PARAMETERS & BOUND).
    destruct t as [i | x | c | f ts | i n ts]; simpl in WF.
    + rewrite Nat.ltb_lt in WF. econs. apply var_typing. now apply BOUND.
    + discriminate.
    + econs. econs 4.
    + obtain TYPED with WF by ctrms_typing. obtain [PACK] with TYPED by pack_typing.
      econs. econs 2; [ | exact PACK]. econs 4.
    + rewrite andb_true_iff in WF. destruct WF as (_ & WF).
      apply hole_typing with (s := hIndividual); [exact PARAMETERS | ]. now apply ctrms_typing.
  - destruct ts as [ | n t ts]; [econs | ]. simpl in WF. rewrite andb_true_iff in WF. destruct WF as (WF & WF').
    obtain [T] with WF by ctrm_typing. econs; [exact T | ]. now apply ctrms_typing.
Qed.

End TERMS.

Lemma cfrm_typing (p : hfrm L nat nat)
  : forall xs : list ivar, forall d : nat, in_scope xs d -> hfrm_wf slots d p = true -> inhabited (Typing (schema_context xs) (cfrm d p) frm_type).
Proof.
  induction p as [R ts | i n ts | t t' | p IH | p IH p' IH' | p IH]; intros xs d SCOPE WF; simpl in WF.
  - obtain TYPED with SCOPE WF by ctrms_typing. obtain [PACK] with TYPED by pack_typing.
    econs. econs 2; [ | exact PACK]. econs 4.
  - rewrite andb_true_iff in WF. destruct WF as (_ & WF). obtain TYPED with SCOPE WF by ctrms_typing.
    destruct SCOPE as (PARAMETERS & _). now apply hole_typing with (s := hFormula).
  - rewrite andb_true_iff in WF. destruct WF as (WF & WF').
    obtain [T] with SCOPE WF by ctrm_typing. obtain [T'] with SCOPE WF' by ctrm_typing.
    econs. econs 2; [ | exact T']. econs 2; [ | exact T]. econs 4.
  - obtain [T] with SCOPE WF by IH. econs. now apply FolCanonicalSound.neg_typing.
  - rewrite andb_true_iff in WF. destruct WF as (WF & WF').
    obtain [T] with SCOPE WF by IH. obtain [T'] with SCOPE WF' by IH'.
    econs. now apply FolCanonicalSound.imp_typing.
  - obtain SCOPE' with SCOPE by in_scope_cons.
    obtain [T] with SCOPE' WF by IH. econs. now apply FolCanonicalSound.all_typing.
Qed.

End BODY.

Lemma cbinder_typing (b : hschema L)
  (WF : hschema_wf b = true)
  : inhabited (Typing (schema_context ws) (compile b) frm_type).
Proof.
  unfold compile, hschema_wf in *. destruct (telescope (b nat nat) []) as (slots & p).
  apply cfrm_typing with (slots := slots); [ | exact WF].
  econs; [apply incl_refl | ]. intros i LT. lia.
Qed.

Definition compile_typing (b : hschema L) (WF : hschema_wf b = true) : Typing (schema_context ws) (compile b) frm_type :=
  Typing_retraction _ _ _ (cbinder_typing b WF).

End PARAMETERS.

Definition to_schema (h : checked_schema L) (ws : list ivar) : schema ws :=
  AxiomSchema.mk_schema ws (compile ws h.(source)) (compile_typing ws h.(source) h.(checked)) (fun _ => True).

#[global]
Instance to_schema_automatic_condition (h : checked_schema L) (ws : list ivar)
  : AxiomSchema.automatic_condition ws (to_schema h ws).
Proof.
  apply AxiomSchema.automatic_condition_true. intros sigma. exact I.
Defined.

Definition family (hs : list (checked_schema L)) (ws : list ivar) : ensemble (schema ws) :=
  E.image (fun h => to_schema h ws) (E.fromList hs).

Corollary family_member (hs : list (checked_schema L)) (h : checked_schema L) (ws : list ivar)
  (IN : h \in E.fromList hs)
  : to_schema h ws \in family hs ws.
Proof.
  now apply E.In_image with (x := h).
Qed.

Definition image_term (ws : list ivar) (a : himage L) : trm L_E :=
  match a with
  | hTrmImage xs t => HOPU.embed (FolViewer.encode_trm (InternalSyntax.subst_trm (image_subst ws xs) t))
  | hFrmImage xs p => HOPU.embed (FolViewer.encode_frm (InternalSyntax.subst_frm (image_subst ws xs) p))
  end.

Definition fits (a : himage L) (s : hsort) (n : nat) : bool :=
  match a, s with
  | hTrmImage xs _, hIndividual
  | hFrmImage xs _, hFormula => Nat.eqb (length xs) n && L.nodupb xs
  | _, _ => false
  end.

Definition assign_images (ws : list ivar) : nat -> list (hsort * nat) -> list (himage L) -> option (HOPU.finite_assignment (L := L_H)) :=
  fix go (i : nat) (slots : list (hsort * nat)) (images : list (himage L)) {struct slots} : option (HOPU.finite_assignment (L := L_H)) :=
    match slots, images with
    | [], [] => Some []
    | (s, n) :: slots', a :: images' =>
      if fits a s n then
        fmap (cons (hmeta ws i s n, image_term ws a)) (go (S i) slots' images')
      else
        None
    | _, _ => None
    end.

Definition schema_images (h : checked_schema L) (ws : list ivar) (images : list (himage L)) : option (HOPU.finite_assignment (L := L_H)) :=
  if forallb (fun x => existsb (Nat.eqb x) ws) (images_parameters images) then
    assign_images ws 0 (fst (telescope (h.(source) nat nat) [])) images
  else
    None.

Definition instance_formula (ws : list ivar) (S : schema ws) (theta : HOPU.finite_assignment (L := L_H)) : option (frm L) :=
  match Bool.bool_dec (AxiomSchema.assignment_typedb theta) true with
  | left CHECK => AxiomSchema.instantiate_schema ws S (HOPU.assignment_of_list theta) (HOPU.assignment_of_list_typed theta (AxiomSchema.checked_assignment_typing theta CHECK))
  | right _ => None
  end.

Lemma instance_formula_sound (ws : list ivar) (S : schema ws) (theta : HOPU.finite_assignment (L := L_H)) (p : frm L)
  (CONDITION : S.(AxiomSchema.schema_condition) (HOPU.assignment_of_list theta))
  (RESULT : instance_formula ws S theta = Some p)
  : AxiomSchema.instance_of ws S p.
Proof.
  unfold instance_formula in RESULT. destruct (Bool.bool_dec (AxiomSchema.assignment_typedb theta) true) as [CHECK | NEG]; [ | discriminate].
  eapply AxiomSchema.instantiate_schema_instance; [exact CONDITION | exact RESULT].
Qed.

Definition apply_images (h : checked_schema L) (ws : list ivar) (images : list (himage L)) : option (frm L) := do
  'theta <- schema_images h ws images;
  instance_formula ws (to_schema h ws) theta.

Lemma apply_images_sound (h : checked_schema L) (ws : list ivar) (images : list (himage L)) (p : frm L)
  (RESULT : apply_images h ws images = Some p)
  : AxiomSchema.instance_of ws (to_schema h ws) p.
Proof.
  unfold apply_images in RESULT. destruct (schema_images h ws images) as [theta | ] eqn: ASSIGN; [ | discriminate].
  eapply instance_formula_sound; [exact I | exact RESULT].
Qed.

Lemma apply_images_proves (hs : list (checked_schema L)) (h : checked_schema L) (ws : list ivar) (images : list (himage L)) (p : frm L)
  (IN : h \in E.fromList hs)
  (RESULT : apply_images h ws images = Some p)
  : HilbertFol.proves (FolTheory.ofTheory (SchemaTheory.theory (family hs))) p.
Proof.
  eapply SchemaTheory.proves_instance with (ws := ws) (S := to_schema h ws).
  - now apply family_member.
  - now apply apply_images_sound with (images := images).
Qed.

(** Matching may discard leading premises. Acceptance always checks the
    original schema and returns the whole instance, including those premises. *)
Definition infer_formula (ws : list ivar) (M : trm L_E) : option (Typing (schema_context ws) M frm_type) :=
  match B.decide (Some frm_type = TypeInfer (schema_context ws) M) with
  | left EQ => Some (TypeInfer_eq_Some_elim M (schema_context ws) frm_type EQ)
  | right _ => None
  end.

Definition concludes (p : frm L) : frm L -> bool :=
  fix go (p' : frm L) : bool :=
    if AxiomSchema.formula_alphab p' p then
      true
    else
      match p' with
      | Imp_frm _ p'' => go p''
      | _ => false
      end.

Section SEARCH.

Context (ws : list ivar) (S : schema ws).
Context (p : frm L).
Context (accept : HOPU.finite_assignment (L := L_H) -> bool).

#[local] Abbreviation candidate := (HOPU.finite_assignment (L := L_H) * frm L)%type.

Definition schema_match_at (COVERS : FolViewer.covers (schema_context ws) (fvs_frm p)) (M : trm L_E) : option candidate := do
  'T <- infer_formula ws M;
  let S' := AxiomSchema.mk_schema ws M T (fun _ => True);
  'theta <- AxiomSchema.found_assignment (AxiomSchema.find_candidate ws S' p COVERS);
  if accept theta then do
    'p' <- instance_formula ws S theta;
    if concludes p p' then ret (theta, p') else None
  else
    None.

Definition search_body (check : trm L_E -> option candidate) : trm L_E -> option candidate :=
  fix go (M : trm L_E) : option candidate :=
    match check M with
    | Some result => Some result
    | None =>
      match M with
      | App_trm (App_trm (Con_trm (HOPU.external Implication_symbol)) _) M' => go M'
      | _ => None
      end
    end.

Definition schema_search_with : option candidate := do
  'T <- infer_formula ws (HOPU.embed (FolViewer.encode_frm p));
  search_body (schema_match_at (AxiomSchema.encoded_formula_covers ws p T)) S.(AxiomSchema.schema_body).

Lemma search_body_result (check : trm L_E -> option candidate) (M : trm L_E) (result : candidate)
  (RUN : search_body check M = Some result)
  : exists M', check M' = Some result.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | c]; simpl in RUN.
  - exists (Var_trm x). now destruct (check (Var_trm x)).
  - destruct (check (App_trm M M')) as [result' | ] eqn: CHECK.
    + exists (App_trm M M'). now rewrite CHECK.
    + destruct M as [ | [ | | | [c | X]] M | | ]; try discriminate.
      destruct c; try discriminate. now apply IH'.
  - exists (Lam_trm x A M). now destruct (check (Lam_trm x A M)).
  - exists (Con_trm c). now destruct (check (Con_trm c)).
Qed.

Lemma schema_search_result (theta : HOPU.finite_assignment (L := L_H)) (p' : frm L)
  (RUN : schema_search_with = Some (theta, p'))
  : accept theta = true /\ instance_formula ws S theta = Some p' /\ concludes p p' = true.
Proof.
  unfold schema_search_with in RUN. destruct (infer_formula ws (HOPU.embed (FolViewer.encode_frm p))) as [T | ]; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in RUN. obtain (M & MATCH) with RUN by search_body_result.
  unfold schema_match_at in MATCH. destruct (infer_formula ws M) as [T' | ]; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in MATCH.
  destruct (AxiomSchema.found_assignment (AxiomSchema.find_candidate ws (AxiomSchema.mk_schema ws M T' (fun _ => True)) p (AxiomSchema.encoded_formula_covers ws p T))) as [theta' | ]; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in MATCH. destruct (accept theta') eqn: ACCEPT; [ | discriminate].
  destruct (instance_formula ws S theta') as [p'' | ] eqn: RESULT; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in MATCH. destruct (concludes p p'') eqn: CONCLUSION; [ | discriminate].
  inv MATCH. now splits.
Qed.

End SEARCH.

Definition schema_search (ws : list ivar) (S : schema ws) (p : frm L) : option (HOPU.finite_assignment (L := L_H) * frm L) :=
  schema_search_with ws S p (fun _ => true).

Lemma schema_search_sound (ws : list ivar) (S : schema ws) (p : frm L) (theta : HOPU.finite_assignment (L := L_H)) (p' : frm L)
  (CONDITION : S.(AxiomSchema.schema_condition) (HOPU.assignment_of_list theta))
  (RESULT : schema_search ws S p = Some (theta, p'))
  : AxiomSchema.instance_of ws S p'.
Proof.
  unfold schema_search in RESULT. obtain (_ & INSTANCE & _) with RESULT by schema_search_result.
  eapply instance_formula_sound; [exact CONDITION | exact INSTANCE].
Qed.

Definition schema_search_checked (ws : list ivar) (S : schema ws) (CHECKER : AxiomSchema.condition_checker ws S) (p : frm L) : option (HOPU.finite_assignment (L := L_H) * frm L) :=
  schema_search_with ws S p CHECKER.(AxiomSchema.conditionb).

Lemma schema_search_checked_sound (ws : list ivar) (S : schema ws) (CHECKER : AxiomSchema.condition_checker ws S) (p : frm L) (theta : HOPU.finite_assignment (L := L_H)) (p' : frm L)
  (RESULT : schema_search_checked ws S CHECKER p = Some (theta, p'))
  : AxiomSchema.instance_of ws S p'.
Proof.
  unfold schema_search_checked in RESULT. obtain (ACCEPT & INSTANCE & _) with RESULT by schema_search_result.
  eapply instance_formula_sound; [ | exact INSTANCE].
  unfold instance_formula in INSTANCE. destruct (Bool.bool_dec (AxiomSchema.assignment_typedb theta) true) as [CHECK | NEG]; [ | discriminate].
  rewrite <- CHECKER.(AxiomSchema.conditionb_spec) with (TYPED := AxiomSchema.checked_assignment_typing theta CHECK). exact ACCEPT.
Qed.

(** Project away the assignment before evaluating a closed search in a
    tactic. Reducing its type as part of an equality would also reduce the
    signature, the metavariable contexts and their evidence of uniqueness. *)
Definition schema_consequence (ws : list ivar) (S : schema ws) (CHECKER : AxiomSchema.condition_checker ws S) (p : frm L) : option (frm L) :=
  fmap snd (schema_search_checked ws S CHECKER p).

Lemma schema_consequence_sound (ws : list ivar) (S : schema ws) (CHECKER : AxiomSchema.condition_checker ws S) (p : frm L) (p' : frm L)
  (RESULT : schema_consequence ws S CHECKER p = Some p')
  : AxiomSchema.instance_of ws S p'.
Proof.
  unfold schema_consequence in RESULT. destruct (schema_search_checked ws S CHECKER p) as [(theta, p'') | ] eqn: FOUND; [ | discriminate].
  inv RESULT. eapply schema_search_checked_sound. exact FOUND.
Qed.

End COMPILER.

End FolHoas.

Module FolProofModeEquality.

Import ListNotations.
Import FolHilbert.

Section SUBSTITUTION.

Context {L : language}.

(** Reuse the binder when it is fresh for the images of the free variables.
    At a collision use the very same fresh name as the library substitution. *)
Fixpoint msubst_frm (s : subst L) (p : frm L) {struct p} : frm L :=
  match p with
  | Rel_frm R ts => Rel_frm R (subst_trms s ts)
  | Eqn_frm t t' => Eqn_frm (subst_trm s t) (subst_trm s t')
  | Neg_frm p' => Neg_frm (msubst_frm s p')
  | Imp_frm p' p'' => Imp_frm (msubst_frm s p') (msubst_frm s p'')
  | All_frm y p' =>
    let y' := if frm_is_fresh_in_subst y s p then y else chi_frm s p in
    All_frm y' (msubst_frm (cons_subst y (Var_trm y') s) p')
  end.

Lemma msubst_frm_alpha (s : subst L) (p : frm L)
  : alpha_equiv (msubst_frm s p) (subst_frm s p).
Proof.
  revert s. induction p as [R ts | t t' | p IH | p IH p' IH' | y p IH]; intros s; simpl.
  - reflexivity.
  - reflexivity.
  - apply alpha_Neg_frm. apply IH.
  - apply alpha_Imp_frm; [apply IH | apply IH'].
  - destruct (frm_is_fresh_in_subst y s (All_frm y p)) eqn: FRESH.
    + apply alpha_All_frm with (z := y).
      * rewrite IH. rewrite <- !subst_compose_frm_spec. apply alpha_equiv_eq_intro.
        apply equiv_subst_in_frm_implies_subst_frm_same. intros x FREE. unfold one_subst.
        rewrite <- distr_compose_one with (FRESH := FRESH) (FREE := FREE).
        apply distr_compose_one with (FREE := FREE).
        exact (chi_frm_is_fresh_in_subst (All_frm y p) s).
      * rewrite is_free_in_frm_unfold, Nat.eqb_refl. apply andb_false_r.
      * now rewrite frm_is_fresh_in_subst_iff in FRESH.
    + apply alpha_equiv_All_frm_intro. apply IH.
Qed.

Definition inst1 (x : ivar) (t : trm L) : frm L -> frm L :=
  msubst_frm (one_subst x t).

Corollary inst1_alpha (x : ivar) (t : trm L) (p : frm L)
  : alpha_equiv (inst1 x t p) (subst_frm (one_subst x t) p).
Proof.
  apply msubst_frm_alpha.
Qed.

End SUBSTITUTION.

Section REWRITING.

Context {L : language}.

(** Abstraction takes place under quantifiers. Its hole must avoid the
    bound names as well as the free variables of the goal and equation. *)
Fixpoint _last_binder (p : frm L) : ivar :=
  match p with
  | Rel_frm _ _ => 0
  | Eqn_frm _ _ => 0
  | Neg_frm p' => _last_binder p'
  | Imp_frm p' p'' => max (_last_binder p') (_last_binder p'')
  | All_frm y p' => max y (_last_binder p')
  end.

Definition rewrite_var (p : frm L) (t : trm L) (t' : trm L) : ivar :=
  S (max (_last_binder p) (max (last_ivar_frm p) (max (last_ivar_trm t) (last_ivar_trm t')))).

Section ABSTRACT.

Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.
Context (x : ivar) (t : trm L).

Fixpoint trm_abstract (t' : trm L) : trm L :=
  if Prelude.eqb t t' then
    Var_trm x
  else
    match t' with
    | Fun_trm f ts => Fun_trm f (trms_abstract ts)
    | _ => t'
    end
with trms_abstract {n : nat} (ts : trms L n) : trms L n :=
  match ts with
  | O_trms => O_trms
  | S_trms n t' ts' => S_trms n (trm_abstract t') (trms_abstract ts')
  end.

Fixpoint frm_abstract (p : frm L) : frm L :=
  match p with
  | Rel_frm R ts => Rel_frm R (trms_abstract ts)
  | Eqn_frm t' t'' => Eqn_frm (trm_abstract t') (trm_abstract t'')
  | Neg_frm p' => Neg_frm (frm_abstract p')
  | Imp_frm p' p'' => Imp_frm (frm_abstract p') (frm_abstract p'')
  | All_frm y p' => if is_free_in_trm y t then p else All_frm y (frm_abstract p')
  end.

End ABSTRACT.

(** Enumerate outer occurrences first. Matching may fail at a candidate
    even after unification when the occurrence depends on a binder. *)
Fixpoint _trm_candidates (t : trm L) (ts : list (trm L)) {struct t} : list (trm L) :=
  match t with
  | Fun_trm _ ts' => t :: _trms_candidates ts' ts
  | _ => t :: ts
  end
with _trms_candidates {n : nat} (ts : trms L n) (ts' : list (trm L)) {struct ts} : list (trm L) :=
  match ts with
  | O_trms => ts'
  | S_trms _ t ts'' => _trm_candidates t (_trms_candidates ts'' ts')
  end.

Fixpoint _frm_candidates (p : frm L) (ts : list (trm L)) {struct p} : list (trm L) :=
  match p with
  | Rel_frm _ ts' => _trms_candidates ts' ts
  | Eqn_frm t t' => _trm_candidates t (_trm_candidates t' ts)
  | Neg_frm p' => _frm_candidates p' ts
  | Imp_frm p' p'' => _frm_candidates p' (_frm_candidates p'' ts)
  | All_frm _ p' => _frm_candidates p' ts
  end.

Lemma tac_rewrite (Gamma : ensemble (frm L)) (x : ivar) (t : trm L) (t' : trm L) (A : frm L) (p : frm L) (p' : frm L)
  (EQ : Gamma ⊢ Eqn_frm t t')
  (BEFORE : alpha_equiv p (subst_frm (one_subst x t) A))
  (AFTER : alpha_equiv p' (subst_frm (one_subst x t') A))
  (PROVE : Gamma ⊢ p')
  : Gamma ⊢ p.
Proof.
  eapply proves_alpha_proves with (p := subst_frm (one_subst x t) A).
  - eapply EquationE with (t1 := t').
    + apply proves_symmetry. exact EQ.
    + exact (proves_alpha_proves Gamma p' _ PROVE AFTER).
  - now symmetry.
Qed.

End REWRITING.

Ltac _pm_rewrite_equation H lhs rhs :=
  lazymatch goal with
  | |- ?Gamma ⊢ ?p =>
    let hole := eval vm_compute in (rewrite_var p lhs rhs) in
    let body := eval vm_compute in (frm_abstract hole lhs p) in
    let target := eval vm_compute in (inst1 hole rhs body) in
    let same := eval vm_compute in (AxiomSchema.formula_alphab p target) in
    lazymatch same with
    | false =>
      apply tac_rewrite with (x := hole) (t := lhs) (t' := rhs) (A := body) (p' := target);
      [exact H | FolSolver._fol_alpha | FolSolver._fol_alpha | ]
    | _ => fail "iRewrite: the equation does not change the goal"
    end
  end.

Ltac _pm_rewrite_instance H :=
  let HT := type of H in
  lazymatch HT with
  | ?Gamma ⊢ ?p =>
    let q := eval hnf in p in
    lazymatch q with
    | Eqn_frm ?t ?t' => _pm_rewrite_equation H t t'
    | Imp_frm ?p' ?p'' =>
      let PREMISE := fresh "PREMISE" in
      assert (PREMISE : Gamma ⊢ p');
      [ | let H' := constr:(ImplicationE Gamma p' p'' H PREMISE) in _pm_rewrite_instance H'; clear PREMISE]
    end
  end.

Ltac _pm_rewrite_candidates H ts :=
  lazymatch ts with
  | [] => fail "iRewrite: no matching free occurrence"
  | ?t :: ?ts' =>
    first
      [ let args := FolSolver.fol_match_equation H t in
        let EQ := fresh "EQ" in
        eassert (EQ : _);
        [FolSolver.fol_specialize_list H args ltac:(fun H' => exact H') | _pm_rewrite_instance EQ; clear EQ]
      | _pm_rewrite_candidates H ts'
      ]
  end.

Ltac pm_rewrite H :=
  let HT := type of H in
  lazymatch HT with
  | _ ⊢ ?p =>
    let q := eval hnf in p in
    lazymatch q with
    | All_frm _ _ =>
      lazymatch goal with
      | |- _ ⊢ ?p' =>
        let ts := eval vm_compute in (_frm_candidates p' []) in
        _pm_rewrite_candidates H ts
      end
    | _ => _pm_rewrite_instance H
    end
  end.

Ltac pm_rewrite_rev H :=
  let HT := type of H in
  lazymatch HT with
  | ?Gamma ⊢ ?p =>
    let q := eval hnf in p in
    lazymatch q with
    | Eqn_frm ?t ?t' =>
      let H' := constr:(proves_symmetry Gamma t t' H) in
      _pm_rewrite_equation H' t' t
    | _ => fail "iRewrite <-: specialize the equation first"
    end
  end.

End FolProofModeEquality.

Module FolProofMode.

Import ListNotations.
Import FolHilbert.
Import FolProofModeEquality.
Import DoNotations.

#[local] Open Scope monad_scope.
#[local] Open Scope string_scope.
#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Inductive env (L : language) : Type :=
  | Enil
  | Esnoc (Delta : env L) (h : string) (phi : frm L).

#[global] Arguments Enil {L}.
#[global] Arguments Esnoc {L} (Delta) (h) (phi).

Section ENVIRONMENT.

Context {L : language}.

Definition env_ctx (Gamma : ensemble (frm L)) : env L -> ensemble (frm L) :=
  fix go (Delta : env L) {struct Delta} : ensemble (frm L) :=
    match Delta with
    | Enil => Gamma
    | Esnoc Delta' _ phi => E.insert phi (go Delta')
    end.

Fixpoint env_formulae (Delta : env L) {struct Delta} : list (frm L) :=
  match Delta with
  | Enil => []
  | Esnoc Delta' _ phi => phi :: env_formulae Delta'
  end.

Definition env_lookup (h : string) : env L -> option (frm L) :=
  fix go (Delta : env L) {struct Delta} : option (frm L) :=
    match Delta with
    | Enil => None
    | Esnoc Delta' h' phi => if String.eqb h h' then Some phi else go Delta'
    end.

Definition env_delete (h : string) : env L -> env L :=
  fix go (Delta : env L) {struct Delta} : env L :=
    match Delta with
    | Enil => Enil
    | Esnoc Delta' h' phi => if String.eqb h h' then Delta' else Esnoc (go Delta') h' phi
    end.

Definition envs_entails (Gamma : ensemble (frm L)) (Delta : env L) : frm L -> Prop :=
  proves (env_ctx Gamma Delta).

Fixpoint env_imp (Delta : env L) (phi : frm L) {struct Delta} : frm L :=
  match Delta with
  | Enil => phi
  | Esnoc Delta' _ psi => env_imp Delta' (Imp_frm psi phi)
  end.

Definition env_var_fresh (y : ivar) (Delta : env L) : bool :=
  List.forallb (fun phi => negb (is_free_in_frm y phi)) (env_formulae Delta).

Lemma env_ctx_iff (Gamma : ensemble (frm L)) (Delta : env L) (phi : frm L)
  : phi \in env_ctx Gamma Delta <-> (phi \in Gamma \/ List.In phi (env_formulae Delta)).
Proof.
  induction Delta as [ | Delta IH h psi]; simpl.
  - tauto.
  - rewrite E.in_insert_iff, IH. intuition congruence.
Qed.

Lemma env_lookup_in (Delta : env L) (h : string) (phi : frm L)
  (FOUND : env_lookup h Delta = Some phi)
  : List.In phi (env_formulae Delta).
Proof.
  induction Delta as [ | Delta IH h' psi]; simpl in *; [discriminate | ].
  destruct (String.eqb h h'); [left | right]; auto. congruence.
Qed.

Lemma env_delete_sub (Gamma : ensemble (frm L)) (Delta : env L) (h : string)
  : env_ctx Gamma (env_delete h Delta) \subseteq env_ctx Gamma Delta.
Proof.
  induction Delta as [ | Delta IH h' psi]; simpl.
  - exact (fun _ => fun IN => IN).
  - destruct (String.eqb h h'); intros phi IN; rewrite E.in_insert_iff.
    + now right.
    + destruct IN as [-> | IN]; auto.
Qed.

Lemma env_lookup_restore (Gamma : ensemble (frm L)) (Delta : env L) (h : string) (phi : frm L)
  (FOUND : env_lookup h Delta = Some phi)
  : env_ctx Gamma Delta \subseteq E.insert phi (env_ctx Gamma (env_delete h Delta)).
Proof.
  induction Delta as [ | Delta IH h' psi]; simpl in *; [discriminate | ].
  destruct (String.eqb h h').
  - inv FOUND. exact (fun _ => fun IN => IN).
  - intros phi' IN. rewrite E.in_insert_iff in IN. destruct IN as [-> | IN].
    + right. now left.
    + obtain [-> | IN'] with FOUND IN by IH.
      * now left.
      * right. now right.
Qed.

Corollary envs_entails_mono (Gamma : ensemble (frm L)) (Delta : env L) (Gamma' : ensemble (frm L)) (Delta' : env L) (phi : frm L)
  (SUB : env_ctx Gamma Delta \subseteq env_ctx Gamma' Delta')
  (PROVE : envs_entails Gamma Delta phi)
  : envs_entails Gamma' Delta' phi.
Proof.
  exact (extend_proves _ _ _ SUB PROVE).
Qed.

Lemma envs_entails_iff_imp (Gamma : ensemble (frm L)) (Delta : env L) (phi : frm L)
  : envs_entails Gamma Delta phi <-> Gamma ⊢ env_imp Delta phi.
Proof.
  unfold envs_entails. revert phi. induction Delta as [ | Delta IH h psi]; intros phi; simpl.
  - reflexivity.
  - rewrite <- IH, Deduction_theorem. reflexivity.
Qed.

Lemma env_fresh_iff (Gamma : ensemble (frm L)) (Delta : env L) (y : ivar)
  : is_not_free_in_frms y (env_ctx Gamma Delta) <-> (is_not_free_in_frms y Gamma /\ env_var_fresh y Delta = true).
Proof.
  unfold env_var_fresh. rewrite List.forallb_forall. split.
  - intros FRESH. split.
    + intros phi IN. apply FRESH. rewrite env_ctx_iff. now left.
    + intros phi IN. rewrite Bool.negb_true_iff. apply FRESH. rewrite env_ctx_iff. now right.
  - intros (BASE & LOCAL) phi IN. rewrite env_ctx_iff in IN. destruct IN as [IN | IN].
    + now apply BASE.
    + rewrite <- Bool.negb_true_iff. now apply LOCAL.
Qed.

Lemma satisfies_env_ctx_iff (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (Gamma : ensemble (frm L)) (Delta : env L)
  : satisfies_frms S rho (env_ctx Gamma Delta) <-> (satisfies_frms S rho Gamma /\ List.Forall (satisfies_frm S rho) (env_formulae Delta)).
Proof.
  rewrite List.Forall_forall. split.
  - intros SAT. split; intros phi IN; apply SAT; rewrite env_ctx_iff; auto.
  - intros (BASE & LOCAL) phi IN. rewrite env_ctx_iff in IN. destruct IN as [IN | IN]; auto.
Qed.

End ENVIRONMENT.

Section RULES.

Context {L : language}.
Context (Gamma : ensemble (frm L)) (Delta : env L).

Corollary tac_weaken (phi : frm L)
  (PROVE : Gamma ⊢ phi)
  : envs_entails Gamma Delta phi.
Proof.
  eapply extend_proves; [ | exact PROVE]. intros psi IN. rewrite env_ctx_iff. now left.
Qed.

Corollary tac_base (phi : frm L)
  (IN : phi \in Gamma)
  : envs_entails Gamma Delta phi.
Proof.
  now apply tac_weaken, ByAssumption.
Qed.

Corollary tac_lookup (h : string) (phi : frm L)
  (FOUND : env_lookup h Delta = Some phi)
  : envs_entails Gamma Delta phi.
Proof.
  apply ByAssumption. rewrite env_ctx_iff. right. now apply env_lookup_in with (h := h).
Qed.

Corollary tac_clear (h : string) (phi : frm L)
  (PROVE : envs_entails Gamma (env_delete h Delta) phi)
  : envs_entails Gamma Delta phi.
Proof.
  exact (extend_proves _ _ _ (env_delete_sub Gamma Delta h) PROVE).
Qed.

Lemma tac_revert (h : string) (phi : frm L) (psi : frm L)
  (FOUND : env_lookup h Delta = Some phi)
  (PROVE : envs_entails Gamma (env_delete h Delta) (Imp_frm phi psi))
  : envs_entails Gamma Delta psi.
Proof.
  eapply ImplicationE with (A := phi).
  - exact (tac_clear h _ PROVE).
  - exact (tac_lookup h phi FOUND).
Qed.

Corollary tac_assert (h : string) (phi : frm L) (psi : frm L)
  (PROVE : envs_entails Gamma Delta phi)
  (STEP : envs_entails Gamma (Esnoc Delta h phi) psi)
  : envs_entails Gamma Delta psi.
Proof.
  exact (Cut_property _ _ _ PROVE STEP).
Qed.

Corollary tac_intro_imp (h : string) (phi : frm L) (psi : frm L)
  (PROVE : envs_entails Gamma (Esnoc Delta h phi) psi)
  : envs_entails Gamma Delta (Imp_frm phi psi).
Proof.
  exact (ImplicationI _ _ _ PROVE).
Qed.

Corollary tac_mp (phi : frm L) (psi : frm L)
  (STEP : envs_entails Gamma Delta (Imp_frm phi psi))
  (PROVE : envs_entails Gamma Delta phi)
  : envs_entails Gamma Delta psi.
Proof.
  exact (ImplicationE _ _ _ STEP PROVE).
Qed.

Lemma tac_intro_all_as (x : ivar) (y : ivar) (phi : frm L) (psi : frm L)
  (FRESH : is_not_free_in_frms y (env_ctx Gamma Delta))
  (FREE : is_free_in_frm y (All_frm x phi) = false)
  (ALPHA : alpha_equiv psi (subst_frm (one_subst x (Var_trm y)) phi))
  (PROVE : envs_entails Gamma Delta psi)
  : envs_entails Gamma Delta (All_frm x phi).
Proof.
  apply UniversalI with (y := y); [exact FRESH | exact FREE | ].
  exact (proves_alpha_proves _ _ _ PROVE ALPHA).
Qed.

Lemma tac_destruct_exs (h : string) (h' : string) (x : ivar) (y : ivar) (phi : frm L) (psi : frm L) (phi' : frm L)
  (FOUND : env_lookup h Delta = Some (Exs_frm x phi))
  (FRESH : is_not_free_in_frms y (env_ctx Gamma Delta))
  (FREE : is_free_in_frm y (Exs_frm x phi) = false)
  (FREE' : is_free_in_frm y psi = false)
  (ALPHA : alpha_equiv phi' (subst_frm (one_subst x (Var_trm y)) phi))
  (PROVE : envs_entails Gamma (Esnoc (env_delete h Delta) h' phi') psi)
  : envs_entails Gamma Delta psi.
Proof.
  eapply ExistentialE with (y := y) (x := x) (A := phi); [exact FRESH | exact FREE | exact FREE' | | ].
  - exact (tac_lookup h _ FOUND).
  - rewrite <- Deduction_theorem. rewrite <- ALPHA. apply tac_clear with (h := h).
    exact (ImplicationI _ _ _ PROVE).
Qed.

Lemma tac_destruct_con (h : string) (h' : string) (h'' : string) (phi : frm L) (psi : frm L) (phi' : frm L)
  (FOUND : env_lookup h Delta = Some (Con_frm phi psi))
  (PROVE : envs_entails Gamma (Esnoc (Esnoc (env_delete h Delta) h' phi) h'' psi) phi')
  : envs_entails Gamma Delta phi'.
Proof.
  obtain BOTH with FOUND by tac_lookup.
  apply ImplicationE with (A := psi).
  - apply ImplicationE with (A := phi).
    + apply tac_clear with (h := h). exact (ImplicationI _ _ _ (ImplicationI _ _ _ PROVE)).
    + exact (ConjunctionE1 _ _ _ BOTH).
  - exact (ConjunctionE2 _ _ _ BOTH).
Qed.

Lemma tac_destruct_dis (h : string) (h' : string) (h'' : string) (phi : frm L) (psi : frm L) (phi' : frm L)
  (FOUND : env_lookup h Delta = Some (Dis_frm phi psi))
  (LEFT : envs_entails Gamma (Esnoc (env_delete h Delta) h' phi) phi')
  (RIGHT : envs_entails Gamma (Esnoc (env_delete h Delta) h'' psi) phi')
  : envs_entails Gamma Delta phi'.
Proof.
  eapply DisjunctionE; [exact (tac_lookup h _ FOUND) | | ]; rewrite <- Deduction_theorem; apply tac_clear with (h := h).
  - exact (ImplicationI _ _ _ LEFT).
  - exact (ImplicationI _ _ _ RIGHT).
Qed.

Lemma tac_replace (h : string) (phi : frm L) (psi : frm L)
  (NEW : envs_entails Gamma Delta phi)
  (PROVE : envs_entails Gamma (Esnoc (env_delete h Delta) h phi) psi)
  : envs_entails Gamma Delta psi.
Proof.
  apply tac_mp with (phi := phi); [ | exact NEW].
  apply tac_clear with (h := h). exact (ImplicationI _ _ _ PROVE).
Qed.

End RULES.

Section MODEL.

Context {L : language}.
Context (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse)) (x : ivar) (phi : frm L).

Corollary satisfies_all_intro
  (BODY : forall d : S.(domain_of_discourse), satisfies_frm S (upd_env x d rho) phi)
  : satisfies_frm S rho (All_frm x phi).
Proof.
  exact BODY.
Qed.

Corollary satisfies_all_elim (d : S.(domain_of_discourse))
  (ALL : satisfies_frm S rho (All_frm x phi))
  : satisfies_frm S (upd_env x d rho) phi.
Proof.
  exact (ALL d).
Qed.

Corollary satisfies_exs_intro (d : S.(domain_of_discourse))
  (BODY : satisfies_frm S (upd_env x d rho) phi)
  : satisfies_frm S rho (Exs_frm x phi).
Proof.
  exact (fun NONE => NONE d BODY).
Qed.

End MODEL.

Tactic Notation "mIntro" ident(d) :=
  apply satisfies_all_intro; intros d.

Tactic Notation "mSpecialize" constr(H) "with" constr(d) "as" ident(STEP) :=
  pose proof (satisfies_all_elim _ _ _ _ d H) as STEP.

Tactic Notation "mWitness" constr(value) :=
  apply satisfies_exs_intro with (d := value).

(** Lex just the pattern. No formula or theory is evaluated during parsing. *)
Definition name_char (a : ascii) : bool :=
  let n := nat_of_ascii a in
  ((65 <=? n)%nat && (n <=? 90)%nat || (97 <=? n)%nat && (n <=? 122)%nat)%bool.

Definition name_tail (a : ascii) : bool :=
  let n := nat_of_ascii a in
  (name_char a || (48 <=? n)%nat && (n <=? 57)%nat || Ascii.eqb a "'"%char || Ascii.eqb a "_"%char)%bool.

Definition valid_name (s : string) : bool :=
  match s with
  | EmptyString => false
  | String a s' => name_char a && List.forallb name_tail (list_ascii_of_string s')
  end.

Definition ivar_of_string (s : string) : option ivar :=
  let digit := fun a => let n := nat_of_ascii a in if (n <? 97)%nat then (n - 48)%nat else (n - 87)%nat in
  let good := fun a => let n := nat_of_ascii a in ((48 <=? n)%nat && (n <=? 57)%nat || (97 <=? n)%nat && (n <=? 122)%nat)%bool in
  match s with
  | String a tail =>
    if (name_char a && good a && (String.length tail <=? 2)%nat && List.forallb good (list_ascii_of_string tail))%bool then
      Some (List.fold_left (fun n => fun a' => (26 + 36 * n + digit a')%nat) (list_ascii_of_string tail) (nat_of_ascii a - 97)%nat)
    else
      None
  | EmptyString => None
  end.

Definition finish_word (word : list ascii) (tokens : list string) : list string :=
  if L.null word then tokens else string_of_list_ascii (List.rev word) :: tokens.

Fixpoint lex (s : string) (word : list ascii) (tokens : list string) {struct s} : list string :=
  match s with
  | EmptyString => List.rev (finish_word word tokens)
  | String a s' =>
    if Ascii.eqb a " "%char then
      lex s' [] (finish_word word tokens)
    else if List.existsb (Ascii.eqb a) ["["%char; "]"%char; "|"%char] then
      lex s' [] (String a "" :: finish_word word tokens)
    else
      lex s' (a :: word) tokens
  end.

Fixpoint valid_names (hs : list string) {struct hs} : bool :=
  match hs with
  | [] => true
  | h :: hs' => valid_name h && negb (List.existsb (String.eqb h) hs') && valid_names hs'
  end.

Ltac pm_names s :=
  let hs := eval vm_compute in (lex s [] []) in
  let ok := eval vm_compute in (negb (L.null hs) && valid_names hs)%bool in
  lazymatch ok with
  | true => hs
  | false => fail "expected distinct hypothesis names"
  end.

Ltac pm_var v :=
  let T := type of v in
  lazymatch T with
  | string =>
    let res := eval vm_compute in (ivar_of_string v) in
    lazymatch res with
    | Some ?x => x
    | _ => fail "invalid object variable" v
    end
  | _ => constr:(v : ivar)
  end.

Ltac pm_start :=
  lazymatch goal with
  | |- envs_entails _ _ _ => idtac
  | |- proves ?G ?p => change (envs_entails G Enil p)
  end.

Ltac pm_stop :=
  lazymatch goal with
  | |- envs_entails ?G ?D ?p =>
    let ctx := eval cbv beta iota delta [env_ctx] in (env_ctx G D) in
    change (proves ctx p)
  end.

Ltac pm_lookup D h :=
  lazymatch D with
  | Esnoc ?D' h ?p => p
  | Esnoc ?D' _ _ => pm_lookup D' h
  | Enil => fail "no such hypothesis" h
  end.

Ltac pm_unused D h :=
  lazymatch D with
  | Esnoc _ h _ => fail "duplicate hypothesis" h
  | Esnoc ?D' _ _ => pm_unused D' h
  | Enil => idtac
  end.

Ltac pm_fresh D reserved h :=
  let rec next name :=
    lazymatch constr:((D, reserved)) with
    | context[name] =>
      let name' := eval vm_compute in (String.append name "'") in next name'
    | _ => name
    end in
  next h.

Ltac pm_check D h :=
  let ok := eval vm_compute in (valid_name h) in
  lazymatch ok with
  | true => pm_unused D h
  | _ => fail "invalid name" h
  end.

Ltac pm_delete D h :=
  lazymatch D with
  | Esnoc ?D' h _ => D'
  | Esnoc ?D' ?h' ?p =>
    let D'' := pm_delete D' h in constr:(Esnoc D'' h' p)
  end.

Ltac pm_simpl_env :=
  lazymatch goal with
  | |- context[env_delete ?h ?D] =>
    let D' := pm_delete D h in change (env_delete h D) with D'
  | _ => idtac
  end.

Ltac pm_hyp G D H :=
  let T := type of H in
  lazymatch T with
  | string =>
    let p := pm_lookup D H in
    constr:(tac_lookup G D H p eq_refl)
  | envs_entails G D _ => H
  | proves (env_ctx G D) _ => H
  | proves _ ?p => constr:(tac_weaken G D p H)
  end.

Ltac pm_proof G D H :=
  let pr := pm_hyp G D H in
  let T := type of pr in
  lazymatch T with
  | envs_entails _ _ ?p => constr:(pr : proves (env_ctx G D) p)
  | proves _ _ => pr
  end.

Ltac pm_apply H :=
  first
    [ exact H
    | let T := type of H in
      lazymatch T with
      | proves (env_ctx ?G ?D) ?p =>
        let p' := eval hnf in p in
        lazymatch p' with
        | Imp_frm ?A ?B =>
          let PRE := fresh "PREMISE" in
          assert (PRE : envs_entails G D A);
          [idtac | let step := constr:(ImplicationE (env_ctx G D) A B H PRE) in pm_apply step]
        | Neg_frm ?body =>
          eapply ContradictionI with (A := body);
          [change (envs_entails G D body) | exact H]
        end
      end
    | lazymatch goal with
      | |- envs_entails ?G ?D ?p =>
        change (proves (env_ctx G D) p); FolSolver.fol_apply H;
        lazymatch goal with |- proves _ ?q => change (envs_entails G D q) end
      end
    ].

Ltac pm_intro name :=
  lazymatch goal with
  | |- envs_entails ?G ?D ?p =>
    pm_check D name;
    first
      [ apply tac_intro_imp with (h := name)
      | apply NegationI;
        lazymatch goal with |- proves (E.insert ?q _) _ => change (envs_entails G (Esnoc D name q) Bot_frm) end
      ]
  end.

Tactic Notation "iStartProof" := pm_start.
Tactic Notation "iStopProof" := pm_stop.
Tactic Notation "iIntro" constr(name) := pm_start; pm_intro name.

Tactic Notation "iExact" constr(H) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D _ =>
    let pr := pm_proof G D H in first [exact pr | FolSolver._fol_exact pr]
  end.

Tactic Notation "iApply" constr(H) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D _ =>
    let pr := pm_proof G D H in pm_apply pr
  end.

Tactic Notation "iAssumption" :=
  pm_start;
  match goal with
  | |- context[Esnoc _ ?name _] => iExact name
  | H : proves _ _ |- _ => iExact H
  end.

Tactic Notation "iClear" constr(name) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails _ ?D _ =>
    let p := pm_lookup D name in apply tac_clear with (h := name); pm_simpl_env
  end.

Tactic Notation "iRename" constr(name) "into" constr(h') :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?p =>
    let q := pm_lookup D name in pm_check D h';
    apply tac_revert with (h := name) (phi := q); [reflexivity | pm_simpl_env; pm_intro h']
  end.

Tactic Notation "iRevert" constr(name) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails _ ?D _ =>
    let p := pm_lookup D name in
    apply tac_revert with (h := name) (phi := p); [reflexivity | pm_simpl_env]
  end.

Tactic Notation "iAssert" constr(p) "as" constr(name) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails _ ?D _ =>
    pm_check D name; apply tac_assert with (phi := p) (h := name)
  end.

Tactic Notation "iPoseProof" constr(H) "as" constr(name) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D _ =>
    let pr := pm_proof G D H in
    let T := type of pr in
    lazymatch T with proves _ ?p => iAssert p as name; [exact pr | ] end
  end.

Tactic Notation "iPoseBase" constr(IN) "as" constr(name) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D _ =>
    let pr := constr:(tac_base G D _ IN) in iPoseProof pr as name
  end.

Ltac pm_restore G D :=
  lazymatch goal with |- proves _ ?p => change (envs_entails G D p) end.

Ltac pm_rule rule :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D _ => apply rule; pm_restore G D
  end.

Tactic Notation "iSplit" := pm_rule ConjunctionI.
Tactic Notation "iLeft" := pm_rule DisjunctionI1.
Tactic Notation "iRight" := pm_rule DisjunctionI2.
Tactic Notation "iExFalso" := pm_rule ContradictionE.
Tactic Notation "iReflexivity" := pm_start; apply EquationI.
Tactic Notation "iSymmetry" := pm_rule proves_symmetry.

Tactic Notation "iByContra" constr(name) :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?p =>
    pm_check D name; apply NegationE; change (envs_entails G (Esnoc D name (Neg_frm p)) Bot_frm)
  end.

Module Notations.

Notation "Gamma ';' Delta '⊢ₙ' phi" := (envs_entails Gamma Delta phi) (at level 79, Delta at next level, only printing).

(** Parse literals only in term positions, with the same indices as [%x].
    Keep the numerical display of variables, including unnamed binders. *)
Definition parse_variable (bs : list Byte.byte) : option name :=
  fmap mk_name (ivar_of_string (string_of_list_byte bs)).

Definition print_variable (_ : name) : option (list Byte.byte) :=
  None.

Declare Scope fol_variable_scope.
Delimit Scope fol_variable_scope with fol_var.
Bind Scope fol_variable_scope with trm.
String Notation trm parse_variable print_variable (via name mapping [[Var_trm] => mk_name]) : fol_variable_scope.

End Notations.

Ltac pm_rewrite_using H rewrite_tac :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?p =>
    let pr := pm_proof G D H in
    change (proves (env_ctx G D) p); rewrite_tac pr; pm_restore G D
  end.

Tactic Notation "iRewrite" constr(H) := pm_rewrite_using H pm_rewrite.
Tactic Notation "iRewrite" "<-" constr(H) := pm_rewrite_using H pm_rewrite_rev.

Ltac pm_base :=
  first
    [ assumption
    | lazymatch goal with
      | |- is_not_free_in_frms _ E.empty => intros ? IN; contradiction
      | |- is_not_free_in_frms _ (FolTheory.ofTheory _) => intros ? IN; eapply SchemaTheory.ofTheory_closed; exact IN
      | |- is_not_free_in_frms ?v (E.union ?G ?G') =>
        let H := fresh "FRESH" in let H' := fresh "FRESH" in
        assert (H : is_not_free_in_frms v G) by pm_base;
        assert (H' : is_not_free_in_frms v G') by pm_base;
        intros ? IN; rewrite E.in_union_iff in IN; destruct IN; auto
      end
    ].

Ltac pm_fresh_goal :=
  first
    [ assumption
    | reflexivity
    | rewrite is_free_in_frm_unfold, Nat.eqb_refl, Bool.andb_false_r; reflexivity
    | lazymatch goal with
      | |- ?b = false =>
        let answer := eval vm_compute in b in
        lazymatch answer with true => fail 1 "variable occurs freely" | false => AxiomSchema._schema_compute | _ => idtac end
      end
    ].

Ltac pm_fresh_ctx :=
  first
    [ assumption
    | rewrite env_fresh_iff; split;
      [try pm_base
      | first
        [ reflexivity
        | lazymatch goal with
          | |- ?b = true =>
            let answer := eval vm_compute in b in
            lazymatch answer with false => fail 1 "variable occurs in a local hypothesis" | true => AxiomSchema._schema_compute | _ => idtac end
          end
        ]
      ]
    ].

Ltac pm_instance raw v t p :=
  lazymatch raw with
  | true => constr:(subst_frm (one_subst v t) p)
  | false =>
    let q := eval vm_compute in (inst1 v t p) in q
  end.

Ltac pm_alpha raw v t p :=
  lazymatch raw with
  | true => reflexivity
  | false => first [exact (inst1_alpha v t p) | transitivity (inst1 v t p); [apply alpha_equiv_eq_intro; AxiomSchema._schema_compute | apply inst1_alpha]]
  end.

Ltac pm_forall raw value :=
  pm_start;
  let v := pm_var value in
  lazymatch goal with
  | |- envs_entails ?G ?D (All_frm ?u ?p) =>
    let L := type of p in
    lazymatch L with
    | frm ?lang =>
      let t := constr:(@Var_trm lang v) in
      let q := pm_instance raw u t p in
      apply tac_intro_all_as with (y := v) (psi := q);
      [pm_fresh_ctx | pm_fresh_goal | pm_alpha raw u t p | ]
    end
  end.

Ltac pm_exists_view p :=
  lazymatch p with
  | Exs_frm ?v ?body => constr:((v, body))
  | Neg_frm (All_frm ?v (Neg_frm ?body)) => constr:((v, body))
  end.

Ltac pm_exists raw term :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?p0 =>
    let view := pm_exists_view p0 in
    lazymatch view with
    | (?u, ?body) =>
    let q := pm_instance raw u term body in
    apply ExistentialI with (t := term);
    eapply proves_alpha_proves with (p := q);
    [change (envs_entails G D q) | pm_alpha raw u term body]
    end
  end.

Ltac pm_destruct_exists raw name value name' :=
  pm_start;
  let v := pm_var value in
  lazymatch goal with
  | |- @envs_entails ?lang ?G ?D ?goal =>
    let p := pm_lookup D name in
    let D' := pm_delete D name in
    pm_check D' name';
    let view := pm_exists_view p in
    lazymatch view with
    | (?u, ?body) =>
      let t := constr:(@Var_trm lang v) in
      let q := pm_instance raw u t body in
      apply tac_destruct_exs with (h := name) (h' := name') (x := u) (y := v) (phi := body) (phi' := q);
      [reflexivity | pm_fresh_ctx | first [assumption | unfold Exs_frm; rewrite is_free_in_frm_unfold; pm_fresh_goal] | pm_fresh_goal | pm_alpha raw u t body | pm_simpl_env]
    end
  end.

Ltac pm_specialize raw name t :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?goal =>
    let p := pm_lookup D name in
    let H := pm_proof G D name in
    let D' := pm_delete D name in
    lazymatch eval hnf in p with
    | All_frm ?u ?body =>
      let q := pm_instance raw u t body in
      apply tac_replace with (h := name) (phi := q);
      [eapply proves_alpha_proves; [exact (UniversalE _ u t body H) | symmetry; pm_alpha raw u t body]
      | pm_simpl_env]
    end
  end.

Ltac pm_quantify tactic value :=
  pm_start;
  lazymatch goal with
  | |- envs_entails _ _ ?p =>
    tryif fol_computable p; fol_computable value then tactic false value else tactic true value
  end.

Ltac pm_term lang t :=
  lazymatch type of t with
  | string => let v := pm_var t in constr:(@Var_trm lang v)
  | _ => constr:(t : trm lang)
  end.

Ltac pm_specialize_terms name terms :=
  lazymatch terms with
  | [] => idtac
  | ?t :: ?ts => pm_specialize_terms name t; pm_specialize_terms name ts
  | _ =>
    lazymatch goal with
    | |- @envs_entails ?lang _ ?D _ =>
      let p := pm_lookup D name in
      let term := pm_term lang terms in
      tryif fol_computable term; fol_computable p then pm_specialize false name term else pm_specialize true name term
    end
  end.

Tactic Notation "iForallRaw" constr(value) := pm_forall true value.
Tactic Notation "iForall" constr(value) := pm_quantify pm_forall value.
Tactic Notation "iExistsRaw" constr(t) := pm_exists true t.
Tactic Notation "iExists" constr(t) :=
  pm_start;
  lazymatch goal with
  | |- @envs_entails ?lang _ _ _ =>
    let term := pm_term lang t in pm_quantify pm_exists term
  end.
Tactic Notation "iDestructExistsRaw" constr(name) "as" constr(value) constr(name') := pm_destruct_exists true name value name'.
Tactic Notation "iSpecializeRaw" constr(name) "with" constr(t) := pm_specialize true name t.
Tactic Notation "iSpecialize" constr(name) "with" constr(t) := pm_start; pm_specialize_terms name t.

Ltac pm_schema sch ws :=
  let T := type of sch in
  lazymatch T with
  | FolHoas.checked_schema _ => constr:(FolHoas.to_schema sch ws)
  | @AxiomSchema.schema _ _ _ _ _ => sch
  | _ => constr:(sch ws)
  end.

Ltac pm_member :=
  solve [apply FolHoas.family_member; rewrite E.in_fromList_iff; simpl; tauto | econs | assumption].

Ltac pm_checked_instance parameters schema checker target :=
  eapply SchemaTheory.proves_instance with (ws := parameters) (S := schema);
  [pm_member | apply FolHoas.schema_consequence_sound with (p := target) (CHECKER := checker); AxiomSchema._schema_compute].

Ltac pm_apply_schema sch :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?target =>
    let parameters := eval vm_compute in (SchemaTheory.parameter_vars (fvs_frm target)) in
    let schema := pm_schema sch parameters in
    let checker := constr:(_ : AxiomSchema.condition_checker parameters schema) in
    let result := eval vm_compute in (FolHoas.schema_consequence parameters schema checker target) in
    lazymatch result with
    | Some ?q =>
      let H := fresh "SCHEMA" in
      assert (H : G ⊢ q) by pm_checked_instance parameters schema checker target;
      iApply H; clear H
    | _ => fail "no matching schema instance"
    end
  end.

Tactic Notation "iApplySchema" constr(sch) := pm_apply_schema sch.

Tactic Notation "iPoseSchema" constr(sch) "with" constr(arg_images) "as" constr(name) :=
  pm_start;
  let arg_ws := eval vm_compute in (FolHoas.images_parameters arg_images) in
  let result := eval vm_compute in (FolHoas.apply_images sch arg_ws arg_images) in
  lazymatch result with
  | Some ?q =>
    iAssert q as name;
    [apply tac_weaken; eapply SchemaTheory.proves_instance with (ws := arg_ws) (S := FolHoas.to_schema sch arg_ws);
     [pm_member | apply FolHoas.apply_images_sound with (images := arg_images); AxiomSchema._schema_compute] | ]
  | _ => fail "invalid schema images"
  end.

Tactic Notation "iPoseSchema" constr(sch) "as" constr(name) :=
  lazymatch type of sch with
  | FolHoas.checked_schema ?lang => iPoseSchema sch with (@nil (FolHoas.himage lang)) as name
  end.

Ltac pm_induction value sch :=
  pm_start;
  lazymatch goal with
  | |- envs_entails ?G ?D ?arg_p =>
    let v := pm_var value in
    let valid := eval vm_compute in (is_free_in_frm v arg_p && env_var_fresh v D)%bool in
    lazymatch valid with
    | true =>
      eapply SchemaTheory.close_ivars_elim with (ws := [v]);
      change (envs_entails G D (All_frm v arg_p));
      iApplySchema sch
    | _ => fail "induction requires a free goal variable fresh for local hypotheses"
    end
  end.

Ltac pm_induction_step name :=
  lazymatch goal with
  | |- envs_entails ?G ?D _ =>
    apply for_All_I; [solve [pm_fresh_ctx] | ]; pm_restore G D; pm_intro name
  end.

Tactic Notation "iInduction" constr(value) "using" constr(sch) :=
  pm_induction value sch; [idtac | idtac].

Tactic Notation "iInduction" constr(value) "using" constr(sch) "as" constr(name) :=
  pm_induction value sch; [idtac | pm_induction_step name].

Inductive intro_pattern : Set :=
  | IIdent (h : string)
  | IFresh
  | IDiscard
  | IVar (x : ivar)
  | IContradiction
  | IPair (pat : intro_pattern) (pat' : intro_pattern)
  | IEither (pat : intro_pattern) (pat' : intro_pattern).

Definition one_pattern (tok : string) : option intro_pattern :=
  match tok with
  | "?" => Some IFresh
  | "_" => Some IDiscard
  | String "%"%char s => fmap IVar (ivar_of_string s)
  | _ => if valid_name tok then Some (IIdent tok) else None
  end.

Fixpoint parse_one (fuel : nat) (tokens : list string) {struct fuel} : option (intro_pattern * list string) :=
  match fuel, tokens with
  | O, _ => None
  | _, [] => None
  | S _, "[" :: "]" :: rest => Some (IContradiction, rest)
  | S fuel', "[" :: rest => do
    '(left_pat, rest') <- parse_one fuel' rest;
    let alt := match rest' with "|" :: _ => true | _ => false end;
    '(right_pat, rest'') <- parse_one fuel' (if alt then List.tl rest' else rest');
    match rest'' with
    | "]" :: suffix => ret ((if alt then IEither else IPair) left_pat right_pat, suffix)
    | _ => None
    end
  | S _, tok :: rest => do
    'pat <- one_pattern tok;
    ret (pat, rest)
  end.

Fixpoint parse_many (fuel : nat) (tokens : list string) {struct fuel} : option (list intro_pattern) :=
  match tokens, fuel with
  | [], _ => Some []
  | _, O => None
  | _, S fuel' => do
    '(pat, rest) <- parse_one fuel tokens;
    'pats <- parse_many fuel' rest;
    ret (pat :: pats)
  end.

Definition parse_intro_pattern (s : string) : option (list intro_pattern) :=
  let tokens := lex s [] [] in parse_many (List.length tokens) tokens.

Ltac pm_patterns s :=
  let result := eval vm_compute in (parse_intro_pattern s) in
  lazymatch result with
  | Some (?p :: ?ps) => constr:(p :: ps)
  | _ => fail "invalid introduction pattern" s
  end.

Ltac pm_pattern reserved name pat :=
  lazymatch goal with
  | |- envs_entails ?G ?D ?goal =>
    lazymatch pat with
    | IIdent ?label => first [constr_eq name label | iRename name into label]
    | IFresh => idtac
    | IDiscard => iClear name
    | IContradiction => iExFalso; iExact name
    | IPair (IVar ?v) ?pat' =>
      let label := pm_fresh D reserved "witness" in
      pm_destruct_exists false name v label; pm_pattern reserved label pat'
    | IPair ?pat' ?pat'' =>
      let p := pm_lookup D name in
      let pair :=
        lazymatch p with
        | Iff_frm ?left ?right => constr:((Imp_frm left right, Imp_frm right left))
        | Con_frm ?left ?right => constr:((left, right))
        | Neg_frm (Imp_frm ?left (Neg_frm ?right)) => constr:((left, right))
        end in
      lazymatch pair with
      | (?left, ?right) =>
        let l := pm_fresh D reserved "left" in
        let r := pm_fresh D reserved "right" in
        apply tac_destruct_con with (h := name) (h' := l) (h'' := r) (phi := left) (psi := right);
        [reflexivity | ]; pm_simpl_env; pm_pattern reserved l pat'; pm_pattern reserved r pat''
      end
    | IEither ?pat' ?pat'' =>
      let p := pm_lookup D name in
      let pair :=
        lazymatch p with
        | Dis_frm ?left ?right => constr:((left, right))
        | Neg_frm (Neg_frm (Imp_frm (Neg_frm ?left) (Neg_frm (Neg_frm ?right)))) => constr:((left, right))
        end in
      lazymatch pair with
      | (?left, ?right) =>
        let label := pm_fresh D reserved "case" in
        apply tac_destruct_dis with (h := name) (h' := label) (h'' := label) (phi := left) (psi := right);
        [reflexivity | | ]; pm_simpl_env; [pm_pattern reserved label pat' | pm_pattern reserved label pat'']
      end
    end
  end.

Tactic Notation "iDestruct" constr(name) "as" constr(s) :=
  pm_start;
  let pats := pm_patterns s in
  lazymatch pats with [?pat] => pm_pattern pats name pat end.

Ltac pm_intros pats :=
  lazymatch pats with
  | [] => idtac
  | ?pat :: ?pats' =>
    lazymatch pat with
    | IVar ?v => pm_quantify pm_forall v
    | IIdent ?label => pm_intro label
    | _ =>
      lazymatch goal with
      | |- envs_entails _ ?D _ =>
        let label := pm_fresh D pats "hyp" in pm_intro label; pm_pattern pats label pat
      end
    end;
    pm_intros pats'
  end.

Tactic Notation "iIntros" constr(s) :=
  pm_start; let pats := pm_patterns s in pm_intros pats.

End FolProofMode.
