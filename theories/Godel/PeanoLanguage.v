Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.ArithLanguage.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.FolCoding.
Require Import PnV.Godel.FolSyntaxCoding.
Require Import PnV.Godel.Godel2.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoRecursion.
Require Import PnV.Godel.PeanoSyntaxChecking.
Require Import PnV.Godel.PeanoDerivability.
Require Import PnV.Godel.GodelLanguage.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

(** * Peano arithmetic in an extension of the arithmetic language

    [PA E] has induction for every formula of the extended language.
    [axiomatization] checks exactly its axioms, and [recursive_axiomatization]
    also accepts certified closed arithmetic theorems without changing the
    derivable formulae ([rec_iff]). *)

Module PeanoLanguage.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Corollary trms_codes_cast {L : language} (C : FolCoding.syntax L) (n : nat) (n' : nat) (EQ : n = n') (ts : trms L n)
  : FolCoding.trms_codes C.(FolCoding.code_trm) (FolEmbedding.cast_trms EQ ts) = FolCoding.trms_codes C.(FolCoding.code_trm) ts.
Proof.
  destruct EQ. reflexivity.
Qed.

Section THEORY.

Context {L : language} (E : FolEmbedding.embedding L_arith L).

(** Induction ranges over every formula of the extended language, including
    formulae containing the additional function and relation symbols. *)
Definition Ind_frm (x : ivar) (p : frm L) : frm L :=
  Imp_frm (subst_frm (one_subst x (FolEmbedding.map_trm E Zero)) p) (Imp_frm (All_frm x (Imp_frm p (subst_frm (one_subst x (FolEmbedding.map_trm E (Succ (Var_trm x)))) p))) (All_frm x p)).

Variant axiom (p : frm L) : Prop :=
  | axiom_Q (p' : frm L_arith)
    (IN : In p' Q_frms)
    (EQ : p = FolEmbedding.map_frm E p')
    : axiom p
  | axiom_ind (ws : list ivar) (x : ivar) (p' : frm L)
    (EQ : p = close_ivars (Ind_frm x p') ws)
    : axiom p.

Definition PA : FolTheory.Theory L :=
  fun p : sentence L => axiom (proj1_sig p).

Lemma in_PA (p : frm L)
  : p \in FolTheory.ofTheory PA <-> (axiom p /\ L.null (fvs_frm p) = true).
Proof.
  unfold FolTheory.ofTheory. rewrite E.in_image_iff. split.
  - intros (p' & -> & IN). split; [exact IN | exact (proj2_sig p')].
  - intros [AX CLOSED]. exists (@exist _ _ p CLOSED). split; [reflexivity | exact AX].
Qed.

Lemma extends_Q
  : ArithLanguage.Q E \subseteq PA.
Proof.
  intros p IN. unfold ArithLanguage.Q, FolEmbedding.map_theory in IN.
  rewrite E.in_image_iff in IN. destruct IN as (p' & -> & IN).
  eapply axiom_Q; [exact IN | reflexivity].
Qed.

Lemma map_Ind_frm (x : ivar) (p : frm L_arith)
  : FolEmbedding.map_frm E (PeanoArith1.Ind_frm x p) = Ind_frm x (FolEmbedding.map_frm E p).
Proof.
  unfold PeanoArith1.Ind_frm, Ind_frm. simpl FolEmbedding.map_frm.
  now rewrite !FolEmbedding.map_one_subst_frm.
Qed.

Corollary map_closure (ws : list ivar) (p : frm L_arith)
  : FolEmbedding.map_frm E (closure ws p) = close_ivars (FolEmbedding.map_frm E p) ws.
Proof.
  induction ws as [ | x ws IH]; simpl; [reflexivity | ]. now rewrite IH.
Qed.

Lemma arithmetic_axiom (p : frm L_arith)
  (IN : p \in FolTheory.ofTheory PA_rec)
  : FolEmbedding.map_frm E p \in FolTheory.ofTheory PA.
Proof.
  rewrite in_ofTheory_PA_rec_iff in IN. destruct IN as [AX CLOSED].
  rewrite in_PA, FolEmbedding.map_fvs_frm. split; [ | exact CLOSED].
  destruct AX as [IN | ws x p' ->].
  - eapply axiom_Q; [exact IN | reflexivity].
  - rewrite map_closure, map_Ind_frm. eapply axiom_ind. reflexivity.
Qed.

Lemma arithmetic_proves (p : frm L_arith)
  (PROVE : FolTheory.ofTheory PA_rec ⊢ p)
  : FolTheory.ofTheory PA ⊢ FolEmbedding.map_frm E p.
Proof.
  eapply extend_proves with (Gamma := E.image (FolEmbedding.map_frm E) (FolTheory.ofTheory PA_rec)).
  - intros p' IN. rewrite E.in_image_iff in IN. destruct IN as (p'' & -> & IN).
    eapply arithmetic_axiom. exact IN.
  - eapply FolEmbedding.map_proves. exact PROVE.
Qed.

Lemma induction_axiom (x : ivar) (p : frm L)
  : FolTheory.ofTheory PA ⊢ Ind_frm x p.
Proof.
  eapply open_closed_frm. eapply ByAssumption. rewrite in_PA. split.
  - eapply axiom_ind. reflexivity.
  - eapply closed_frm_is_sentence.
Qed.

Lemma induction_rule (Gamma : ensemble (frm L)) (x : ivar) (p : frm L)
  (EXTENDS : FolTheory.ofTheory PA \subseteq Gamma)
  (FRESH : is_not_free_in_frms x Gamma)
  (BASE : Gamma ⊢ subst_frm (one_subst x (FolEmbedding.map_trm E Zero)) p)
  (STEP : E.insert p Gamma ⊢ subst_frm (one_subst x (FolEmbedding.map_trm E (Succ (Var_trm x)))) p)
  : Gamma ⊢ All_frm x p.
Proof.
  eapply ImplicationE with (A := All_frm x (Imp_frm p (subst_frm (one_subst x (FolEmbedding.map_trm E (Succ (Var_trm x)))) p))).
  - eapply ImplicationE; [ | exact BASE]. eapply extend_proves; [exact EXTENDS | eapply induction_axiom].
  - eapply for_All_I; [exact FRESH | ]. eapply ImplicationI. exact STEP.
Qed.

End THEORY.

#[global] Arguments Ind_frm {L} (E) (x) (p).
#[global] Arguments axiom {L} (E) (p).
#[global] Arguments PA {L} (E).

Section CODING.

Context {L : language} (E : FolEmbedding.embedding L_arith L) (s : FolSyntaxCoding.signature L).

#[local] Abbreviation C := (FolSyntaxCoding.syntax s).

#[local] Hint Resolve isPR1_node1 isPR2_node2 isPR1_tag_of isPR2_child isPR1_arity_of : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_])) => simple eapply isPR1_compose with (f := fun a => node tag [a]) : pr.

Corollary quote_closure (ws : list ivar) (p : frm L)
  : FolSyntaxCoding.quote_frm s (close_ivars p ws) = closure ws (FolSyntaxCoding.quote_frm s p).
Proof.
  induction ws as [ | x ws IH]; simpl; [reflexivity | ]. now rewrite IH.
Qed.

Lemma closure_sound (k : nat) (p : frm L) (p' : frm L)
  (PREFIX : all_prefix k (C.(FolCoding.code_frm) p) = true)
  (STRIP : strip k (C.(FolCoding.code_frm) p) = C.(FolCoding.code_frm) p')
  : exists ws : list ivar, length ws = k /\ p = close_ivars p' ws.
Proof.
  obtain (ws & LEN & EQ) with PREFIX STRIP by PeanoArith1.closure_sound.
  exists ws. split; [exact LEN | ]. eapply FolSyntaxCoding.quote_frm_inj.
  rewrite quote_closure. exact EQ.
Qed.

Lemma closure_complete (ws : list ivar) (p : frm L)
  : all_prefix (length ws) (C.(FolCoding.code_frm) (close_ivars p ws)) = true /\ strip (length ws) (C.(FolCoding.code_frm) (close_ivars p ws)) = C.(FolCoding.code_frm) p.
Proof.
  change (all_prefix (length ws) (code_frm (FolSyntaxCoding.quote_frm s (close_ivars p ws))) = true /\ strip (length ws) (code_frm (FolSyntaxCoding.quote_frm s (close_ivars p ws))) = code_frm (FolSyntaxCoding.quote_frm s p)).
  rewrite quote_closure. eapply PeanoArith1.closure_complete.
Qed.

Corollary code_fvs_frm (p : frm L)
  : code_fvs (C.(FolCoding.code_frm) p) = encode_list id (fvs_frm p).
Proof.
  unfold FolCoding.code_frm, FolSyntaxCoding.syntax, FolSyntaxCoding.code_frm.
  now rewrite Arith2.code_fvs_frm, FolSyntaxCoding.quote_frm_fvs.
Qed.

Definition zero_code : nat :=
  C.(FolCoding.code_trm) (FolEmbedding.map_trm E Zero).

Definition succ_var_code (x : nat) : nat :=
  C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Succ_sym)) (lcode_cons (node 0 [x]) 0).

Lemma succ_var_code_spec (x : ivar)
  : succ_var_code x = C.(FolCoding.code_trm) (FolEmbedding.map_trm E (Succ (Var_trm x))).
Proof.
  unfold succ_var_code, Succ. simpl FolEmbedding.map_trm.
  rewrite FolCoding.code_trm_Fun, trms_codes_cast. reflexivity.
Qed.

Corollary succ_var_code_isPR
  : isPR1 succ_var_code.
Proof.
  unfold isPR1, succ_var_code. eapply isPR2_compose; [eapply FolCoding.mk_fun_isPR | | ]; auto 30 with pr.
Defined.

Corollary ind_code_spec (x : ivar) (p : frm L)
  : ind_code x (C.(FolCoding.code_frm) p) (C.(FolCoding.code_frm) (subst_frm (one_subst x (FolEmbedding.map_trm E Zero)) p)) (C.(FolCoding.code_frm) (subst_frm (one_subst x (FolEmbedding.map_trm E (Succ (Var_trm x)))) p)) = C.(FolCoding.code_frm) (Ind_frm E x p).
Proof.
  reflexivity.
Qed.

(** The witness stores the closure length, body, variable, both substitution
    results, and their finite substitution certificates. *)
Definition ind_check (w : nat) (c : nat) : bool :=
  C.(FolCoding.is_frm_code) c && (code_fvs c =? 0) && all_prefix (lcode_nth w 0) c && C.(FolCoding.is_frm_code) (lcode_nth w 1) && (strip (lcode_nth w 0) c =? ind_code (lcode_nth w 2) (lcode_nth w 1) (lcode_nth w 3) (lcode_nth w 4)) && C.(FolCoding.subst_check) (lcode_nth w 2) zero_code (lcode_nth w 1) (lcode_nth w 3) (lcode_nth w 5) && C.(FolCoding.subst_check) (lcode_nth w 2) (succ_var_code (lcode_nth w 2)) (lcode_nth w 1) (lcode_nth w 4) (lcode_nth w 6).

#[local] Hint Resolve FolCoding.is_frm_code_isPR FolCoding.subst_check_isPR succ_var_code_isPR isPR2_strip isPR2_all_prefix isPR4_ind_code isPR1_code_fvs : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (FolCoding.is_frm_code _ _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (C.(FolCoding.is_frm_code) c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (FolCoding.subst_check _ _ _ _ _ _))) => simple eapply isPR5_compose with (f := fun x => fun ct => fun cp => fun cr => fun tr => Nat.b2n (C.(FolCoding.subst_check) x ct cp cr tr)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (all_prefix _ _))) => simple eapply isPR2_compose with (f := fun k => fun c => Nat.b2n (all_prefix k c)) : pr.

Section PRIMITIVE_RECURSION.

#[local] Opaque FolSyntaxCoding.syntax.

Corollary ind_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (ind_check w c)).
Proof.
  unfold isPR2, ind_check. auto 60 with pr.
Defined.

End PRIMITIVE_RECURSION.

Lemma ind_check_sound (w : nat) (c : nat)
  (CHECK : ind_check w c = true)
  : exists p : frm L, C.(FolCoding.code_frm) p = c /\ p \in FolTheory.ofTheory (PA E).
Proof.
  unfold ind_check in CHECK. repeat rewrite andb_true_iff in CHECK.
  destruct CHECK as [[[[[[FRM FVS] PREFIX] FRM'] STRIP] CHECK0] CHECK1].
  rewrite FolCoding.is_frm_code_spec in FRM, FRM'.
  destruct FRM as [p <-]. destruct FRM' as [p' EQ]. rewrite <- EQ in STRIP, CHECK0, CHECK1.
  rewrite Nat.eqb_eq in FVS, STRIP. rewrite code_fvs_frm in FVS.
  obtain FVS' with FVS by encode_list_nil_inv.
  unfold zero_code in CHECK0. rewrite succ_var_code_spec in CHECK1.
  obtain EQ0 with CHECK0 by FolCoding.subst_check_sound.
  obtain EQ1 with CHECK1 by FolCoding.subst_check_sound.
  rewrite EQ0, EQ1, ind_code_spec in STRIP.
  obtain (ws & LEN & EQ') with PREFIX STRIP by closure_sound.
  exists p. split; [reflexivity | ]. rewrite in_PA. split.
  - eapply axiom_ind. exact EQ'.
  - rewrite L.null_spec. exact FVS'.
Qed.

Definition ind_witness (ws : list ivar) (x : ivar) (p : frm L) : nat :=
  encode_list id [length ws; C.(FolCoding.code_frm) p; x; C.(FolCoding.code_frm) (subst_frm (one_subst x (FolEmbedding.map_trm E Zero)) p); C.(FolCoding.code_frm) (subst_frm (one_subst x (FolEmbedding.map_trm E (Succ (Var_trm x)))) p); FolSyntaxCoding.single_subst_trace s x (FolEmbedding.map_trm E Zero) p; FolSyntaxCoding.single_subst_trace s x (FolEmbedding.map_trm E (Succ (Var_trm x))) p].

Lemma ind_witness_check (ws : list ivar) (x : ivar) (p : frm L)
  (CLOSED : L.null (fvs_frm (close_ivars (Ind_frm E x p) ws)) = true)
  : ind_check (ind_witness ws x p) (C.(FolCoding.code_frm) (close_ivars (Ind_frm E x p) ws)) = true.
Proof.
  unfold ind_check, ind_witness. repeat rewrite lcode_nth_encode. simpl nth.
  pose proof (closure_complete ws (Ind_frm E x p)) as [PREFIX STRIP].
  repeat rewrite andb_true_iff. splits.
  - eapply FolCoding.is_frm_code_complete.
  - rewrite Nat.eqb_eq, code_fvs_frm. rewrite L.null_spec in CLOSED. now rewrite CLOSED.
  - exact PREFIX.
  - eapply FolCoding.is_frm_code_complete.
  - rewrite Nat.eqb_eq, STRIP, ind_code_spec. reflexivity.
  - apply FolSyntaxCoding.single_subst_trace_check.
  - rewrite succ_var_code_spec. apply FolSyntaxCoding.single_subst_trace_check.
Qed.

Corollary ind_check_complete (ws : list ivar) (x : ivar) (p : frm L)
  (CLOSED : L.null (fvs_frm (close_ivars (Ind_frm E x p) ws)) = true)
  : exists w : nat, ind_check w (C.(FolCoding.code_frm) (close_ivars (Ind_frm E x p) ws)) = true.
Proof.
  exists (ind_witness ws x p). now apply ind_witness_check.
Qed.

Definition Q_codes : nat :=
  encode_list id (map (fun p : frm L_arith => C.(FolCoding.code_frm) (FolEmbedding.map_frm E p)) Q_frms).

Definition ax_check (w : nat) (c : nat) : bool :=
  lcode_memb c Q_codes || ind_check w c.

Corollary ax_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (ax_check w c)).
Proof.
  unfold isPR2, ax_check. eapply isPR_orb; [auto 30 with pr | exact ind_check_isPR].
Defined.

Lemma ax_check_spec (c : nat)
  : (exists w : nat, ax_check w c = true) <-> (exists p : frm L, C.(FolCoding.code_frm) p = c /\ p \in FolTheory.ofTheory (PA E)).
Proof.
  unfold ax_check. split.
  - intros [w CHECK]. rewrite orb_true_iff in CHECK. destruct CHECK as [CHECK | CHECK].
    + unfold Q_codes in CHECK. rewrite lcode_memb_encode in CHECK. rewrite in_map_iff in CHECK.
      destruct CHECK as (p & <- & IN). exists (FolEmbedding.map_frm E p). split; [reflexivity | ].
      rewrite in_PA, FolEmbedding.map_fvs_frm. split.
      * eapply axiom_Q; [exact IN | reflexivity].
      * eapply Q_frms_closed. exact IN.
    + eapply ind_check_sound. exact CHECK.
  - intros (p & <- & IN). rewrite in_PA in IN. destruct IN as [AX CLOSED].
    destruct AX as [p' IN -> | ws x p' ->].
    + exists 0. rewrite orb_true_iff. left. unfold Q_codes.
      rewrite lcode_memb_encode, in_map_iff. now exists p'.
    + obtain [w CHECK] with CLOSED by ind_check_complete. exists w. rewrite orb_true_iff. now right.
Qed.

Definition axiomatization : FolCoding.axiomatization C (PA E) :=
  {|
    FolCoding.ax_check := ax_check;
    FolCoding.ax_check_isPR := ax_check_isPR;
    FolCoding.ax_check_spec := ax_check_spec
  |}.

End CODING.

#[global] Arguments axiomatization {L} (E) (s).

Section ARITHMETIC_CODING.

Context {L : language} (E : FolEmbedding.embedding L_arith L) (C : FolCoding.syntax L).

Definition arithmetic_body (c : nat) (h : nat) : nat :=
  let c' := hist_get h c (child c 0) in
  let c'' := hist_get h c (child c 1) in
  if tag_of c =? 0 then
    node 0 [child c 0]
  else if tag_of c =? 1 then
    C.(FolCoding.code_trm) (FolEmbedding.map_trm E Zero)
  else if tag_of c =? 2 then
    C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Succ_sym)) (lcode_cons c' 0)
  else if tag_of c =? 3 then
    C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Plus_sym)) (lcode_cons c' (lcode_cons c'' 0))
  else if tag_of c =? 4 then
    C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Mult_sym)) (lcode_cons c' (lcode_cons c'' 0))
  else if tag_of c =? 5 then
    C.(FolCoding.mk_rel) (C.(FolCoding.code_relation) (E.(FolEmbedding.relation_map) Lt_sym)) (lcode_cons c' (lcode_cons c'' 0))
  else if tag_of c =? 6 then
    C.(FolCoding.mk_eq) c' c''
  else if tag_of c =? 7 then
    node 7 [c']
  else if tag_of c =? 8 then
    node 8 [c'; c'']
  else
    node 9 [child c 0; c''].

Definition arithmetic_code (c : nat) : nat :=
  cov_rec (n := 0) (fun c => fun h => fun _ => arithmetic_body c h) c VNil.

#[local] Hint Resolve isPR1_node1 isPR2_node2 isPR1_tag_of isPR2_child isPR3_hist_get FolCoding.mk_fun_isPR FolCoding.mk_rel_isPR FolCoding.mk_eq_isPR : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_])) => simple eapply isPR1_compose with (f := fun a => node tag [a]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_; _])) => simple eapply isPR2_compose with (f := fun a => fun b => node tag [a; b]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => FolCoding.mk_fun ?C _ _)) => simple eapply isPR2_compose with (f := FolCoding.mk_fun C) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => FolCoding.mk_rel ?C _ _)) => simple eapply isPR2_compose with (f := FolCoding.mk_rel C) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => FolCoding.mk_eq ?C _ _)) => simple eapply isPR2_compose with (f := FolCoding.mk_eq C) : pr.

Corollary arithmetic_body_isPR
  : isPR2 arithmetic_body.
Proof.
  unfold isPR2, arithmetic_body. auto 60 with pr.
Defined.

Corollary arithmetic_code_isPR
  : isPR1 arithmetic_code.
Proof.
  unfold arithmetic_code. eapply isPR1_cov_rec0. exact arithmetic_body_isPR.
Defined.

Lemma arithmetic_code_eq (c : nat)
  (POS : 0 < c)
  : arithmetic_code c = if tag_of c =? 0 then node 0 [child c 0] else if tag_of c =? 1 then C.(FolCoding.code_trm) (FolEmbedding.map_trm E Zero) else if tag_of c =? 2 then C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Succ_sym)) (lcode_cons (arithmetic_code (child c 0)) 0) else if tag_of c =? 3 then C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Plus_sym)) (lcode_cons (arithmetic_code (child c 0)) (lcode_cons (arithmetic_code (child c 1)) 0)) else if tag_of c =? 4 then C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Mult_sym)) (lcode_cons (arithmetic_code (child c 0)) (lcode_cons (arithmetic_code (child c 1)) 0)) else if tag_of c =? 5 then C.(FolCoding.mk_rel) (C.(FolCoding.code_relation) (E.(FolEmbedding.relation_map) Lt_sym)) (lcode_cons (arithmetic_code (child c 0)) (lcode_cons (arithmetic_code (child c 1)) 0)) else if tag_of c =? 6 then C.(FolCoding.mk_eq) (arithmetic_code (child c 0)) (arithmetic_code (child c 1)) else if tag_of c =? 7 then node 7 [arithmetic_code (child c 0)] else if tag_of c =? 8 then node 8 [arithmetic_code (child c 0); arithmetic_code (child c 1)] else node 9 [child c 0; arithmetic_code (child c 1)].
Proof.
  unfold arithmetic_code at 1. unfold cov_rec. cbv beta. unfold arithmetic_body.
  rewrite !hist_get_child by exact POS. reflexivity.
Qed.

Lemma arithmetic_code_trm (t : trm L_arith)
  : arithmetic_code (Arith2.code_trm t) = C.(FolCoding.code_trm) (FolEmbedding.map_trm E t).
Proof.
  assert (SPEC : forall c : nat, forall t : trm L_arith, Arith2.code_trm t = c -> arithmetic_code c = C.(FolCoding.code_trm) (FolEmbedding.map_trm E t)).
  { intros c. induction (lt_wf c) as [c _ IH]. intros t' <-. destruct t' as [x | f ts | c].
    - change (arithmetic_code (node 0 [x]) = C.(FolCoding.code_trm) (Var_trm x)).
      rewrite arithmetic_code_eq by eapply node_pos.
      rewrite tag_of_node, child_node. simpl nth. simpl Nat.eqb.
      symmetry. eapply FolCoding.code_trm_Var.
    - destruct f.
      + pose proof (trms1_inv ts) as [t' ->].
        assert (EQ : arithmetic_code (Arith2.code_trm t') = C.(FolCoding.code_trm) (FolEmbedding.map_trm E t')).
        { eapply IH; [eapply node_child1 | reflexivity]. }
        cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
        rewrite arithmetic_code_eq by eapply node_pos.
        rewrite tag_of_node, child_node. simpl nth. simpl Nat.eqb.
        rewrite EQ. simpl FolEmbedding.map_trm. rewrite FolCoding.code_trm_Fun, trms_codes_cast. reflexivity.
      + pose proof (trms2_inv ts) as (t' & t'' & ->).
        assert (EQ : arithmetic_code (Arith2.code_trm t') = C.(FolCoding.code_trm) (FolEmbedding.map_trm E t')).
        { eapply IH; [eapply node_child2a | reflexivity]. }
        assert (EQ' : arithmetic_code (Arith2.code_trm t'') = C.(FolCoding.code_trm) (FolEmbedding.map_trm E t'')).
        { eapply IH; [eapply node_child2b | reflexivity]. }
        cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
        rewrite arithmetic_code_eq by eapply node_pos.
        rewrite tag_of_node, !child_node. simpl nth. simpl Nat.eqb.
        rewrite EQ, EQ'. simpl FolEmbedding.map_trm. rewrite FolCoding.code_trm_Fun, trms_codes_cast. reflexivity.
      + pose proof (trms2_inv ts) as (t' & t'' & ->).
        assert (EQ : arithmetic_code (Arith2.code_trm t') = C.(FolCoding.code_trm) (FolEmbedding.map_trm E t')).
        { eapply IH; [eapply node_child2a | reflexivity]. }
        assert (EQ' : arithmetic_code (Arith2.code_trm t'') = C.(FolCoding.code_trm) (FolEmbedding.map_trm E t'')).
        { eapply IH; [eapply node_child2b | reflexivity]. }
        cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
        rewrite arithmetic_code_eq by eapply node_pos.
        rewrite tag_of_node, !child_node. simpl nth. simpl Nat.eqb.
        rewrite EQ, EQ'. simpl FolEmbedding.map_trm. rewrite FolCoding.code_trm_Fun, trms_codes_cast. reflexivity.
    - destruct c. cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
      rewrite arithmetic_code_eq by eapply node_pos. rewrite tag_of_node. reflexivity.
  }
  eapply SPEC. reflexivity.
Qed.

Lemma arithmetic_code_frm (p : frm L_arith)
  : arithmetic_code (Arith2.code_frm p) = C.(FolCoding.code_frm) (FolEmbedding.map_frm E p).
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH].
  - destruct R. pose proof (trms2_inv ts) as (t & t' & ->).
    cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
    rewrite arithmetic_code_eq by eapply node_pos.
    rewrite tag_of_node, !child_node. simpl nth. simpl Nat.eqb.
    rewrite !arithmetic_code_trm. simpl FolEmbedding.map_frm.
    rewrite FolCoding.code_frm_Rel, trms_codes_cast. reflexivity.
  - cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
    rewrite arithmetic_code_eq by eapply node_pos.
    rewrite tag_of_node, !child_node. simpl nth. simpl Nat.eqb.
    rewrite !arithmetic_code_trm. symmetry. eapply FolCoding.code_frm_Eqn.
  - cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
    rewrite arithmetic_code_eq by eapply node_pos.
    rewrite tag_of_node, child_node. simpl nth. simpl Nat.eqb.
    rewrite IH. symmetry. eapply FolCoding.code_frm_Neg.
  - cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
    rewrite arithmetic_code_eq by eapply node_pos.
    rewrite tag_of_node, !child_node. simpl nth. simpl Nat.eqb.
    rewrite IH, IH'. symmetry. eapply FolCoding.code_frm_Imp.
  - cbn [Arith2.code_trm Arith2.code_trms Arith2.code_frm fun_tag].
    rewrite arithmetic_code_eq by eapply node_pos.
    rewrite tag_of_node, !child_node. simpl nth. simpl Nat.eqb.
    rewrite IH. symmetry. eapply FolCoding.code_frm_All.
Qed.

End ARITHMETIC_CODING.

#[global] Arguments arithmetic_code {L} (E) (C) (c).

Section RECURSIVE_PRESENTATION.

Context {L : language} (E : FolEmbedding.embedding L_arith L) (s : FolSyntaxCoding.signature L).

#[local] Abbreviation C := (FolSyntaxCoding.syntax s).
#[local] Opaque PA_axiomatization.

(** A conservative recursive presentation also accepts certificates for closed
    arithmetic PA theorems. This provides a checked bridge from the existing
    arithmetic proof compiler; the full-language Hilbert checker is unchanged. *)
Variant rec_axiom (p : frm L) : Prop :=
  | rec_axiom_raw
    (AX : axiom E p)
    : rec_axiom p
  | rec_axiom_arithmetic (p' : frm L_arith)
    (CLOSED : L.null (fvs_frm p') = true)
    (PROVE : FolTheory.ofTheory PeanoArith1.PA_rec ⊢ p')
    (EQ : p = FolEmbedding.map_frm E p')
    : rec_axiom p.

Definition PA_rec : FolTheory.Theory L :=
  fun p : sentence L => rec_axiom (proj1_sig p).

Lemma in_PA_rec (p : frm L)
  : p \in FolTheory.ofTheory PA_rec <-> (rec_axiom p /\ L.null (fvs_frm p) = true).
Proof.
  unfold FolTheory.ofTheory. rewrite E.in_image_iff. split.
  - intros (p' & -> & IN). split; [exact IN | exact (proj2_sig p')].
  - intros [AX CLOSED]. exists (@exist _ _ p CLOSED). split; [reflexivity | exact AX].
Qed.

Corollary PA_subset_rec
  : PA E \subseteq PA_rec.
Proof.
  intros p IN. now eapply rec_axiom_raw.
Qed.

Lemma rec_iff (p : frm L)
  : FolTheory.ofTheory PA_rec ⊢ p <-> FolTheory.ofTheory (PA E) ⊢ p.
Proof.
  split.
  - intros PROVE. eapply proves_cut_all; [ | exact PROVE]. intros p' IN.
    rewrite in_PA_rec in IN. destruct IN as [AX CLOSED]. destruct AX as [AX | p'' CLOSED' PROVE' ->].
    + eapply ByAssumption. rewrite in_PA. now split.
    + eapply arithmetic_proves. exact PROVE'.
  - intros PROVE. eapply extend_proves; [ | exact PROVE].
    intros p' IN. rewrite in_PA in IN. rewrite in_PA_rec.
    destruct IN as [AX CLOSED]. split; [now eapply rec_axiom_raw | exact CLOSED].
Qed.

Definition arithmetic_check (w : nat) (c : nat) : bool :=
  Arith2.prf_check (Arith2.ax_check PA_axiomatization) (child w 0) (child w 1) && Arith2.is_frm_code (child w 1) && (code_fvs (child w 1) =? 0) && (c =? arithmetic_code E C (child w 1)).

Definition rec_check (w : nat) (c : nat) : bool :=
  if tag_of w =? 0 then ax_check E s (child w 0) c else arithmetic_check w c.

#[local] Hint Resolve isPR1_tag_of isPR2_child isPR1_code_fvs isPR1_is_frm_code arithmetic_code_isPR : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (Arith2.is_frm_code _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (Arith2.is_frm_code c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => arithmetic_code _ _ _)) => simple eapply isPR1_compose with (f := arithmetic_code E C) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (Arith2.prf_check _ _ _))) => simple eapply isPR2_compose with (f := fun q => fun c => Nat.b2n (Arith2.prf_check (Arith2.ax_check PA_axiomatization) q c)) : pr.
#[local] Hint Resolve isPR2_prf_check Arith2.ax_check_isPR : pr.

Corollary arithmetic_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (arithmetic_check w c)).
Proof.
  unfold isPR2, arithmetic_check. auto 60 with pr.
Defined.

Corollary rec_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (rec_check w c)).
Proof.
  unfold isPR2, rec_check.
  eapply isPR_ext with (f := fun v => if tag_of (v !! FZ) =? 0 then Nat.b2n (ax_check E s (child (v !! FZ) 0) (v !! FS FZ)) else Nat.b2n (arithmetic_check (v !! FZ) (v !! FS FZ))).
  - eapply isPR_if; [auto 30 with pr | | exact arithmetic_check_isPR].
    eapply isPR2_compose with (f := fun w => fun c => Nat.b2n (ax_check E s w c)); [exact (ax_check_isPR E s) | | ]; auto 30 with pr.
  - intros v. destruct (tag_of (v !! FZ) =? 0); reflexivity.
Defined.

#[local] Opaque Arith2.prf_check Arith2.is_frm_code arithmetic_code.

Lemma arithmetic_check_sound (w : nat) (c : nat)
  (CHECK : arithmetic_check w c = true)
  : exists p : frm L, C.(FolCoding.code_frm) p = c /\ p \in FolTheory.ofTheory PA_rec.
Proof.
  unfold arithmetic_check in CHECK. do 3 rewrite andb_true_iff in CHECK.
  destruct CHECK as [[[CHECK FRM] FREE] EQ]. rewrite Arith2.is_frm_code_iff in FRM.
  destruct FRM as [p EQ']. rewrite <- EQ' in CHECK, FREE, EQ.
  rewrite Nat.eqb_eq in FREE, EQ. rewrite Arith2.code_fvs_frm in FREE.
  obtain FREE' with FREE by encode_list_nil_inv.
  assert (CLOSED : L.null (fvs_frm p) = true) by now rewrite L.null_spec.
  assert (PROVE : FolTheory.ofTheory PeanoArith1.PA_rec ⊢ p).
  { rewrite Arith2.Proof_theorem with (A := PA_axiomatization). now exists (child w 0). }
  exists (FolEmbedding.map_frm E p). split.
  - rewrite arithmetic_code_frm in EQ. symmetry. exact EQ.
  - rewrite in_PA_rec, FolEmbedding.map_fvs_frm. split; [ | exact CLOSED].
    eapply rec_axiom_arithmetic; [exact CLOSED | exact PROVE | reflexivity].
Qed.

Lemma arithmetic_check_complete (p : frm L_arith) (q : nat)
  (CLOSED : L.null (fvs_frm p) = true)
  (CHECK : Arith2.prf_check (Arith2.ax_check PA_axiomatization) q (Arith2.code_frm p) = true)
  : arithmetic_check (node 1 [q; Arith2.code_frm p]) (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p)) = true.
Proof.
  unfold arithmetic_check. rewrite !child_node. simpl nth.
  do 3 rewrite andb_true_iff. splits.
  - exact CHECK.
  - rewrite Arith2.is_frm_code_iff. now exists p.
  - rewrite Nat.eqb_eq, Arith2.code_fvs_frm. rewrite L.null_spec in CLOSED. now rewrite CLOSED.
  - rewrite Nat.eqb_eq, arithmetic_code_frm. reflexivity.
Qed.

Lemma rec_check_spec (c : nat)
  : (exists w : nat, rec_check w c = true) <-> (exists p : frm L, C.(FolCoding.code_frm) p = c /\ p \in FolTheory.ofTheory PA_rec).
Proof.
  split.
  - intros [w CHECK]. unfold rec_check in CHECK. destruct (tag_of w =? 0).
    + assert (EX : exists w' : nat, ax_check E s w' c = true) by now exists (child w 0).
      rewrite ax_check_spec in EX. destruct EX as (p & EQ & IN). exists p. split; [exact EQ | ].
      rewrite in_PA in IN. rewrite in_PA_rec. destruct IN as [AX CLOSED].
      split; [now eapply rec_axiom_raw | exact CLOSED].
    + eapply arithmetic_check_sound. exact CHECK.
  - intros (p & <- & IN). rewrite in_PA_rec in IN. destruct IN as [AX CLOSED].
    destruct AX as [AX | p' CLOSED' PROVE ->].
    + assert (EX : exists w : nat, ax_check E s w (C.(FolCoding.code_frm) p) = true).
      { rewrite ax_check_spec. exists p. split; [reflexivity | ]. rewrite in_PA. now split. }
      destruct EX as [w CHECK]. exists (node 0 [w]). unfold rec_check.
      rewrite tag_of_node, child_node. simpl nth. exact CHECK.
    + rewrite Arith2.Proof_theorem with (A := PA_axiomatization) in PROVE. destruct PROVE as [q CHECK].
      exists (node 1 [q; Arith2.code_frm p']). unfold rec_check. rewrite tag_of_node.
      eapply arithmetic_check_complete; [exact CLOSED' | exact CHECK].
Qed.

Definition recursive_axiomatization : FolCoding.axiomatization C PA_rec :=
  {|
    FolCoding.ax_check := rec_check;
    FolCoding.ax_check_isPR := rec_check_isPR;
    FolCoding.ax_check_spec := rec_check_spec
  |}.

End RECURSIVE_PRESENTATION.

#[global] Arguments PA_rec {L} (E).
#[global] Arguments recursive_axiomatization {L} (E) (s).

End PeanoLanguage.

(** * Derivability conditions for the extended Peano arithmetic

    [PA E] proves D2 for the proof predicate of any effective axiomatization
    and D3 for that of [PeanoLanguage.recursive_axiomatization], so [Godel2]
    assumes only consistency. *)

Module PeanoLanguageDerivability.

Section CHECKER.

Context {L : language} (C : FolCoding.syntax L) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))).

Definition proof_check_program : MuRec 1 :=
  fromPrimRec (isPR_program (FolCoding.proof_check_isPR C ax PR_ax)).

Definition prf_program : MuRec 2 :=
  fromPrimRec (isPR_program (FolCoding.prf_check_isPR C ax PR_ax)).

Section ACCEPT.

#[local] Opaque program_at FolCoding.proof_check_isPR.

Lemma prf_program_equation
  : prf_program = ProofResult.prf_program (isPR_program (FolCoding.proof_check_isPR C ax PR_ax)).
Proof.
  unfold prf_program, FolCoding.prf_check_isPR, ProofResult.prf_program, ProofResult.prf_positive_program, ProofResult.prf_conclusion_program, ProofResult.prf_result_program.
  destruct (FolCoding.proof_check_isPR C ax PR_ax) as [p SPEC]. reflexivity.
Qed.

Theorem PA_prf_intro (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  (POS : PA_context ps ⊢ Lt Zero r)
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] c)
  : PA_context ps ⊢ program_at prf_program [q; c] (Succ Zero).
Proof.
  rewrite prf_program_equation. eapply ProofResult.PA_prf_intro; [exact CHECK | exact POS | exact CONCL].
Qed.

Theorem PA_prf_case (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (D : frm L_arith)
  (PROVE : PA_context ps ⊢ program_at prf_program [q; c] (Succ Zero))
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall r : trm L_arith, PA_context ps' ⊢ program_at proof_check_program [q] r -> PA_context ps' ⊢ Lt Zero r -> PA_context ps' ⊢ program_at res_concl_program [r] c -> PA_context ps' ⊢ D)
  : PA_context ps ⊢ D.
Proof.
  rewrite prf_program_equation in PROVE. eapply ProofResult.PA_prf_case with (PROVE := PROVE). exact CASE.
Qed.

End ACCEPT.

Section MP_CHECKING.

#[local] Opaque program_at.

Definition proof_body_program : MuRec 2 :=
  fromPrimRec (isPR_program (FolCoding.proof_body_isPR C ax PR_ax)).

Lemma proof_check_program_equation
  : proof_check_program = cov_program 0 (isPR_program (FolCoding.proof_body_isPR C ax PR_ax)).
Proof.
  unfold proof_check_program, FolCoding.proof_check_isPR, isPR1_cov_rec0.
  rewrite isPR_program_ext, cov_program_equation, isPR_program_ext. reflexivity.
Qed.

Lemma PA_proof_body_MP (ps : list (frm L_arith)) (q : trm L_arith) (h : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 1))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [q; numeral 0] q')
  (CHILD' : PA_context ps ⊢ program_at child_program [q; numeral 1] q'')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; q; q'] r)
  (READ' : PA_context ps ⊢ program_at hist_get_program [h; q; q''] r')
  (RULE : PA_context ps ⊢ program_at rule_MP_program [r; r'] out)
  : PA_context ps ⊢ program_at proof_body_program [q; h] out.
Proof.
  unfold proof_body_program, FolCoding.proof_body_isPR. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    change (PA_context ps ⊢ program_at (field_test_program tag_program 0) [q; h] Zero).
    eapply PA_field_test with (t := numeral 1); [exact TAG | ].
    eapply PA_program_eqb_false. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q1_inst.
  - eapply PA_program_if_true; [reflexivity | | ].
    + eapply PA_program_andb_true; [reflexivity | | ].
      * change (PA_context ps ⊢ program_at (field_test_program tag_program 1) [q; h] (Succ Zero)).
        eapply PA_field_test with (t := numeral 1); [exact TAG | ]. eapply PA_program_eqb_true. eapply EquationI.
      * change (PA_context ps ⊢ program_at (field_test_program arity_program 2) [q; h] (Succ Zero)).
        eapply PA_field_test with (t := numeral 2); [exact ARITY | ]. eapply PA_program_eqb_true. eapply EquationI.
    + change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (hist_child_program 0) (MRs_cons (hist_child_program 1) MRs_nil)) rule_MP_program) [q; h] out).
      eapply PA_program_compose_intro with (mids := [r; r']); [reflexivity | reflexivity | | exact RULE].
      eapply ConjunctionI.
      * eapply PA_hist_child with (q' := q'); [exact CHILD | exact READ].
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_hist_child with (q' := q''); [exact CHILD' | exact READ'].
Qed.

Definition axiom_program : MuRec 2 :=
  fromPrimRec (isPR_program PR_ax).

Definition rule_AXM_program : MuRec 2 :=
  fromPrimRec (isPR_program (FolCoding.rule_AXM_isPR C ax PR_ax)).

Lemma PA_rule_AXM (ps : list (frm L_arith)) (p : frm L) (w : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at axiom_program [w; numeral (C.(FolCoding.code_frm) p)] (Succ Zero))
  : PA_context ps ⊢ program_at rule_AXM_program [numeral (C.(FolCoding.code_frm) p); w] (numeral (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p))).
Proof.
  unfold rule_AXM_program, FolCoding.rule_AXM_isPR. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_compose1 with (PR_f := C.(FolCoding.is_frm_code_isPR)) (t := numeral (C.(FolCoding.code_frm) p)); [reflexivity | | ].
      * eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * replace (Succ Zero) with (numeral (Nat.b2n (C.(FolCoding.is_frm_code) (C.(FolCoding.code_frm) p)))) by now rewrite FolCoding.is_frm_code_complete.
        eapply PA_program_numeral with (xs := VCons 0 (C.(FolCoding.code_frm) p) VNil). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply PA_program_compose2 with (PR_f := PR_ax) (t := w) (t' := numeral (C.(FolCoding.code_frm) p)); [reflexivity | | | exact CHECK].
      * eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
      * eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_res) (t := numeral (lcode_cons (C.(FolCoding.code_frm) p) 0)) (t' := numeral (C.(FolCoding.code_frm) p)); [reflexivity | | | ].
    + eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral (C.(FolCoding.code_frm) p)) (t' := Zero); [reflexivity | | | ].
      * eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * eapply PA_program_const_value. reflexivity.
      * eapply PA_program_numeral with (xs := VCons 1 (C.(FolCoding.code_frm) p) (VCons 0 0 VNil)). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
    + eapply PA_program_numeral with (xs := VCons 1 (lcode_cons (C.(FolCoding.code_frm) p) 0) (VCons 0 (C.(FolCoding.code_frm) p) VNil)). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Lemma PA_proof_body_AXM (ps : list (frm L_arith)) (p : frm L) (w : trm L_arith) (q : trm L_arith) (h : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 0) [numeral (C.(FolCoding.code_frm) p); w] q)
  (CHECK : PA_context ps ⊢ program_at axiom_program [w; numeral (C.(FolCoding.code_frm) p)] (Succ Zero))
  : PA_context ps ⊢ program_at proof_body_program [q; h] (numeral (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p))).
Proof.
  unfold proof_body_program, FolCoding.proof_body_isPR. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + change (PA_context ps ⊢ program_at (field_test_program tag_program 0) [q; h] (Succ Zero)).
      eapply PA_field_test with (t := numeral 0).
      * eapply PA_node2_tag. exact NODE.
      * eapply PA_program_eqb_true. eapply EquationI.
    + change (PA_context ps ⊢ program_at (field_test_program arity_program 2) [q; h] (Succ Zero)).
      eapply PA_field_test with (t := numeral 2).
      * eapply PA_node2_arity. exact NODE.
      * eapply PA_program_eqb_true. eapply EquationI.
  - eapply PA_program_compose2 with (PR_f := FolCoding.rule_AXM_isPR C ax PR_ax) (t := numeral (C.(FolCoding.code_frm) p)) (t' := w); [reflexivity | | | ].
    + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Zero); [reflexivity | | | ].
      * eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * eapply PA_program_const_value. reflexivity.
      * eapply PA_node2_child_zero. exact NODE.
    + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := numeral 1); [reflexivity | | | ].
      * eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * eapply PA_program_const_value. reflexivity.
      * eapply PA_node2_child_one. exact NODE.
    + eapply PA_rule_AXM. exact CHECK.
Qed.

#[local] Opaque FolCoding.proof_body_isPR.

Theorem PA_proof_check_MP (ps : list (frm L_arith)) (q : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at mp_program [q'; q''] q)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q'] r)
  (CHECK' : PA_context ps ⊢ program_at proof_check_program [q''] r')
  (RULE : PA_context ps ⊢ program_at rule_MP_program [r; r'] out)
  : PA_context ps ⊢ program_at proof_check_program [q] out.
Proof.
  rewrite proof_check_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program (FolCoding.proof_body_isPR C ax PR_ax))) (ins := [q]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  change (PA_context (program_at (fromPrimRec (cov_history_program 0 (isPR_program (FolCoding.proof_body_isPR C ax PR_ax)))) [q] h :: ps) ⊢ program_at proof_body_program [q; h] out).
  eapply PA_proof_body_MP with (q' := q') (q'' := q'') (r := r) (r' := r').
  - eapply PA_node2_tag. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_node2_arity. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program (FolCoding.proof_body_isPR C ax PR_ax)) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_first. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
    + eapply proves_insert. rewrite <- proof_check_program_equation. exact CHECK.
  - eapply PA_cov_history_lookup with (p := isPR_program (FolCoding.proof_body_isPR C ax PR_ax)) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
    + eapply proves_insert. rewrite <- proof_check_program_equation. exact CHECK'.
  - eapply proves_insert. exact RULE.
Qed.

Theorem PA_prf_MP (ps : list (frm L_arith)) (q : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at prf_program [q; imp] (Succ Zero))
  (CHECK' : PA_context ps ⊢ program_at prf_program [q'; c] (Succ Zero))
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  (NODE : PA_context ps ⊢ program_at mp_program [q; q'] q'')
  : PA_context ps ⊢ program_at prf_program [q''; c'] (Succ Zero).
Proof.
  eapply PA_prf_case with (PROVE := CHECK). intros ps' EXTENDS r RAW POS CONCL.
  eapply PA_prf_case with (q := q') (c := c).
  - eapply extend_proves; [exact EXTENDS | exact CHECK'].
  - intros ps'' EXTENDS' r' RAW' POS' CONCL'.
    eapply PA_rule_MP_case with (r := r) (r' := r') (c := c) (c' := c') (imp := imp).
    + eapply extend_proves; [exact EXTENDS' | exact POS].
    + exact POS'.
    + eapply extend_proves; [exact EXTENDS' | exact CONCL].
    + exact CONCL'.
    + eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | exact IMP].
    + intros out. eapply PA_prf_intro with (r := out).
      * eapply PA_proof_check_MP with (q' := q) (q'' := q') (r := r) (r' := r').
        { do 3 eapply proves_insert. eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | exact NODE]. }
        { do 3 eapply proves_insert. eapply extend_proves; [exact EXTENDS' | exact RAW]. }
        { do 3 eapply proves_insert. exact RAW'. }
        { eapply proves_insert_hyp. }
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_proof_check_AXM (ps : list (frm L_arith)) (p : frm L) (w : trm L_arith) (q : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 0) [numeral (C.(FolCoding.code_frm) p); w] q)
  (CHECK : PA_context ps ⊢ program_at axiom_program [w; numeral (C.(FolCoding.code_frm) p)] (Succ Zero))
  : PA_context ps ⊢ program_at proof_check_program [q] (numeral (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p))).
Proof.
  rewrite proof_check_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program (FolCoding.proof_body_isPR C ax PR_ax))) (ins := [q]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_proof_body_AXM with (w := w).
  - eapply proves_insert. exact NODE.
  - eapply proves_insert. exact CHECK.
Qed.

Theorem PA_prf_AXM (ps : list (frm L_arith)) (p : frm L) (w : trm L_arith) (q : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 0) [numeral (C.(FolCoding.code_frm) p); w] q)
  (CHECK : PA_context ps ⊢ program_at axiom_program [w; numeral (C.(FolCoding.code_frm) p)] (Succ Zero))
  : PA_context ps ⊢ program_at prf_program [q; numeral (C.(FolCoding.code_frm) p)] (Succ Zero).
Proof.
  eapply PA_prf_intro with (r := numeral (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p))).
  - eapply PA_proof_check_AXM with (w := w); [exact NODE | exact CHECK].
  - eapply PA_res_positive with (hs := numeral (lcode_cons (C.(FolCoding.code_frm) p) 0)) (c := numeral (C.(FolCoding.code_frm) p)).
    eapply PA_program_numeral with (xs := VCons 1 (lcode_cons (C.(FolCoding.code_frm) p) 0) (VCons 0 (C.(FolCoding.code_frm) p) VNil)). eapply fromPrimRec_good. eapply isPR_program_spec.
  - eapply PA_program_numeral with (xs := VCons 0 (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p)) VNil).
    unfold res_concl_program. eapply fromPrimRec_good.
    pose proof (isPR_program_spec 1 _ isPR1_res_concl (VCons 0 (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p)) VNil)) as SPEC.
    change (PrimRecSpec 1 (isPR_program isPR1_res_concl) (VCons 0 (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p)) VNil) (res_concl (res (lcode_cons (C.(FolCoding.code_frm) p) 0) (C.(FolCoding.code_frm) p)))) in SPEC.
    rewrite res_concl_spec in SPEC. exact SPEC.
Qed.

End MP_CHECKING.

(** The existential proof witness is left as an object-language term;
    the conclusion numbers below are fixed formula codes. *)
Definition Prf_arith : frm L_arith :=
  subst_frm prf_close (repr_frm prf_program).

Definition Prov_arith : frm L_arith :=
  Exs_frm 0 Prf_arith.

Definition provability_at (c : nat) : frm L_arith :=
  subst_frm (one_subst 1 (numeral c)) Prov_arith.

#[local] Opaque prf_program.

Lemma Prf_arith_free (z : ivar)
  (FREE : is_free_in_frm z Prf_arith = true)
  : z < 2.
Proof.
  unfold Prf_arith in FREE. rewrite <- free_in_frm_wrt_iff in FREE.
  destruct FREE as (x & _ & FREE). unfold prf_close in FREE.
  destruct (x <? 2) eqn: LT.
  - rewrite is_free_in_trm_Var in FREE. rewrite Nat.eqb_eq in FREE. subst z. rewrite Nat.ltb_lt in LT. exact LT.
  - destruct (x =? 2).
    + rewrite numeral_closed in FREE. discriminate FREE.
    + change Zero with (numeral 0) in FREE. rewrite numeral_closed in FREE. discriminate FREE.
Qed.

Lemma Prov_arith_free (z : ivar)
  (FREE : is_free_in_frm z Prov_arith = true)
  : z = 1.
Proof.
  unfold Prov_arith, Exs_frm in FREE. cbn [is_free_in_frm] in FREE.
  rewrite andb_true_iff in FREE. destruct FREE as [FREE NE].
  rewrite negb_true_iff, Nat.eqb_neq in NE. obtain LT with FREE by Prf_arith_free. lia.
Qed.

Lemma provability_at_closed (c : nat) (z : ivar)
  : is_free_in_frm z (provability_at c) = false.
Proof.
  destruct (is_free_in_frm z (provability_at c)) eqn: FREE; [ | reflexivity].
  unfold provability_at in FREE. rewrite <- free_in_frm_wrt_iff in FREE.
  destruct FREE as (x & FREE & FREE'). obtain -> with FREE by Prov_arith_free.
  rewrite one_subst_same, numeral_closed in FREE'. discriminate FREE'.
Qed.

Lemma Prf_subst_program (s : subst L_arith)
  : subst_frm s Prf_arith = program_at prf_program [s 0; s 1] (Succ Zero).
Proof.
  unfold Prf_arith, program_at. rewrite <- subst_compose_frm_spec.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  obtain LE with FREE by repr_frm_free.
  unfold subst_compose, prf_close, list_subst. destruct z as [ | [ | [ | z]]]; simpl; try reflexivity. lia.
Qed.

Lemma PA_Prov_intro (ps : list (frm L_arith)) (c : nat) (q : trm L_arith)
  (PROVE : PA_context ps ⊢ program_at prf_program [q; numeral c] (Succ Zero))
  : PA_context ps ⊢ provability_at c.
Proof.
  unfold provability_at, Prov_arith. eapply for_Exs_subst_I with (t := q).
  rewrite Prf_subst_program. exact PROVE.
Qed.

Lemma PA_Prov_case (ps : list (frm L_arith)) (c : nat) (D : frm L_arith)
  (PROVE : PA_context ps ⊢ provability_at c)
  (CASE : forall q : trm L_arith, PA_context (program_at prf_program [q; numeral c] (Succ Zero) :: ps) ⊢ D)
  : PA_context ps ⊢ D.
Proof.
  eapply PA_Exs_subst_case with (s := one_subst 1 (numeral c)) (x := 0) (p := Prf_arith); [exact PROVE | ].
  intros q. rewrite Prf_subst_program. exact (CASE q).
Qed.

Theorem PA_D2 (c : nat) (c' : nat)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (provability_at (node 8 [c; c'])) (Imp_frm (provability_at c) (provability_at c')).
Proof.
  do 2 eapply ImplicationI.
  change (PA_context [provability_at c; provability_at (node 8 [c; c'])] ⊢ provability_at c').
  eapply PA_Prov_case with (c := node 8 [c; c']).
  - eapply proves_insert. eapply proves_insert_hyp.
  - intros q. eapply PA_Prov_case with (c := c).
    + eapply proves_insert. eapply proves_insert_hyp.
    + intros q'. eapply PA_program_total_case with (p := isPR_program isPR2_mp_code) (ins := [q; q']); [reflexivity | ].
      intros q''. eapply PA_Prov_intro with (q := q'').
      eapply PA_prf_MP with (q := q) (q' := q') (imp := numeral (node 8 [c; c'])).
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_program_numeral with (xs := VCons 1 c (VCons 0 c' VNil)).
        unfold node2_program. eapply fromPrimRec_good. eapply isPR_program_spec.
      * eapply proves_insert_hyp.
Qed.

Corollary Sigma1_provability_at (c : nat)
  : Sigma1 (provability_at c).
Proof.
  unfold provability_at, Prov_arith, Prf_arith. eapply Sigma1_subst. eapply Sigma1_Exs. eapply Sigma1_subst. eapply Sigma1_repr_frm.
Qed.

Lemma provability_at_sentence (c : nat)
  : L.null (fvs_frm (provability_at c)) = true.
Proof.
  destruct (fvs_frm (provability_at c)) as [ | z zs] eqn: EQ; [reflexivity | ].
  assert (FREE : In z (fvs_frm (provability_at c))).
  { rewrite EQ. now left. }
  rewrite fv_is_free_in_frm, provability_at_closed in FREE. discriminate FREE.
Qed.

End CHECKER.

Section LANGUAGE.

Context {L : language} (E : FolEmbedding.embedding L_arith L) (C : FolCoding.syntax L) (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T).

Lemma map_provability_at (p : frm L)
  : FolEmbedding.map_frm E (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) p)) = GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) p.
Proof.
  unfold provability_at. rewrite FolEmbedding.map_one_subst_frm. reflexivity.
Qed.

Theorem D2 (p : frm L) (p' : frm L)
  : FolTheory.ofTheory (PeanoLanguage.PA E) ⊢ Imp_frm (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) (Imp_frm p p')) (Imp_frm (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) p) (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) p')).
Proof.
  rewrite <- !map_provability_at.
  change (FolTheory.ofTheory (PeanoLanguage.PA E) ⊢ FolEmbedding.map_frm E (Imp_frm (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) (Imp_frm p p'))) (Imp_frm (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) p)) (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) p'))))).
  eapply PeanoLanguage.arithmetic_proves. rewrite FolCoding.code_frm_Imp. eapply PA_D2.
Qed.

End LANGUAGE.

Section RECURSIVE_PRESENTATION.

Context {L : language} (E : FolEmbedding.embedding L_arith L) (s : FolSyntaxCoding.signature L).

#[local] Abbreviation C := (FolSyntaxCoding.syntax s).
#[local] Abbreviation A := (PeanoLanguage.recursive_axiomatization E s).

Definition arithmetic_check_program : MuRec 2 :=
  fromPrimRec (isPR_program (PeanoLanguage.arithmetic_check_isPR E s)).

#[local] Opaque program_at Arith2.isPR2_prf_check PeanoLanguage.arithmetic_code_isPR.

Lemma PA_arithmetic_check (ps : list (frm L_arith)) (p : frm L_arith) (q : trm L_arith) (w : trm L_arith)
  (CLOSED : L.null (fvs_frm p) = true)
  (NODE : PA_context ps ⊢ program_at (node2_program 1) [q; numeral (Arith2.code_frm p)] w)
  (CHECK : PA_context ps ⊢ program_at (PeanoSyntaxChecking.prf_program PA_axiomatization) [q; numeral (Arith2.code_frm p)] (Succ Zero))
  : PA_context ps ⊢ program_at arithmetic_check_program [w; numeral (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))] (Succ Zero).
Proof.
  unfold arithmetic_check_program, PeanoLanguage.arithmetic_check_isPR.
  eapply PA_program_andb_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_andb_true; [reflexivity | | ].
      * eapply PA_program_compose2 with (PR_f := Arith2.isPR2_prf_check (Arith2.ax_check PA_axiomatization) (Arith2.ax_check_isPR PA_axiomatization)) (t := q) (t' := numeral (Arith2.code_frm p)); [reflexivity | | | exact CHECK].
        { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := w) (t' := Zero); [reflexivity | | | ].
          - eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
          - eapply PA_program_const_value. reflexivity.
          - eapply PA_node2_child_zero. exact NODE.
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := w) (t' := numeral 1); [reflexivity | | | ].
          - eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
          - eapply PA_program_const_value. reflexivity.
          - eapply PA_node2_child_one. exact NODE.
        }
      * eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := numeral (Arith2.code_frm p)); [reflexivity | | ].
        { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := w) (t' := numeral 1); [reflexivity | | | ].
          - eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
          - eapply PA_program_const_value. reflexivity.
          - eapply PA_node2_child_one. exact NODE.
        }
        { assert (VALID : Arith2.is_frm_code (Arith2.code_frm p) = true).
          { rewrite Arith2.is_frm_code_iff. now exists p. }
          replace (Succ Zero) with (numeral (Nat.b2n (Arith2.is_frm_code (Arith2.code_frm p)))) by now rewrite VALID.
          eapply PA_program_numeral with (xs := VCons 0 (Arith2.code_frm p) VNil). eapply fromPrimRec_good. eapply isPR_program_spec.
        }
    + eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := Zero) (t' := Zero); [reflexivity | | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_code_fvs) (t := numeral (Arith2.code_frm p)); [reflexivity | | ].
        { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := w) (t' := numeral 1); [reflexivity | | | ].
          - eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
          - eapply PA_program_const_value. reflexivity.
          - eapply PA_node2_child_one. exact NODE.
        }
        { assert (FREE : code_fvs (Arith2.code_frm p) = 0).
          { rewrite Arith2.code_fvs_frm. rewrite L.null_spec in CLOSED. now rewrite CLOSED. }
          replace Zero with (numeral (code_fvs (Arith2.code_frm p))) by now rewrite FREE.
          eapply PA_program_numeral with (xs := VCons 0 (Arith2.code_frm p) VNil). eapply fromPrimRec_good. eapply isPR_program_spec.
        }
      * eapply PA_program_const_value. reflexivity.
      * eapply PA_program_eqb_true. eapply EquationI.
  - eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := numeral (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))) (t' := numeral (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))); [reflexivity | | | ].
    + eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
    + eapply PA_program_compose1 with (PR_f := PeanoLanguage.arithmetic_code_isPR E C) (t := numeral (Arith2.code_frm p)); [reflexivity | | ].
      * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := w) (t' := numeral 1); [reflexivity | | | ].
        { eapply PA_program_proj_value with (i := Fin.FZ). reflexivity. }
        { eapply PA_program_const_value. reflexivity. }
        { eapply PA_node2_child_one. exact NODE. }
      * rewrite <- PeanoLanguage.arithmetic_code_frm.
        eapply PA_program_numeral with (xs := VCons 0 (Arith2.code_frm p) VNil). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply PA_program_eqb_true. eapply EquationI.
Qed.

Lemma PA_rec_check (ps : list (frm L_arith)) (p : frm L_arith) (q : trm L_arith) (w : trm L_arith)
  (CLOSED : L.null (fvs_frm p) = true)
  (NODE : PA_context ps ⊢ program_at (node2_program 1) [q; numeral (Arith2.code_frm p)] w)
  (CHECK : PA_context ps ⊢ program_at (PeanoSyntaxChecking.prf_program PA_axiomatization) [q; numeral (Arith2.code_frm p)] (Succ Zero))
  : PA_context ps ⊢ program_at (axiom_program A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR)) [w; numeral (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))] (Succ Zero).
Proof.
  unfold axiom_program, FolCoding.ax_check_isPR, PeanoLanguage.recursive_axiomatization, PeanoLanguage.rec_check_isPR.
  rewrite isPR_program_ext.
  eapply PA_program_if_false; [reflexivity | | ].
  - unfold isPR_eqb.
    eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := numeral 1) (t' := Zero); [reflexivity | | | ].
    + eapply PA_program_compose1 with (PR_f := isPR1_tag_of) (t := w); [reflexivity | | ].
      * eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * unfold isPR1_tag_of.
        eapply PA_program_compose1 with (PR_f := isPR1_lcode_hd) (t := w); [reflexivity | | ].
        { eapply PA_program_proj_value with (i := Fin.FZ). reflexivity. }
        { eapply PA_node2_tag. exact NODE. }
    + eapply PA_program_const_value. reflexivity.
    + eapply PA_program_eqb_false. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q1_inst.
  - eapply PA_arithmetic_check; [exact CLOSED | exact NODE | exact CHECK].
Qed.

Lemma PA_provability_arithmetic (p : frm L_arith)
  (CLOSED : L.null (fvs_frm p) = true)
  : FolTheory.ofTheory PeanoArith1.PA_rec ⊢ Imp_frm (Godel2.Prov_at (Arith2.Prov_frm PA_axiomatization) p) (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))).
Proof.
  eapply ImplicationI.
  change (PA_context [Godel2.Prov_at (Arith2.Prov_frm PA_axiomatization) p] ⊢ provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))).
  eapply PeanoSyntaxChecking.PA_Prov_at_case with (p := p); [eapply proves_insert_hyp | ]. intros q.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 1)) (ins := [q; numeral (Arith2.code_frm p)]); [reflexivity | ]. intros w.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 0)) (ins := [numeral (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p)); w]); [reflexivity | ]. intros q'.
  eapply PA_Prov_intro with (q := q'). eapply PA_prf_AXM with (w := w).
  - eapply proves_insert_hyp.
  - eapply PA_rec_check with (q := q); [exact CLOSED | | ].
    + eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_Sigma1_complete (p : frm L_arith)
  (SIGMA1 : Sigma1 p)
  (CLOSED : L.null (fvs_frm p) = true)
  : FolTheory.ofTheory PeanoArith1.PA_rec ⊢ Imp_frm p (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))).
Proof.
  eapply ImplicationI. eapply ImplicationE with (A := Godel2.Prov_at (Arith2.Prov_frm PA_axiomatization) p).
  - eapply proves_insert. eapply PA_provability_arithmetic. exact CLOSED.
  - eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. eapply PA_rec_Sigma1_complete.
    + exact SIGMA1.
    + intros z. destruct (is_free_in_frm z p) eqn: FREE; [ | reflexivity].
      rewrite <- fv_is_free_in_frm in FREE. rewrite L.null_spec in CLOSED. rewrite CLOSED in FREE. contradiction.
Qed.

Theorem Sigma1_complete (p : frm L_arith)
  (SIGMA1 : Sigma1 p)
  (CLOSED : L.null (fvs_frm p) = true)
  : FolTheory.ofTheory (PeanoLanguage.PA E) ⊢ Imp_frm (FolEmbedding.map_frm E p) (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) (FolEmbedding.map_frm E p)).
Proof.
  rewrite <- map_provability_at.
  change (FolTheory.ofTheory (PeanoLanguage.PA E) ⊢ FolEmbedding.map_frm E (Imp_frm p (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) (FolEmbedding.map_frm E p))))).
  eapply PeanoLanguage.arithmetic_proves. eapply PA_Sigma1_complete; [exact SIGMA1 | exact CLOSED].
Qed.

Theorem D3 (p : frm L)
  : FolTheory.ofTheory (PeanoLanguage.PA E) ⊢ Imp_frm (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) p) (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) p)).
Proof.
  assert (SIGMA1 : Sigma1 (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) p))) by eapply Sigma1_provability_at.
  assert (CLOSED : L.null (fvs_frm (provability_at C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR) (C.(FolCoding.code_frm) p))) = true) by eapply provability_at_sentence.
  obtain PROVE with SIGMA1 CLOSED by Sigma1_complete.
  rewrite map_provability_at in PROVE. exact PROVE.
Qed.

Theorem HBL
  : GodelLanguage.derivability_conditions E C (PeanoLanguage.PA E) (GodelLanguage.Prov_frm E C A).
Proof.
  econs.
  - intros p PROVE. eapply extend_proves with (Gamma := FolTheory.ofTheory (ArithLanguage.Q E)).
    + eapply GodelLanguage.ofTheory_mono. eapply PeanoLanguage.extends_Q.
    + eapply GodelLanguage.Prov_true. rewrite PeanoLanguage.rec_iff. exact PROVE.
  - intros p p'. exact (D2 E C (PeanoLanguage.PA_rec E) A p p').
  - intros p. exact (D3 p).
Qed.

Corollary Godel2
  (CONSISTENT : FolTheory.consistent (PeanoLanguage.PA E))
  : FolTheory.ofTheory (PeanoLanguage.PA E) ⊬ GodelLanguage.Consis_frm E C (GodelLanguage.Prov_frm E C A).
Proof.
  eapply GodelLanguage.Godel2_abstract; [eapply PeanoLanguage.extends_Q | eapply GodelLanguage.Prov_frm_free | exact HBL | exact CONSISTENT].
Qed.

End RECURSIVE_PRESENTATION.

End PeanoLanguageDerivability.
