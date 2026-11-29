Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

Module FolCoding.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Fixpoint trms_codes {L : language} (code : trm L -> nat) {n : nat} (ts : trms L n) {struct ts} : list nat :=
  match ts with
  | O_trms => []
  | S_trms _ t ts' => code t :: trms_codes code ts'
  end.

#[global] Arguments trms_codes {L} (code) {n} (ts).

(** The interface describes effective syntax, independently of a theory.
    The proof checker below derives its own soundness and completeness from
    these syntax operations. Substitution certificates keep capture avoidance
    out of the numerical recursion used by the checker. *)
#[projections(primitive)]
Record syntax (L : language) : Type :=
  { code_trm : trm L -> nat
  ; code_frm : frm L -> nat
  ; code_frm_inj : forall p : frm L, forall p' : frm L, code_frm p = code_frm p' -> p = p'
  ; code_function : L.(function_symbols) -> nat
  ; code_constant : L.(constant_symbols) -> nat
  ; code_relation : L.(relation_symbols) -> nat
  ; mk_con : nat -> nat
  ; mk_fun : nat -> nat -> nat
  ; mk_rel : nat -> nat -> nat
  ; mk_eq : nat -> nat -> nat
  ; mk_con_isPR : isPR1 mk_con
  ; mk_fun_isPR : isPR2 mk_fun
  ; mk_rel_isPR : isPR2 mk_rel
  ; mk_eq_isPR : isPR2 mk_eq
  ; code_trm_Var : forall x : ivar, code_trm (Var_trm x) = node 0 [x]
  ; code_trm_Con : forall c : L.(constant_symbols), code_trm (Con_trm c) = mk_con (code_constant c)
  ; code_trm_Fun : forall f : L.(function_symbols), forall ts : trms L (L.(function_arity_table) f), code_trm (Fun_trm f ts) = mk_fun (code_function f) (encode_list id (trms_codes code_trm ts))
  ; code_frm_Rel : forall R : L.(relation_symbols), forall ts : trms L (L.(relation_arity_table) R), code_frm (Rel_frm R ts) = mk_rel (code_relation R) (encode_list id (trms_codes code_trm ts))
  ; code_frm_Eqn : forall t : trm L, forall t' : trm L, code_frm (Eqn_frm t t') = mk_eq (code_trm t) (code_trm t')
  ; code_frm_Neg : forall p : frm L, code_frm (Neg_frm p) = node 7 [code_frm p]
  ; code_frm_Imp : forall p : frm L, forall p' : frm L, code_frm (Imp_frm p p') = node 8 [code_frm p; code_frm p']
  ; code_frm_All : forall x : ivar, forall p : frm L, code_frm (All_frm x p) = node 9 [x; code_frm p]
  ; code_frm_imp_inv : forall p : frm L, tag_of (code_frm p) = 8 -> exists p' : frm L, exists p'' : frm L, p = Imp_frm p' p''
  ; is_trm_code : nat -> bool
  ; is_frm_code : nat -> bool
  ; is_trm_code_isPR : isPR1 (fun c => Nat.b2n (is_trm_code c))
  ; is_frm_code_isPR : isPR1 (fun c => Nat.b2n (is_frm_code c))
  ; is_trm_code_spec : forall c : nat, is_trm_code c = true <-> exists t : trm L, code_trm t = c
  ; is_frm_code_spec : forall c : nat, is_frm_code c = true <-> exists p : frm L, code_frm p = c
  ; code_is_free : nat -> nat -> nat
  ; code_is_free_isPR : isPR2 code_is_free
  ; code_is_free_spec : forall x : ivar, forall p : frm L, code_is_free x (code_frm p) = Nat.b2n (is_free_in_frm x p)
  ; function_valid : nat -> bool
  ; relation_valid : nat -> bool
  ; function_arity : nat -> nat
  ; relation_arity : nat -> nat
  ; function_valid_isPR : isPR1 (fun c => Nat.b2n (function_valid c))
  ; relation_valid_isPR : isPR1 (fun c => Nat.b2n (relation_valid c))
  ; function_arity_isPR : isPR1 function_arity
  ; relation_arity_isPR : isPR1 relation_arity
  ; function_valid_spec : forall c : nat, function_valid c = true <-> exists f : L.(function_symbols), code_function f = c
  ; relation_valid_spec : forall c : nat, relation_valid c = true <-> exists R : L.(relation_symbols), code_relation R = c
  ; function_arity_spec : forall f : L.(function_symbols), function_arity (code_function f) = L.(function_arity_table) f
  ; relation_arity_spec : forall R : L.(relation_symbols), relation_arity (code_relation R) = L.(relation_arity_table) R
  ; subst_check : nat -> nat -> nat -> nat -> nat -> bool
  ; subst_check_isPR : isPR5 (fun x => fun ct => fun cp => fun cr => fun tr => Nat.b2n (subst_check x ct cp cr tr))
  ; subst_check_sound : forall x : ivar, forall t : trm L, forall p : frm L, forall cr : nat, forall tr : nat, subst_check x (code_trm t) (code_frm p) cr tr = true -> cr = code_frm (subst_frm (one_subst x t) p)
  ; subst_check_complete : forall x : ivar, forall t : trm L, forall p : frm L, exists tr : nat, subst_check x (code_trm t) (code_frm p) (code_frm (subst_frm (one_subst x t) p)) tr = true
  } as C.

#[global] Arguments code_trm {L}.
#[global] Arguments code_frm {L}.
#[global] Arguments code_frm_inj {L}.
#[global] Arguments code_function {L}.
#[global] Arguments code_constant {L}.
#[global] Arguments code_relation {L}.
#[global] Arguments mk_con {L}.
#[global] Arguments mk_fun {L}.
#[global] Arguments mk_rel {L}.
#[global] Arguments mk_eq {L}.
#[global] Arguments mk_con_isPR {L}.
#[global] Arguments mk_fun_isPR {L}.
#[global] Arguments mk_rel_isPR {L}.
#[global] Arguments mk_eq_isPR {L}.
#[global] Arguments code_trm_Var {L}.
#[global] Arguments code_trm_Con {L}.
#[global] Arguments code_trm_Fun {L}.
#[global] Arguments code_frm_Rel {L}.
#[global] Arguments code_frm_Eqn {L}.
#[global] Arguments code_frm_Neg {L}.
#[global] Arguments code_frm_Imp {L}.
#[global] Arguments code_frm_All {L}.
#[global] Arguments code_frm_imp_inv {L}.
#[global] Arguments is_trm_code {L}.
#[global] Arguments is_frm_code {L}.
#[global] Arguments is_trm_code_isPR {L}.
#[global] Arguments is_frm_code_isPR {L}.
#[global] Arguments is_trm_code_spec {L}.
#[global] Arguments is_frm_code_spec {L}.
#[global] Arguments code_is_free {L}.
#[global] Arguments code_is_free_isPR {L}.
#[global] Arguments code_is_free_spec {L}.
#[global] Arguments function_valid {L}.
#[global] Arguments relation_valid {L}.
#[global] Arguments function_arity {L}.
#[global] Arguments relation_arity {L}.
#[global] Arguments function_valid_isPR {L}.
#[global] Arguments relation_valid_isPR {L}.
#[global] Arguments function_arity_isPR {L}.
#[global] Arguments relation_arity_isPR {L}.
#[global] Arguments function_valid_spec {L}.
#[global] Arguments relation_valid_spec {L}.
#[global] Arguments function_arity_spec {L}.
#[global] Arguments relation_arity_spec {L}.
#[global] Arguments subst_check {L}.
#[global] Arguments subst_check_isPR {L}.
#[global] Arguments subst_check_sound {L}.
#[global] Arguments subst_check_complete {L}.

Section CHECKER.

Context {L : language} (C : syntax L).

#[local] Hint Resolve isPR1_node1 isPR2_node2 isPR1_tag_of isPR2_child isPR1_arity_of : pr.
#[local] Hint Resolve mk_con_isPR mk_fun_isPR mk_rel_isPR mk_eq_isPR is_trm_code_isPR is_frm_code_isPR code_is_free_isPR function_valid_isPR relation_valid_isPR function_arity_isPR relation_arity_isPR subst_check_isPR : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_])) => simple eapply isPR1_compose with (f := fun a => node tag [a]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_; _])) => simple eapply isPR2_compose with (f := fun a => fun b => node tag [a; b]) : pr.
#[local] Hint Extern 8 (isPR _ (fun _ => _ _ _ _ _ _)) => simple eapply isPR5_compose : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (is_trm_code ?C _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (is_trm_code C c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (is_frm_code ?C _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (is_frm_code C c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (function_valid ?C _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (function_valid C c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (relation_valid ?C _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (relation_valid C c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (subst_check ?C _ _ _ _ _))) => simple eapply isPR5_compose with (f := fun x => fun ct => fun cp => fun cr => fun tr => Nat.b2n (subst_check C x ct cp cr tr)) : pr.

Corollary is_trm_code_complete (t : trm L)
  : C.(is_trm_code) (C.(code_trm) t) = true.
Proof.
  rewrite C.(is_trm_code_spec). now exists t.
Qed.

Corollary is_frm_code_complete (p : frm L)
  : C.(is_frm_code) (C.(code_frm) p) = true.
Proof.
  rewrite C.(is_frm_code_spec). now exists p.
Qed.

Definition vars_even : nat -> nat :=
  primRec1 0 (fun n => lcode_cons (node 0 [n + n])).

Definition vars_odd : nat -> nat :=
  primRec1 0 (fun n => lcode_cons (node 0 [S (n + n)])).

Corollary vars_even_isPR
  : isPR1 vars_even.
Proof.
  unfold vars_even. eapply isPR1_primRec. unfold isPR2. auto 30 with pr.
Defined.

Corollary vars_odd_isPR
  : isPR1 vars_odd.
Proof.
  unfold vars_odd. eapply isPR1_primRec. unfold isPR2. auto 30 with pr.
Defined.

Lemma code_varcouples (n : nat)
  : (encode_list id (trms_codes C.(code_trm) (fst (@varcouples L n))), encode_list id (trms_codes C.(code_trm) (snd (@varcouples L n)))) = (vars_even n, vars_odd n).
Proof.
  induction n as [ | n IH]; [reflexivity | ].
  unfold varcouples at 1 2. simpl nat_rect. fold (@varcouples L n).
  destruct (@varcouples L n) as [ts ts']. simpl in IH |- *.
  rewrite C.(code_trm_Var), C.(code_trm_Var).
  injection IH as IH IH'. unfold vars_even, vars_odd. simpl primRec1. now rewrite IH, IH'.
Qed.

Definition eqns_imp_code : nat -> nat -> nat :=
  primRec2 (fun cp => cp) (fun n => fun acc => fun _ => node 8 [C.(mk_eq) (node 0 [n + n]) (node 0 [S (n + n)]); acc]).

Corollary eqns_imp_code_isPR
  : isPR2 eqns_imp_code.
Proof.
  unfold eqns_imp_code. eapply isPR2_primRec; [exact isPR1_id | ]. unfold isPR3. auto 40 with pr.
Defined.

Lemma code_eqns_imp (n : nat) (p : frm L)
  : C.(code_frm) (eqns_imp p n) = eqns_imp_code n (C.(code_frm) p).
Proof.
  induction n as [ | n IH]; [reflexivity | ].
  unfold eqns_imp at 1. simpl nat_rect. fold (eqns_imp p n).
  rewrite C.(code_frm_Imp), C.(code_frm_Eqn), C.(code_trm_Var), C.(code_trm_Var), IH. reflexivity.
Qed.

Definition function_axiom (i : nat) : nat :=
  let n := C.(function_arity) i in
  eqns_imp_code n (C.(mk_eq) (C.(mk_fun) i (vars_even n)) (C.(mk_fun) i (vars_odd n))).

Definition relation_axiom (i : nat) : nat :=
  let n := C.(relation_arity) i in
  eqns_imp_code n (node 8 [C.(mk_rel) i (vars_even n); C.(mk_rel) i (vars_odd n)]).

#[local] Hint Resolve vars_even_isPR vars_odd_isPR eqns_imp_code_isPR : pr.

Corollary function_axiom_isPR
  : isPR1 function_axiom.
Proof.
  unfold isPR1, function_axiom. auto 50 with pr.
Defined.

Corollary relation_axiom_isPR
  : isPR1 relation_axiom.
Proof.
  unfold isPR1, relation_axiom. auto 50 with pr.
Defined.

Lemma function_axiom_spec (f : L.(function_symbols))
  : function_axiom (C.(code_function) f) = C.(code_frm) (Fun_eqAxm f).
Proof.
  unfold function_axiom, Fun_eqAxm. rewrite C.(function_arity_spec).
  rewrite code_eqns_imp. pose proof (code_varcouples (L.(function_arity_table) f)) as EQ.
  destruct (varcouples (L.(function_arity_table) f)) as [ts ts']. simpl in EQ |- *.
  rewrite C.(code_frm_Eqn), C.(code_trm_Fun), C.(code_trm_Fun).
  injection EQ as EQ EQ'. now rewrite EQ, EQ'.
Qed.

Lemma relation_axiom_spec (R : L.(relation_symbols))
  : relation_axiom (C.(code_relation) R) = C.(code_frm) (Rel_eqAxm R).
Proof.
  unfold relation_axiom, Rel_eqAxm. rewrite C.(relation_arity_spec).
  rewrite code_eqns_imp. pose proof (code_varcouples (L.(relation_arity_table) R)) as EQ.
  destruct (varcouples (L.(relation_arity_table) R)) as [ts ts']. simpl in EQ |- *.
  rewrite C.(code_frm_Imp), C.(code_frm_Rel), C.(code_frm_Rel).
  injection EQ as EQ EQ'. now rewrite EQ, EQ'.
Qed.

Definition refl_code : nat :=
  C.(mk_eq) (node 0 [0]) (node 0 [0]).

Definition sym_code : nat :=
  node 8 [C.(mk_eq) (node 0 [0]) (node 0 [1]); C.(mk_eq) (node 0 [1]) (node 0 [0])].

Definition trans_code : nat :=
  node 8 [C.(mk_eq) (node 0 [0]) (node 0 [1]); node 8 [C.(mk_eq) (node 0 [1]) (node 0 [2]); C.(mk_eq) (node 0 [0]) (node 0 [2])]].

(** A logical certificate selects one primitive Hilbert axiom. The only
    unbounded data are the syntax codes and the explicit substitution trace. *)
Definition logical_result (w : nat) : nat :=
  let cp := child w 0 in
  let cq := child w 1 in
  let cr := child w 2 in
  if (tag_of w =? 0) && C.(is_frm_code) cp && C.(is_frm_code) cq then
    res 0 (node 8 [cp; node 8 [cq; cp]])
  else if (tag_of w =? 1) && C.(is_frm_code) cp && C.(is_frm_code) cq && C.(is_frm_code) cr then
    res 0 (node 8 [node 8 [cp; node 8 [cq; cr]]; node 8 [node 8 [cp; cq]; node 8 [cp; cr]]])
  else if (tag_of w =? 2) && C.(is_frm_code) cp && C.(is_frm_code) cq then
    res 0 (node 8 [node 8 [node 7 [cq]; node 7 [cp]]; node 8 [cp; cq]])
  else if (tag_of w =? 3) && C.(is_frm_code) cp && C.(is_trm_code) cr && C.(subst_check) cq cr cp (child w 3) (child w 4) then
    res 0 (node 8 [node 9 [cq; cp]; child w 3])
  else if (tag_of w =? 4) && C.(is_frm_code) cp && (C.(code_is_free) cq cp =? 0) then
    res 0 (node 8 [cp; node 9 [cq; cp]])
  else if (tag_of w =? 5) && C.(is_frm_code) cp && C.(is_frm_code) cq then
    res 0 (node 8 [node 9 [cr; node 8 [cp; cq]]; node 8 [node 9 [cr; cp]; node 9 [cr; cq]]])
  else if tag_of w =? 6 then
    res 0 refl_code
  else if tag_of w =? 7 then
    res 0 sym_code
  else if tag_of w =? 8 then
    res 0 trans_code
  else if (tag_of w =? 9) && C.(function_valid) cp then
    res 0 (function_axiom cp)
  else if (tag_of w =? 10) && C.(relation_valid) cp then
    res 0 (relation_axiom cp)
  else
    0.

#[local] Hint Resolve function_axiom_isPR relation_axiom_isPR isPR2_res isPR1_res_hyps isPR1_res_concl : pr.

Corollary logical_result_isPR
  : isPR1 logical_result.
Proof.
  unfold isPR1, logical_result. auto 70 with pr.
Defined.

Lemma logical_result_sound (w : nat)
  (POS : 0 < logical_result w)
  : exists p : frm L, logical_result w = res 0 (C.(code_frm) p) /\ inhabited (proof [] p).
Proof.
  unfold logical_result in POS |- *. des_ifs; try lia.
  - match goal with H : _ && _ = true |- _ => repeat rewrite andb_true_iff in H; destruct H as ((_ & HP) & HP') end.
    rewrite C.(is_frm_code_spec) in HP, HP'. destruct HP as [p EQ]. destruct HP' as [p' EQ'].
    exists (Imp_frm p (Imp_frm p' p)). split.
    + now rewrite !C.(code_frm_Imp), EQ, EQ'.
    + econs. exact (IMP1 p p').
  - match goal with H : _ && _ = true |- _ => repeat rewrite andb_true_iff in H; destruct H as (((_ & HP) & HP') & HP'') end.
    rewrite C.(is_frm_code_spec) in HP, HP', HP''. destruct HP as [p EQ]. destruct HP' as [p' EQ']. destruct HP'' as [p'' EQ''].
    exists (Imp_frm (Imp_frm p (Imp_frm p' p'')) (Imp_frm (Imp_frm p p') (Imp_frm p p''))). split.
    + now rewrite !C.(code_frm_Imp), EQ, EQ', EQ''.
    + econs. exact (IMP2 p p' p'').
  - match goal with H : _ && _ = true |- _ => repeat rewrite andb_true_iff in H; destruct H as ((_ & HP) & HP') end.
    rewrite C.(is_frm_code_spec) in HP, HP'. destruct HP as [p EQ]. destruct HP' as [p' EQ'].
    exists (Imp_frm (Imp_frm (Neg_frm p') (Neg_frm p)) (Imp_frm p p')). split.
    + now rewrite !C.(code_frm_Imp), !C.(code_frm_Neg), EQ, EQ'.
    + econs. exact (CP p p').
  - match goal with H : _ && _ = true |- _ => repeat rewrite andb_true_iff in H; destruct H as (((_ & HP) & HT) & CHECK) end.
    rewrite C.(is_frm_code_spec) in HP. rewrite C.(is_trm_code_spec) in HT. destruct HP as [p EQ]. destruct HT as [t EQ'].
    rewrite <- EQ, <- EQ' in CHECK. obtain SUB with CHECK by subst_check_sound.
    exists (Imp_frm (All_frm (child w 1) p) (subst_frm (one_subst (child w 1) t) p)). split.
    + now rewrite C.(code_frm_Imp), C.(code_frm_All), EQ, SUB.
    + econs. exact (FA1 p (child w 1) t).
  - match goal with H : _ && _ = true |- _ => repeat rewrite andb_true_iff in H; destruct H as ((_ & HP) & FREE) end.
    rewrite C.(is_frm_code_spec) in HP. destruct HP as [p EQ].
    rewrite <- EQ, C.(code_is_free_spec), Nat.eqb_eq in FREE.
    assert (NOT_FREE : is_not_free_in_frm (child w 1) p).
    { unfold is_not_free_in_frm. destruct (is_free_in_frm (child w 1) p); [discriminate FREE | reflexivity]. }
    exists (Imp_frm p (All_frm (child w 1) p)). split.
    + now rewrite C.(code_frm_Imp), C.(code_frm_All), EQ.
    + econs. exact (FA2 p (child w 1) NOT_FREE).
  - match goal with H : _ && _ = true |- _ => repeat rewrite andb_true_iff in H; destruct H as ((_ & HP) & HP') end.
    rewrite C.(is_frm_code_spec) in HP, HP'. destruct HP as [p EQ]. destruct HP' as [p' EQ'].
    exists (Imp_frm (All_frm (child w 2) (Imp_frm p p')) (Imp_frm (All_frm (child w 2) p) (All_frm (child w 2) p'))). split.
    + now rewrite !C.(code_frm_Imp), !C.(code_frm_All), C.(code_frm_Imp), EQ, EQ'.
    + econs. exact (FA3 p p' (child w 2)).
  - exists (Eqn_frm (Var_trm 0) (Var_trm 0)). split.
    + unfold refl_code. now rewrite C.(code_frm_Eqn), !C.(code_trm_Var).
    + econs. exact EQN_REFL.
  - exists (Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 1) (Var_trm 0))). split.
    + unfold sym_code. now rewrite C.(code_frm_Imp), !C.(code_frm_Eqn), !C.(code_trm_Var).
    + econs. exact EQN_SYM.
  - exists (Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Imp_frm (Eqn_frm (Var_trm 1) (Var_trm 2)) (Eqn_frm (Var_trm 0) (Var_trm 2)))). split.
    + unfold trans_code. now rewrite !C.(code_frm_Imp), !C.(code_frm_Eqn), !C.(code_trm_Var).
    + econs. exact EQN_TRANS.
  - match goal with H : _ && _ = true |- _ => rewrite andb_true_iff in H; destruct H as [_ VALID] end.
    rewrite C.(function_valid_spec) in VALID. destruct VALID as [f EQ].
    exists (Fun_eqAxm f). split.
    + rewrite <- EQ. now rewrite function_axiom_spec.
    + econs. exact (EQN_FUN f).
  - match goal with H : _ && _ = true |- _ => rewrite andb_true_iff in H; destruct H as [_ VALID] end.
    rewrite C.(relation_valid_spec) in VALID. destruct VALID as [R EQ].
    exists (Rel_eqAxm R). split.
    + rewrite <- EQ. now rewrite relation_axiom_spec.
    + econs. exact (EQN_REL R).
Qed.

#[local]
Tactic Notation "logical_node" :=
  unfold logical_result; rewrite tag_of_node; repeat rewrite child_node; cbn [List.nth Nat.eqb andb].

Lemma logical_result_IMP1 (p : frm L) (p' : frm L)
  : logical_result (node 0 [C.(code_frm) p; C.(code_frm) p']) = res 0 (C.(code_frm) (Imp_frm p (Imp_frm p' p))).
Proof.
  logical_node. rewrite !is_frm_code_complete. simpl andb. now rewrite !C.(code_frm_Imp).
Qed.

Lemma logical_result_IMP2 (p : frm L) (p' : frm L) (p'' : frm L)
  : logical_result (node 1 [C.(code_frm) p; C.(code_frm) p'; C.(code_frm) p'']) = res 0 (C.(code_frm) (Imp_frm (Imp_frm p (Imp_frm p' p'')) (Imp_frm (Imp_frm p p') (Imp_frm p p'')))).
Proof.
  logical_node. rewrite !is_frm_code_complete. simpl andb. now rewrite !C.(code_frm_Imp).
Qed.

Lemma logical_result_CP (p : frm L) (p' : frm L)
  : logical_result (node 2 [C.(code_frm) p; C.(code_frm) p']) = res 0 (C.(code_frm) (Imp_frm (Imp_frm (Neg_frm p') (Neg_frm p)) (Imp_frm p p'))).
Proof.
  logical_node. rewrite !is_frm_code_complete. simpl andb. now rewrite !C.(code_frm_Imp), !C.(code_frm_Neg).
Qed.

Lemma logical_result_FA1 (p : frm L) (x : ivar) (t : trm L)
  : exists w : nat, logical_result w = res 0 (C.(code_frm) (Imp_frm (All_frm x p) (subst_frm (one_subst x t) p))).
Proof.
  pose proof (C.(subst_check_complete) x t p) as [tr CHECK].
  exists (node 3 [C.(code_frm) p; x; C.(code_trm) t; C.(code_frm) (subst_frm (one_subst x t) p); tr]).
  logical_node. rewrite is_frm_code_complete, is_trm_code_complete, CHECK. simpl andb. now rewrite C.(code_frm_Imp), C.(code_frm_All).
Qed.

Lemma logical_result_FA2 (p : frm L) (x : ivar)
  (NOT_FREE : is_not_free_in_frm x p)
  : logical_result (node 4 [C.(code_frm) p; x]) = res 0 (C.(code_frm) (Imp_frm p (All_frm x p))).
Proof.
  logical_node. rewrite is_frm_code_complete, C.(code_is_free_spec), NOT_FREE. simpl. now rewrite C.(code_frm_Imp), C.(code_frm_All).
Qed.

Lemma logical_result_FA3 (p : frm L) (p' : frm L) (x : ivar)
  : logical_result (node 5 [C.(code_frm) p; C.(code_frm) p'; x]) = res 0 (C.(code_frm) (Imp_frm (All_frm x (Imp_frm p p')) (Imp_frm (All_frm x p) (All_frm x p')))).
Proof.
  logical_node. rewrite !is_frm_code_complete. simpl andb. now rewrite !C.(code_frm_Imp), !C.(code_frm_All), C.(code_frm_Imp).
Qed.

Lemma logical_result_REFL
  : logical_result (node 6 []) = res 0 (C.(code_frm) (Eqn_frm (Var_trm 0) (Var_trm 0))).
Proof.
  logical_node. unfold refl_code. now rewrite C.(code_frm_Eqn), !C.(code_trm_Var).
Qed.

Lemma logical_result_SYM
  : logical_result (node 7 []) = res 0 (C.(code_frm) (Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 1) (Var_trm 0)))).
Proof.
  logical_node. unfold sym_code. now rewrite C.(code_frm_Imp), !C.(code_frm_Eqn), !C.(code_trm_Var).
Qed.

Lemma logical_result_TRANS
  : logical_result (node 8 []) = res 0 (C.(code_frm) (Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Imp_frm (Eqn_frm (Var_trm 1) (Var_trm 2)) (Eqn_frm (Var_trm 0) (Var_trm 2))))).
Proof.
  logical_node. unfold trans_code. now rewrite !C.(code_frm_Imp), !C.(code_frm_Eqn), !C.(code_trm_Var).
Qed.

Lemma logical_result_FUN (f : L.(function_symbols))
  : logical_result (node 9 [C.(code_function) f]) = res 0 (C.(code_frm) (Fun_eqAxm f)).
Proof.
  logical_node. assert (VALID : C.(function_valid) (C.(code_function) f) = true).
  { rewrite C.(function_valid_spec). now exists f. }
  rewrite VALID. now rewrite function_axiom_spec.
Qed.

Lemma logical_result_REL (R : L.(relation_symbols))
  : logical_result (node 10 [C.(code_relation) R]) = res 0 (C.(code_frm) (Rel_eqAxm R)).
Proof.
  logical_node. assert (VALID : C.(relation_valid) (C.(code_relation) R) = true).
  { rewrite C.(relation_valid_spec). now exists R. }
  rewrite VALID. now rewrite relation_axiom_spec.
Qed.

Variable axiom_check : nat -> nat -> bool.

Definition hyps_free (x : nat) (hs : nat) : bool :=
  lcode_forallb (fun h => fun v => C.(code_is_free) (V.head v) h =? 0) hs (VCons 0 x VNil).

Lemma hyps_free_spec (x : nat) (ps : list (frm L))
  : hyps_free x (encode_list id (List.map C.(code_frm) ps)) = true <-> (forall p : frm L, In p ps -> is_free_in_frm x p = false).
Proof.
  unfold hyps_free. rewrite lcode_forallb_encode. split.
  - intros H p IN. pose proof (in_map C.(code_frm) ps p IN) as IN'. obtain H' with IN' by H.
    simpl V.head in H'. rewrite C.(code_is_free_spec), Nat.eqb_eq in H'.
    destruct (is_free_in_frm x p); [discriminate H' | reflexivity].
  - intros H h IN. rewrite in_map_iff in IN. destruct IN as (p & EQ & IN). subst h.
    simpl V.head. rewrite C.(code_is_free_spec), H; [reflexivity | exact IN].
Qed.

Lemma hyps_free_isPR
  : isPR2 (fun x => fun hs => Nat.b2n (hyps_free x hs)).
Proof.
  unfold isPR2, hyps_free.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (lcode_forallb (fun h => fun v => C.(code_is_free) (V.head v) h =? 0) (V.head w) (V.tail w))) (VCons 1 (v !! FS FZ) (VCons 0 (v !! FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => VCons 1 (v !! FS FZ) (VCons 0 (v !! FZ) VNil)) (h := fun w => Nat.b2n (lcode_forallb (fun h => fun v => C.(code_is_free) (V.head v) h =? 0) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lcode_forallb. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Defined.

Definition rule_AXM (c : nat) (w : nat) : nat :=
  if C.(is_frm_code) c && axiom_check w c then res (lcode_cons c 0) c else 0.

Definition rule_GEN (r : nat) (x : nat) : nat :=
  if (0 <? r) && hyps_free x (res_hyps r) then res (res_hyps r) (node 9 [x; res_concl r]) else 0.

(** The recursive engine has four cases. The separate logical certificate
    evaluator covers all primitive axioms, including symbols outside arithmetic. *)
Definition proof_body (q : nat) (H : nat) : nat :=
  if (tag_of q =? 0) && (arity_of q =? 2) then
    rule_AXM (child q 0) (child q 1)
  else if (tag_of q =? 1) && (arity_of q =? 2) then
    Arith2.rule_MP (hist_get H q (child q 0)) (hist_get H q (child q 1))
  else if (tag_of q =? 2) && (arity_of q =? 2) then
    rule_GEN (hist_get H q (child q 0)) (child q 1)
  else if (tag_of q =? 3) && (arity_of q =? 1) then
    logical_result (child q 0)
  else
    0.

Definition proof_check (q : nat) : nat :=
  cov_rec (n := 0) (fun q => fun H => fun _ => proof_body q H) q VNil.

Corollary proof_check_nil
  : proof_check 0 = 0.
Proof.
  reflexivity.
Qed.

Lemma proof_check_eq (q : nat)
  (POS : 0 < q)
  : proof_check q = if (tag_of q =? 0) && (arity_of q =? 2) then rule_AXM (child q 0) (child q 1) else if (tag_of q =? 1) && (arity_of q =? 2) then Arith2.rule_MP (proof_check (child q 0)) (proof_check (child q 1)) else if (tag_of q =? 2) && (arity_of q =? 2) then rule_GEN (proof_check (child q 0)) (child q 1) else if (tag_of q =? 3) && (arity_of q =? 1) then logical_result (child q 0) else 0.
Proof.
  unfold proof_check at 1. unfold cov_rec. cbv beta. unfold proof_body.
  rewrite !hist_get_child by exact POS. reflexivity.
Qed.

Lemma proof_check_node (tag : nat) (cs : list nat)
  : proof_check (node tag cs) = if (tag =? 0) && (List.length cs =? 2) then rule_AXM (List.nth 0 cs 0) (List.nth 1 cs 0) else if (tag =? 1) && (List.length cs =? 2) then Arith2.rule_MP (proof_check (List.nth 0 cs 0)) (proof_check (List.nth 1 cs 0)) else if (tag =? 2) && (List.length cs =? 2) then rule_GEN (proof_check (List.nth 0 cs 0)) (List.nth 1 cs 0) else if (tag =? 3) && (List.length cs =? 1) then logical_result (List.nth 0 cs 0) else 0.
Proof.
  rewrite proof_check_eq by eapply node_pos. rewrite tag_of_node, arity_of_node. now rewrite !child_node.
Qed.

Corollary proof_check_AXM (c : nat) (w : nat)
  : proof_check (node 0 [c; w]) = rule_AXM c w.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_MP (q : nat) (q' : nat)
  : proof_check (mp_code q q') = Arith2.rule_MP (proof_check q) (proof_check q').
Proof.
  unfold mp_code. rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_GEN (q : nat) (x : nat)
  : proof_check (node 2 [q; x]) = rule_GEN (proof_check q) x.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_LOGIC (w : nat)
  : proof_check (node 3 [w]) = logical_result w.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Section PR_CHECKER.

Variable axiom_check_isPR : isPR2 (fun w => fun c => Nat.b2n (axiom_check w c)).

#[local] Hint Resolve axiom_check_isPR hyps_free_isPR logical_result_isPR Arith2.isPR2_rule_MP : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (axiom_check _ _))) => simple eapply isPR2_compose with (f := fun w => fun c => Nat.b2n (axiom_check w c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (hyps_free _ _))) => simple eapply isPR2_compose with (f := fun x => fun hs => Nat.b2n (hyps_free x hs)) : pr.

Corollary rule_AXM_isPR
  : isPR2 rule_AXM.
Proof.
  unfold isPR2, rule_AXM. auto 30 with pr.
Defined.

Corollary rule_GEN_isPR
  : isPR2 rule_GEN.
Proof.
  unfold isPR2, rule_GEN. auto 30 with pr.
Defined.

#[local] Hint Resolve rule_AXM_isPR rule_GEN_isPR : pr.

Corollary proof_body_isPR
  : isPR2 proof_body.
Proof.
  unfold isPR2, proof_body. auto 40 with pr.
Defined.

Corollary proof_check_isPR
  : isPR1 proof_check.
Proof.
  unfold proof_check. eapply isPR1_cov_rec0. exact proof_body_isPR.
Defined.

End PR_CHECKER.

Definition prf_check (q : nat) (c : nat) : bool :=
  (0 <? proof_check q) && (res_concl (proof_check q) =? c).

Corollary prf_check_isPR
  (PR : isPR2 (fun w => fun c => Nat.b2n (axiom_check w c)))
  : isPR2 (fun q => fun c => Nat.b2n (prf_check q c)).
Proof.
  pose proof (proof_check_isPR PR) as PR'. unfold isPR2, prf_check. auto 30 with pr.
Defined.

Variant valid_result (r : nat) : Prop :=
  | valid_result_intro (ps : list (frm L)) (p : frm L)
    (RESULT : r = res (encode_list id (List.map C.(code_frm) ps)) (C.(code_frm) p))
    (PF : inhabited (proof ps p))
    (AXIOMS : forall h : frm L, In h ps -> exists w : nat, axiom_check w (C.(code_frm) h) = true)
    : valid_result r.

Lemma rule_AXM_sound (c : nat) (w : nat)
  (POS : 0 < rule_AXM c w)
  : valid_result (rule_AXM c w).
Proof.
  unfold rule_AXM in POS |- *. destruct (C.(is_frm_code) c && axiom_check w c) eqn: CHECK; [ | lia].
  rewrite andb_true_iff in CHECK. destruct CHECK as [CODE AX]. rewrite C.(is_frm_code_spec) in CODE. destruct CODE as [p <-].
  eapply valid_result_intro with (ps := [p]) (p := p); [reflexivity | exact (inhabits (AXM p)) | ].
  intros h [<- | []]. now exists w.
Qed.

Lemma rule_MP_sound (r : nat) (r' : nat)
  (VALID : 0 < r -> valid_result r)
  (VALID' : 0 < r' -> valid_result r')
  (POS : 0 < Arith2.rule_MP r r')
  : valid_result (Arith2.rule_MP r r').
Proof.
  unfold Arith2.rule_MP in POS |- *. des_ifs; [ | lia].
  repeat rewrite andb_true_iff in Heq. destruct Heq as ((((POS1 & POS2) & TAG) & ARITY) & EQ).
  rewrite Nat.ltb_lt in POS1, POS2. rewrite Nat.eqb_eq in TAG, ARITY, EQ.
  obtain [ps p RESULT [PF] AXIOMS] with POS1 by VALID. obtain [ps' p' RESULT' [PF'] AXIOMS'] with POS2 by VALID'.
  rewrite RESULT, res_concl_spec in TAG. obtain (p'' & p''' & ->) with TAG by code_frm_imp_inv.
  rewrite RESULT, RESULT', !res_concl_spec, C.(code_frm_Imp), child_node in EQ. simpl List.nth in EQ.
  obtain -> with EQ by code_frm_inj.
  eapply valid_result_intro with (ps := ps ++ ps') (p := p''').
  - rewrite RESULT, RESULT', !res_hyps_spec, !res_concl_spec, C.(code_frm_Imp), child_node.
    simpl List.nth. rewrite map_app, lcode_app_encode. reflexivity.
  - econs. exact (MP ps ps' p' p''' PF PF').
  - intros h IN. rewrite in_app_iff in IN. destruct IN as [IN | IN].
    + eapply AXIOMS. exact IN.
    + eapply AXIOMS'. exact IN.
Qed.

Lemma rule_GEN_sound (r : nat) (x : nat)
  (VALID : 0 < r -> valid_result r)
  (POS : 0 < rule_GEN r x)
  : valid_result (rule_GEN r x).
Proof.
  unfold rule_GEN in POS |- *. des_ifs; [ | lia].
  rewrite andb_true_iff in Heq. destruct Heq as [POS' FREE]. rewrite Nat.ltb_lt in POS'.
  obtain [ps p RESULT [PF] AXIOMS] with POS' by VALID.
  rewrite RESULT, res_hyps_spec, hyps_free_spec in FREE.
  eapply valid_result_intro with (ps := ps) (p := All_frm x p).
  - rewrite RESULT, res_hyps_spec, res_concl_spec, C.(code_frm_All). reflexivity.
  - econs. exact (GEN ps p x FREE PF).
  - exact AXIOMS.
Qed.

Theorem proof_check_sound (q : nat)
  (POS : 0 < proof_check q)
  : valid_result (proof_check q).
Proof.
  revert POS. induction (lt_wf q) as [q _ IH]. intros POS.
  destruct (Nat.eq_dec q 0) as [-> | NE].
  { rewrite proof_check_nil in POS. lia. }
  assert (POS_q : 0 < q) by lia.
  rewrite proof_check_eq in POS |- * by exact POS_q. des_ifs; try lia.
  - eapply rule_AXM_sound. exact POS.
  - eapply rule_MP_sound; [ | | exact POS].
    + eapply IH. eapply child_lt'. exact POS_q.
    + eapply IH. eapply child_lt'. exact POS_q.
  - eapply rule_GEN_sound; [ | exact POS]. eapply IH. eapply child_lt'. exact POS_q.
  - obtain (p & RESULT & PF) with POS by logical_result_sound.
    eapply valid_result_intro with (ps := []) (p := p); [exact RESULT | exact PF | ]. intros h [].
Qed.

Theorem proof_check_complete (ps : list (frm L)) (p : frm L) (PF : proof ps p)
  (AXIOMS : forall h : frm L, In h ps -> exists w : nat, axiom_check w (C.(code_frm) h) = true)
  : exists q : nat, proof_check q = res (encode_list id (List.map C.(code_frm) ps)) (C.(code_frm) p).
Proof.
  revert AXIOMS. induction PF; intros AXIOMS.
  - assert (IN : In p [p]) by now left. obtain [w CHECK] with IN by AXIOMS.
    exists (node 0 [C.(code_frm) p; w]). rewrite proof_check_AXM. unfold rule_AXM.
    rewrite is_frm_code_complete, CHECK. reflexivity.
  - assert (AXIOMS1 : forall h : frm L, In h ps1 -> exists w : nat, axiom_check w (C.(code_frm) h) = true).
    { intros h IN. eapply AXIOMS. rewrite in_app_iff. now left. }
    assert (AXIOMS2 : forall h : frm L, In h ps2 -> exists w : nat, axiom_check w (C.(code_frm) h) = true).
    { intros h IN. eapply AXIOMS. rewrite in_app_iff. now right. }
    obtain [q1 EQ1] with AXIOMS1 by IHPF1. obtain [q2 EQ2] with AXIOMS2 by IHPF2.
    exists (mp_code q1 q2). rewrite proof_check_MP, EQ1, EQ2. unfold Arith2.rule_MP.
    rewrite !ltb_0_res, !res_concl_spec, C.(code_frm_Imp), tag_of_node, arity_of_node, child_node.
    simpl List.length. simpl List.nth. rewrite !Nat.eqb_refl. simpl andb.
    rewrite !res_hyps_spec, child_node. simpl List.nth. now rewrite lcode_app_encode, map_app.
  - obtain [q' EQ] with AXIOMS by IHPF. exists (node 2 [q'; x]). rewrite proof_check_GEN, EQ.
    unfold rule_GEN. rewrite ltb_0_res, res_hyps_spec, res_concl_spec.
    assert (FREE : hyps_free x (encode_list id (List.map C.(code_frm) ps)) = true).
    { rewrite hyps_free_spec. exact NOT_FREE. }
    rewrite FREE. simpl andb. now rewrite C.(code_frm_All).
  - exists (node 3 [node 0 [C.(code_frm) p; C.(code_frm) q]]). rewrite proof_check_LOGIC. exact (logical_result_IMP1 p q).
  - exists (node 3 [node 1 [C.(code_frm) p; C.(code_frm) q; C.(code_frm) r]]). rewrite proof_check_LOGIC. exact (logical_result_IMP2 p q r).
  - exists (node 3 [node 2 [C.(code_frm) p; C.(code_frm) q]]). rewrite proof_check_LOGIC. exact (logical_result_CP p q).
  - pose proof (logical_result_FA1 p x t) as [w CHECK]. exists (node 3 [w]). rewrite proof_check_LOGIC. exact CHECK.
  - exists (node 3 [node 4 [C.(code_frm) p; x]]). rewrite proof_check_LOGIC. eapply logical_result_FA2. exact NOT_FREE.
  - exists (node 3 [node 5 [C.(code_frm) p; C.(code_frm) q; x]]). rewrite proof_check_LOGIC. exact (logical_result_FA3 p q x).
  - exists (node 3 [node 6 []]). rewrite proof_check_LOGIC. exact logical_result_REFL.
  - exists (node 3 [node 7 []]). rewrite proof_check_LOGIC. exact logical_result_SYM.
  - exists (node 3 [node 8 []]). rewrite proof_check_LOGIC. exact logical_result_TRANS.
  - exists (node 3 [node 9 [C.(code_function) f]]). rewrite proof_check_LOGIC. exact (logical_result_FUN f).
  - exists (node 3 [node 10 [C.(code_relation) R]]). rewrite proof_check_LOGIC. exact (logical_result_REL R).
Qed.

Lemma prf_check_sound (q : nat) (c : nat)
  (CHECK : prf_check q c = true)
  : exists ps : list (frm L), exists p : frm L, C.(code_frm) p = c /\ inhabited (proof ps p) /\ (forall h : frm L, In h ps -> exists w : nat, axiom_check w (C.(code_frm) h) = true).
Proof.
  unfold prf_check in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [POS EQ].
  rewrite Nat.ltb_lt in POS. rewrite Nat.eqb_eq in EQ.
  obtain [ps p RESULT PF AXIOMS] with POS by proof_check_sound.
  rewrite RESULT, res_concl_spec in EQ. exists ps, p. now splits.
Qed.

Lemma prf_check_complete (ps : list (frm L)) (p : frm L) (PF : proof ps p)
  (AXIOMS : forall h : frm L, In h ps -> exists w : nat, axiom_check w (C.(code_frm) h) = true)
  : exists q : nat, prf_check q (C.(code_frm) p) = true.
Proof.
  obtain [q EQ] with AXIOMS by proof_check_complete. exists q. unfold prf_check.
  rewrite EQ, ltb_0_res, res_concl_spec, Nat.eqb_refl. reflexivity.
Qed.

End CHECKER.

#[global] Arguments is_trm_code_complete {L} (C) (t).
#[global] Arguments is_frm_code_complete {L} (C) (p).
#[global] Arguments proof_check {L} (C) (axiom_check) (q).
#[global] Arguments prf_check {L} (C) (axiom_check) (q) (c).
#[global] Arguments prf_check_isPR {L} (C) (axiom_check) (PR).
#[global] Arguments proof_check_sound {L} (C) (axiom_check) (q) (POS).
#[global] Arguments proof_check_complete {L} (C) (axiom_check) (ps) (p) (PF) (AXIOMS).
#[global] Arguments prf_check_sound {L} (C) (axiom_check) (q) (c) (CHECK).
#[global] Arguments prf_check_complete {L} (C) (axiom_check) (ps) (p) (PF) (AXIOMS).

#[projections(primitive)]
Record axiomatization {L : language} (C : syntax L) (T : FolTheory.Theory L) : Type :=
  { ax_check : nat -> nat -> bool
  ; ax_check_isPR : isPR2 (fun w => fun c => Nat.b2n (ax_check w c))
  ; ax_check_spec (c : nat)
    : (exists w, ax_check w c = true) <-> (exists p, C.(code_frm) p = c /\ p \in FolTheory.ofTheory T)
  } as A.

#[global] Arguments ax_check {L} {C} {T}.
#[global] Arguments ax_check_isPR {L} {C} {T}.
#[global] Arguments ax_check_spec {L} {C} {T}.

Theorem Proof_theorem {L : language} (C : syntax L) (T : FolTheory.Theory L) (A : axiomatization C T) (p : frm L)
  : FolTheory.ofTheory T ⊢ p <-> (exists q : nat, prf_check C A.(ax_check) q (C.(code_frm) p) = true).
Proof.
  split.
  - intros (ps & INCL & [PF]). eapply prf_check_complete with (ps := ps); [exact PF | ].
    intros h IN. rewrite A.(ax_check_spec). exists h. split; [reflexivity | ].
    eapply INCL. rewrite E.in_fromList_iff. exact IN.
  - intros [q CHECK]. obtain (ps & p' & EQ & PF & AXIOMS) with CHECK by prf_check_sound.
    obtain -> with EQ by code_frm_inj. exists ps. split; [ | exact PF].
    intros h IN. rewrite E.in_fromList_iff in IN. obtain EX with IN by AXIOMS.
    rewrite A.(ax_check_spec) in EX. destruct EX as (p' & EQ' & IN').
    obtain -> with EQ' by code_frm_inj. exact IN'.
Qed.

End FolCoding.
