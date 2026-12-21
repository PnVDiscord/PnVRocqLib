Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Diagonal.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

#[local] Opaque Nat.pow.

(** * [Name.succ_seed] is primitive recursive *)

Definition valid_seedb (m : nat) : bool :=
  bex (fun k => fun v => (10 * 36 ^ k <=? V.head v) && (V.head v <? 36 ^ S k)) (S m) (VCons 0 m VNil).

Lemma valid_seedb_spec (m : nat)
  : valid_seedb m = true <-> valid_seed m.
Proof.
  unfold valid_seedb. rewrite bex_spec. split.
  - intros (k & LT & H). cbv beta in H. simpl V.head in H. rewrite andb_true_iff in H. destruct H as [H1 H2].
    rewrite Nat.leb_le in H1. rewrite Nat.ltb_lt in H2. exists k. split; [exact H1 | exact H2].
  - intros (k & H1 & H2). exists k. split.
    + assert (GT1 : 1 < 36) by lia. pose proof (Nat.pow_gt_lin_r 36 k GT1) as GT. lia.
    + cbv beta. simpl V.head. rewrite andb_true_iff. rewrite Nat.leb_le. rewrite Nat.ltb_lt. split; [exact H1 | exact H2].
Qed.

Definition log36 (m : nat) : nat :=
  bmin (fun k => fun v => V.head v <? 36 ^ S k) (S m) (VCons 0 m VNil).

Lemma log36_upper (m : nat)
  : m < 36 ^ S (log36 m).
Proof.
  unfold log36.
  assert (TRUE : (fun k => fun v => V.head v <? 36 ^ S k) m (VCons 0 m VNil) = true).
  { cbv beta. simpl V.head. rewrite Nat.ltb_lt. assert (GT1 : 1 < 36) by lia. pose proof (Nat.pow_gt_lin_r 36 (S m) GT1) as GT. lia. }
  assert (LT : bmin (fun k => fun v => V.head v <? 36 ^ S k) (S m) (VCons 0 m VNil) < S m).
  { assert (LT_m : m < S m) by lia. pose proof (bmin_min (fun k => fun v => V.head v <? 36 ^ S k) (S m) (VCons 0 m VNil) m LT_m TRUE) as LE. lia. }
  obtain H with LT by bmin_true.
  cbv beta in H. simpl V.head in H. rewrite Nat.ltb_lt in H. exact H.
Qed.

Lemma log36_lower (m : nat)
  (POS : 0 < m)
  : 36 ^ log36 m <= m.
Proof.
  unfold log36. remember (bmin (fun k => fun v => V.head v <? 36 ^ S k) (S m) (VCons 0 m VNil)) as L eqn: E.
  destruct L as [ | k].
  - rewrite Nat.pow_0_r. lia.
  - assert (LT_k : k < bmin (fun k => fun v => V.head v <? 36 ^ S k) (S m) (VCons 0 m VNil)) by lia. obtain F with LT_k by bmin_false.
    simpl in F. rewrite Nat.ltb_ge in F. exact F.
Qed.

Definition succ_seed' (n : nat) : nat :=
  if valid_seedb (S n) then S n else 10 * 36 ^ S (log36 (S n)).

Lemma succ_seed'_spec (n : nat)
  : succ_seed' n = Name.succ_seed n.
Proof.
  unfold succ_seed'. destruct (valid_seedb (S n)) eqn: V.
  - rewrite valid_seedb_spec in V. symmetry. eapply succ_seed_valid. exact V.
  - symmetry. eapply succ_seed_invalid with (L := log36 (S n)).
    + intros VALID. rewrite <- valid_seedb_spec in VALID. congruence.
    + eapply log36_lower. lia.
    + eapply log36_upper.
Qed.

Lemma isPR1_valid_seedb
  : isPR1 (fun m => Nat.b2n (valid_seedb m)).
Proof.
  unfold isPR1, valid_seedb.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (bex (fun k => fun v => (10 * 36 ^ k <=? V.head v) && (V.head v <? 36 ^ S k)) (V.head w) (V.tail w))) (VCons 1 (S (v !! FZ)) (VCons 0 (v !! FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => (VCons 1 (S (v !! FZ)) (VCons 0 (v !! FZ) VNil))) (h := fun w => Nat.b2n (bex (fun k => fun v => (10 * 36 ^ k <=? V.head v) && (V.head v <? 36 ^ S k)) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [exact isPR_succ | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_bex. auto 30 with pr.
  - intros v. reflexivity.
Defined.

Lemma isPR1_log36
  : isPR1 log36.
Proof.
  unfold isPR1, log36.
  eapply isPR_ext with (f := fun v => (fun w => bmin (fun k => fun v => V.head v <? 36 ^ S k) (V.head w) (V.tail w)) (VCons 1 (S (v !! FZ)) (VCons 0 (v !! FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => (VCons 1 (S (v !! FZ)) (VCons 0 (v !! FZ) VNil))) (h := fun w => bmin (fun k => fun v => V.head v <? 36 ^ S k) (V.head w) (V.tail w)).
    + eapply isPRs_cons; [exact isPR_succ | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_bmin. auto 30 with pr.
  - intros v. reflexivity.
Defined.

#[local] Hint Resolve isPR1_valid_seedb isPR1_log36 : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (valid_seedb _))) => simple eapply isPR1_compose with (f := fun m => Nat.b2n (valid_seedb m)) : pr.

Lemma isPR1_succ_seed
  : isPR1 Name.succ_seed.
Proof.
  unfold isPR1. eapply isPR_ext with (f := fun v => succ_seed' (v !! FZ)); [ | exact (fun v => succ_seed'_spec (v !! FZ))].
  unfold succ_seed'. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR1_succ_seed : pr.

(** * Codes of terms and formulae

  A syntax tree is coded as the list code of its tag followed by its children.
  Tags: 0 variable, 1 zero, 2 successor, 3 plus, 4 times, 5 less-than,
  6 equation, 7 negation, 8 implication, 9 universal quantifier.
*)

Definition node (tag : nat) (children : list nat) : nat :=
  lcode_cons tag (encode_list id children).

Definition tag_of : nat -> nat :=
  lcode_hd.

Definition child (c : nat) : nat -> nat :=
  lcode_nth (lcode_tl c).

Definition arity_of (c : nat) : nat :=
  lcode_length (lcode_tl c).

Corollary tag_of_node (tag : nat) (cs : list nat)
  : tag_of (node tag cs) = tag.
Proof.
  unfold tag_of, node. eapply lcode_hd_cons.
Qed.

Corollary child_node (tag : nat) (cs : list nat) (i : nat)
  : child (node tag cs) i = List.nth i cs 0.
Proof.
  unfold child, node. rewrite lcode_tl_cons. eapply lcode_nth_encode.
Qed.

Corollary arity_of_node (tag : nat) (cs : list nat)
  : arity_of (node tag cs) = List.length cs.
Proof.
  unfold arity_of, node. rewrite lcode_tl_cons. eapply lcode_length_encode.
Qed.

Corollary node_pos (tag : nat) (cs : list nat)
  : 0 < node tag cs.
Proof.
  unfold node, lcode_cons. lia.
Qed.

Corollary child_lt (tag : nat) (cs : list nat) (i : nat)
  : child (node tag cs) i < node tag cs.
Proof.
  rewrite child_node. unfold node. pose proof (lcode_nth_le_encode cs i) as LE. pose proof (lcode_cons_gt tag (encode_list id cs)) as LT. lia.
Qed.

Lemma encode_list_inj (xs : list nat) (ys : list nat)
  (EQ : encode_list id xs = encode_list id ys)
  : xs = ys.
Proof.
  revert ys EQ. induction xs as [ | x xs IH]; intros [ | y ys] EQ; simpl in EQ.
  - reflexivity.
  - discriminate EQ.
  - discriminate EQ.
  - injection EQ as EQ. obtain [EQ1 EQ2] with EQ by cpInv_inj. unfold id in EQ1. subst y. f_equal. eapply IH. exact EQ2.
Qed.

Corollary node_inj (tag : nat) (cs : list nat) (tag' : nat) (cs' : list nat)
  (EQ : node tag cs = node tag' cs')
  : tag = tag' /\ cs = cs'.
Proof.
  unfold node in EQ. obtain [EQ1 EQ2] with EQ by lcode_cons_inj. split; [exact EQ1 | ]. eapply encode_list_inj. exact EQ2.
Qed.

Corollary node_surj (c : nat)
  (POS : 0 < c)
  : exists cs : list nat, c = node (tag_of c) cs.
Proof.
  pose proof (lcode_is_list (lcode_tl c)) as [cs EQ]. exists cs. unfold node, tag_of. rewrite <- EQ. symmetry. eapply lcode_cons_hd_tl. exact POS.
Qed.

Corollary isPR2_node2 (tag : nat)
  : isPR2 (fun a => fun b => node tag [a; b]).
Proof.
  unfold isPR2, node. simpl encode_list. auto 30 with pr.
Defined.

Corollary isPR1_node1 (tag : nat)
  : isPR1 (fun a => node tag [a]).
Proof.
  unfold isPR1, node. simpl encode_list. auto 30 with pr.
Defined.

Corollary isPR1_tag_of
  : isPR1 tag_of.
Proof.
  unfold isPR1, tag_of. auto with pr.
Defined.

Corollary isPR2_child
  : isPR2 child.
Proof.
  unfold isPR2, child. auto 30 with pr.
Defined.

Corollary isPR1_arity_of
  : isPR1 arity_of.
Proof.
  unfold isPR1, arity_of. auto with pr.
Defined.

#[local] Hint Resolve isPR2_node2 isPR1_node1 isPR1_tag_of isPR2_child isPR1_arity_of : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_])) => simple eapply isPR1_compose with (f := fun a => node tag [a]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_; _])) => simple eapply isPR2_compose with (f := fun a => fun b => node tag [a; b]) : pr.

Definition fun_tag (f : arith_function_symbols) : nat :=
  match f with
  | Succ_sym => 2
  | Plus_sym => 3
  | Mult_sym => 4
  end.

Fixpoint code_trm (t : trm L_arith) {struct t} : nat :=
  match t with
  | Var_trm x => node 0 [x]
  | Fun_trm f ts => node (fun_tag f) (code_trms ts)
  | Con_trm c => node 1 []
  end
with code_trms {n : nat} (ts : trms L_arith n) {struct ts} : list nat :=
  match ts with
  | O_trms => []
  | S_trms n t ts => code_trm t :: code_trms ts
  end.

Fixpoint code_frm (p : frm L_arith) {struct p} : nat :=
  match p with
  | Rel_frm R ts => node 5 (code_trms ts)
  | Eqn_frm t1 t2 => node 6 [code_trm t1; code_trm t2]
  | Neg_frm p1 => node 7 [code_frm p1]
  | Imp_frm p1 p2 => node 8 [code_frm p1; code_frm p2]
  | All_frm y p1 => node 9 [y; code_frm p1]
  end.

Corollary code_Zero
  : code_trm Zero = node 1 [].
Proof.
  reflexivity.
Qed.

Corollary code_Succ (t : trm L_arith)
  : code_trm (Succ t) = node 2 [code_trm t].
Proof.
  reflexivity.
Qed.

Corollary code_Plus (t1 : trm L_arith) (t2 : trm L_arith)
  : code_trm (Plus t1 t2) = node 3 [code_trm t1; code_trm t2].
Proof.
  reflexivity.
Qed.

Corollary code_Mult (t1 : trm L_arith) (t2 : trm L_arith)
  : code_trm (Mult t1 t2) = node 4 [code_trm t1; code_trm t2].
Proof.
  reflexivity.
Qed.

Corollary code_Lt (t1 : trm L_arith) (t2 : trm L_arith)
  : code_frm (Lt t1 t2) = node 5 [code_trm t1; code_trm t2].
Proof.
  reflexivity.
Qed.

Corollary trms1_inv (ts : trms L_arith 1)
  : exists t : trm L_arith, ts = S_trms 0 t O_trms.
Proof.
  pattern ts. revert ts. apply trms_caseS. intros t ts. pattern ts. revert ts. apply trms_case0. exists t. reflexivity.
Qed.

Corollary trms2_inv (ts : trms L_arith 2)
  : exists t1 : trm L_arith, exists t2 : trm L_arith, ts = S_trms 1 t1 (S_trms 0 t2 O_trms).
Proof.
  pattern ts. revert ts. apply trms_caseS. intros t1 ts. pattern ts. revert ts. apply trms_caseS. intros t2 ts. pattern ts. revert ts. apply trms_case0. exists t1, t2. reflexivity.
Qed.

Fixpoint trms_all {n : nat} (P : trm L_arith -> Prop) (ts : trms L_arith n) {struct ts} : Prop :=
  match ts with
  | O_trms => True
  | S_trms n t ts => P t /\ trms_all P ts
  end.

(** ** Injectivity of the coding *)

Fixpoint code_trm_inj (t : trm L_arith) {struct t}
  : forall t' : trm L_arith, code_trm t = code_trm t' -> t = t'
with code_trms_inj (n : nat) (ts : trms L_arith n) {struct ts}
  : forall ts' : trms L_arith n, code_trms ts = code_trms ts' -> ts = ts'.
Proof.
  - destruct t as [x | f ts | c]; intros [x' | f' ts' | c'] EQ; simpl in EQ; obtain [EQ1 EQ2] with EQ by node_inj.
    + injection EQ2 as EQ2. subst x'. reflexivity.
    + destruct f'; discriminate EQ1.
    + discriminate EQ1.
    + destruct f; discriminate EQ1.
    + destruct f, f'; try discriminate EQ1; apply code_trms_inj in EQ2; subst ts'; reflexivity.
    + destruct f; discriminate EQ1.
    + discriminate EQ1.
    + destruct f'; discriminate EQ1.
    + destruct c, c'. reflexivity.
  - destruct ts as [ | n t ts]; intros ts'.
    + pattern ts'. revert ts'. apply trms_case0. intros _. reflexivity.
    + pattern ts'. revert ts'. apply trms_caseS. intros t' ts' EQ. simpl in EQ. injection EQ as EQ1 EQ2.
      apply code_trm_inj in EQ1. apply code_trms_inj in EQ2. subst t' ts'. reflexivity.
Qed.

Lemma code_frm_inj (p : frm L_arith)
  : forall p' : frm L_arith, code_frm p = code_frm p' -> p = p'.
Proof.
  frm_ind p; intros [R' ts' | t1' t2' | p1' | p1' p2' | y' p1'] EQ; simpl in EQ; obtain [EQ1 EQ2] with EQ by node_inj; try discriminate EQ1.
  - destruct R, R'. apply code_trms_inj in EQ2. subst ts'. reflexivity.
  - injection EQ2 as EQ2 EQ3. apply code_trm_inj in EQ2. apply code_trm_inj in EQ3. subst t1' t2'. reflexivity.
  - injection EQ2 as EQ2. apply IH1 in EQ2. subst p1'. reflexivity.
  - injection EQ2 as EQ2 EQ3. apply IH1 in EQ2. apply IH2 in EQ3. subst p1' p2'. reflexivity.
  - injection EQ2 as EQ2 EQ3. apply IH1 in EQ3. subst y' p1'. reflexivity.
Qed.

(** ** Recursion on codes *)

Corollary child_lt' (c : nat) (i : nat)
  (POS : 0 < c)
  : child c i < c.
Proof.
  unfold child. pose proof (lcode_nth_le (lcode_tl c) i) as LE. obtain LT with POS by lcode_tl_lt'. lia.
Qed.

Corollary hist_get_child (g : nat -> nat -> Vector.t nat 0 -> nat) (c : nat) (i : nat)
  (POS : 0 < c)
  : hist_get (cov_hist g c VNil) c (child c i) = cov_rec g (child c i) VNil.
Proof.
  eapply hist_get_spec. eapply child_lt'. exact POS.
Qed.

Corollary hist_get_child1 (g : nat -> nat -> Vector.t nat 1 -> nat) (c : nat) (i : nat) (z : nat)
  (POS : 0 < c)
  : hist_get (cov_hist g c (VCons 0 z VNil)) c (child c i) = cov_rec g (child c i) (VCons 0 z VNil).
Proof.
  eapply hist_get_spec. eapply child_lt'. exact POS.
Qed.

Lemma isPR1_cov_rec0 (g : nat -> nat -> Vector.t nat 0 -> nat)
  (PR_g : isPR 2 (fun v => g (v !! FZ) (v !! FS FZ) VNil))
  : isPR1 (fun c => cov_rec g c VNil).
Proof.
  unfold isPR1. eapply isPR_ext with (f := fun v => cov_rec g (V.head v) (V.tail v)).
  - eapply isPR_cov_rec. eapply isPR_ext with (f := fun v => g (v !! FZ) (v !! FS FZ) VNil); [exact PR_g | ].
    introVCons a v. revert v. introVCons b v. revert v. introVNil. reflexivity.
  - introVCons a v. revert v. introVNil. reflexivity.
Defined.

Lemma isPR2_cov_rec1 (g : nat -> nat -> Vector.t nat 1 -> nat)
  (PR_g : isPR 3 (fun v => g (v !! FZ) (v !! FS FZ) (VCons 0 (v !! FS (FS FZ)) VNil)))
  : isPR2 (fun c => fun z => cov_rec g c (VCons 0 z VNil)).
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => cov_rec g (V.head v) (V.tail v)).
  - eapply isPR_cov_rec. eapply isPR_ext with (f := fun v => g (v !! FZ) (v !! FS FZ) (VCons 0 (v !! FS (FS FZ)) VNil)); [exact PR_g | ].
    introVCons a v. revert v. introVCons b v. revert v. introVCons z v. revert v. introVNil. reflexivity.
  - introVCons a v. revert v. introVCons z v. revert v. introVNil. reflexivity.
Defined.

(** ** Well-formed codes *)

Definition trm_code_body (c : nat) (H : nat) : nat :=
  if (tag_of c =? 0) && (arity_of c =? 1) then
    1
  else if (tag_of c =? 1) && (arity_of c =? 0) then
    1
  else if (tag_of c =? 2) && (arity_of c =? 1) then
    hist_get H c (child c 0)
  else if ((tag_of c =? 3) || (tag_of c =? 4)) && (arity_of c =? 2) then
    hist_get H c (child c 0) * hist_get H c (child c 1)
  else
    0.

Definition trm_code_val (c : nat) : nat :=
  cov_rec (n := 0) (fun c => fun H => fun _ => trm_code_body c H) c VNil.

Definition is_trm_code (c : nat) : bool :=
  Nat.ltb 0 (trm_code_val c).

Corollary trm_code_val_unfold (c : nat)
  : trm_code_val c = trm_code_body c (cov_hist (n := 0) (fun c => fun H => fun _ => trm_code_body c H) c VNil).
Proof.
  reflexivity.
Qed.

Corollary tag_of_nil
  : tag_of 0 = 0.
Proof.
  exact lcode_hd_nil.
Qed.

Corollary arity_of_nil
  : arity_of 0 = 0.
Proof.
  unfold arity_of. rewrite lcode_tl_nil. exact (lcode_length_encode []).
Qed.

Lemma is_trm_code_sound (c : nat)
  (CODE : is_trm_code c = true)
  : exists t : trm L_arith, code_trm t = c.
Proof.
  revert CODE. induction (lt_wf c) as [c _ IH]. intros CODE.
  unfold is_trm_code in CODE. rewrite Nat.ltb_lt in CODE. rewrite trm_code_val_unfold in CODE. unfold trm_code_body in CODE.
  destruct (Nat.eq_dec c 0) as [EQ | NE].
  { subst c. rewrite tag_of_nil in CODE. rewrite arity_of_nil in CODE. cbn [Nat.eqb andb orb] in CODE. lia. }
  assert (POS : 0 < c) by lia. obtain [cs EQ] with POS by node_surj. remember (tag_of c) as tag eqn: TAG. clear TAG. subst c.
  rewrite arity_of_node in CODE.
  destruct tag as [ | [ | [ | [ | [ | tag]]]]]; cbn [Nat.eqb andb orb] in CODE.
  - destruct cs as [ | x [ | ? ?]]; cbn [List.length Nat.eqb] in CODE; try lia. exists (Var_trm x). reflexivity.
  - destruct cs as [ | ? ?]; cbn [List.length Nat.eqb] in CODE; try lia. exists Zero. reflexivity.
  - destruct cs as [ | c0 [ | ? ?]]; cbn [List.length Nat.eqb] in CODE; try lia.
    rewrite hist_get_child in CODE; [ | eapply node_pos].
    pose proof (child_lt 2 [c0] 0) as LT0. rewrite child_node in LT0, CODE. cbn [List.nth] in LT0, CODE.
    assert (CODE0 : is_trm_code c0 = true).
    { unfold is_trm_code, trm_code_val, trm_code_body. rewrite Nat.ltb_lt. exact CODE. }
    obtain [t0 EQ0] with LT0 CODE0 by IH.
    exists (Succ t0). rewrite code_Succ. rewrite EQ0. reflexivity.
  - destruct cs as [ | c0 [ | c1 [ | ? ?]]]; cbn [List.length Nat.eqb] in CODE; try lia.
    rewrite hist_get_child in CODE; [ | eapply node_pos]. rewrite hist_get_child in CODE; [ | eapply node_pos].
    pose proof (child_lt 3 [c0; c1] 0) as LT0. pose proof (child_lt 3 [c0; c1] 1) as LT1.
    rewrite child_node in LT0, LT1, CODE. rewrite child_node in CODE. cbn [List.nth] in LT0, LT1, CODE.
    assert (CODE0 : is_trm_code c0 = true).
    { unfold is_trm_code, trm_code_val, trm_code_body. rewrite Nat.ltb_lt. nia. }
    assert (CODE1 : is_trm_code c1 = true).
    { unfold is_trm_code, trm_code_val, trm_code_body. rewrite Nat.ltb_lt. nia. }
    obtain [t0 EQ0] with LT0 CODE0 by IH. obtain [t1 EQ1] with LT1 CODE1 by IH.
    exists (Plus t0 t1). rewrite code_Plus. rewrite EQ0. rewrite EQ1. reflexivity.
  - destruct cs as [ | c0 [ | c1 [ | ? ?]]]; cbn [List.length Nat.eqb] in CODE; try lia.
    rewrite hist_get_child in CODE; [ | eapply node_pos]. rewrite hist_get_child in CODE; [ | eapply node_pos].
    pose proof (child_lt 4 [c0; c1] 0) as LT0. pose proof (child_lt 4 [c0; c1] 1) as LT1.
    rewrite child_node in LT0, LT1, CODE. rewrite child_node in CODE. cbn [List.nth] in LT0, LT1, CODE.
    assert (CODE0 : is_trm_code c0 = true).
    { unfold is_trm_code, trm_code_val, trm_code_body. rewrite Nat.ltb_lt. nia. }
    assert (CODE1 : is_trm_code c1 = true).
    { unfold is_trm_code, trm_code_val, trm_code_body. rewrite Nat.ltb_lt. nia. }
    obtain [t0 EQ0] with LT0 CODE0 by IH. obtain [t1 EQ1] with LT1 CODE1 by IH.
    exists (Mult t0 t1). rewrite code_Mult. rewrite EQ0. rewrite EQ1. reflexivity.
  - lia.
Qed.

Corollary trm_code_body_eq (c : nat) (H : nat)
  : trm_code_body c H = if (tag_of c =? 0) && (arity_of c =? 1) then 1 else if (tag_of c =? 1) && (arity_of c =? 0) then 1 else if (tag_of c =? 2) && (arity_of c =? 1) then hist_get H c (child c 0) else if ((tag_of c =? 3) || (tag_of c =? 4)) && (arity_of c =? 2) then hist_get H c (child c 0) * hist_get H c (child c 1) else 0.
Proof.
  reflexivity.
Qed.

Corollary trm_code_val_eq (c : nat)
  (POS : 0 < c)
  : trm_code_val c = if (tag_of c =? 0) && (arity_of c =? 1) then 1 else if (tag_of c =? 1) && (arity_of c =? 0) then 1 else if (tag_of c =? 2) && (arity_of c =? 1) then trm_code_val (child c 0) else if ((tag_of c =? 3) || (tag_of c =? 4)) && (arity_of c =? 2) then trm_code_val (child c 0) * trm_code_val (child c 1) else 0.
Proof.
  rewrite trm_code_val_unfold. rewrite trm_code_body_eq. rewrite hist_get_child; [ | exact POS]. rewrite hist_get_child; [ | exact POS]. reflexivity.
Qed.

Fixpoint is_trm_code_complete (t : trm L_arith) {struct t}
  : is_trm_code (code_trm t) = true
with is_trms_code_complete (n : nat) (ts : trms L_arith n) {struct ts}
  : trms_all (fun t => is_trm_code (code_trm t) = true) ts.
Proof.
  - unfold is_trm_code. rewrite Nat.ltb_lt. destruct t as [x | f ts | c].
    + simpl code_trm. rewrite trm_code_val_eq; [ | eapply node_pos]. rewrite tag_of_node. rewrite arity_of_node. cbn [Nat.eqb andb orb List.length]. lia.
    + pose proof (is_trms_code_complete _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t0 EQ]. subst ts. simpl in IHts. destruct IHts as [IH0 _]. unfold is_trm_code in IH0. rewrite Nat.ltb_lt in IH0.
        cbn [code_trm code_trms fun_tag].
        rewrite trm_code_val_eq; [ | eapply node_pos]. rewrite tag_of_node. rewrite arity_of_node. rewrite child_node. cbn [Nat.eqb andb orb List.length List.nth]. exact IH0.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). unfold is_trm_code in IH0, IH1. rewrite Nat.ltb_lt in IH0, IH1.
        cbn [code_trm code_trms fun_tag].
        rewrite trm_code_val_eq; [ | eapply node_pos]. rewrite tag_of_node. rewrite arity_of_node. rewrite child_node. rewrite child_node. cbn [Nat.eqb andb orb List.length List.nth]. nia.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). unfold is_trm_code in IH0, IH1. rewrite Nat.ltb_lt in IH0, IH1.
        cbn [code_trm code_trms fun_tag].
        rewrite trm_code_val_eq; [ | eapply node_pos]. rewrite tag_of_node. rewrite arity_of_node. rewrite child_node. rewrite child_node. cbn [Nat.eqb andb orb List.length List.nth]. nia.
    + destruct c. cbn [code_trm]. rewrite trm_code_val_eq; [ | eapply node_pos]. rewrite tag_of_node. rewrite arity_of_node. cbn [Nat.eqb andb orb List.length]. lia.
  - destruct ts as [ | n t ts]; simpl.
    + exact I.
    + split; [eapply is_trm_code_complete | eapply is_trms_code_complete].
Qed.

Corollary isPR2_trm_code_body
  : isPR2 trm_code_body.
Proof.
  unfold isPR2, trm_code_body. auto 40 with pr.
Defined.

Corollary isPR1_trm_code_val
  : isPR1 trm_code_val.
Proof.
  unfold trm_code_val. eapply isPR1_cov_rec0. exact isPR2_trm_code_body.
Defined.

#[local] Hint Resolve isPR1_trm_code_val : pr.

Corollary isPR1_is_trm_code
  : isPR1 (fun c => Nat.b2n (is_trm_code c)).
Proof.
  unfold isPR1, is_trm_code. auto 30 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (is_trm_code _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (is_trm_code c)) : pr.
#[local] Hint Resolve isPR1_is_trm_code : pr.

Definition frm_code_body (c : nat) (H : nat) : nat :=
  if ((tag_of c =? 5) || (tag_of c =? 6)) && (arity_of c =? 2) then
    Nat.b2n (is_trm_code (child c 0) && is_trm_code (child c 1))
  else if (tag_of c =? 7) && (arity_of c =? 1) then
    hist_get H c (child c 0)
  else if (tag_of c =? 8) && (arity_of c =? 2) then
    hist_get H c (child c 0) * hist_get H c (child c 1)
  else if (tag_of c =? 9) && (arity_of c =? 2) then
    hist_get H c (child c 1)
  else
    0.

Definition frm_code_val (c : nat) : nat :=
  cov_rec (n := 0) (fun c => fun H => fun _ => frm_code_body c H) c VNil.

Definition is_frm_code (c : nat) : bool :=
  Nat.ltb 0 (frm_code_val c).

Corollary frm_code_body_eq (c : nat) (H : nat)
  : frm_code_body c H = if ((tag_of c =? 5) || (tag_of c =? 6)) && (arity_of c =? 2) then Nat.b2n (is_trm_code (child c 0) && is_trm_code (child c 1)) else if (tag_of c =? 7) && (arity_of c =? 1) then hist_get H c (child c 0) else if (tag_of c =? 8) && (arity_of c =? 2) then hist_get H c (child c 0) * hist_get H c (child c 1) else if (tag_of c =? 9) && (arity_of c =? 2) then hist_get H c (child c 1) else 0.
Proof.
  reflexivity.
Qed.

Lemma frm_code_val_eq (c : nat)
  (POS : 0 < c)
  : frm_code_val c = if ((tag_of c =? 5) || (tag_of c =? 6)) && (arity_of c =? 2) then Nat.b2n (is_trm_code (child c 0) && is_trm_code (child c 1)) else if (tag_of c =? 7) && (arity_of c =? 1) then frm_code_val (child c 0) else if (tag_of c =? 8) && (arity_of c =? 2) then frm_code_val (child c 0) * frm_code_val (child c 1) else if (tag_of c =? 9) && (arity_of c =? 2) then frm_code_val (child c 1) else 0.
Proof.
  unfold frm_code_val at 1. unfold cov_rec. cbv beta. rewrite frm_code_body_eq.
  rewrite hist_get_child; [ | exact POS]. rewrite hist_get_child; [ | exact POS]. reflexivity.
Qed.

Corollary frm_code_val_node (tag : nat) (cs : list nat)
  : frm_code_val (node tag cs) = if ((tag =? 5) || (tag =? 6)) && (List.length cs =? 2) then Nat.b2n (is_trm_code (List.nth 0 cs 0) && is_trm_code (List.nth 1 cs 0)) else if (tag =? 7) && (List.length cs =? 1) then frm_code_val (List.nth 0 cs 0) else if (tag =? 8) && (List.length cs =? 2) then frm_code_val (List.nth 0 cs 0) * frm_code_val (List.nth 1 cs 0) else if (tag =? 9) && (List.length cs =? 2) then frm_code_val (List.nth 1 cs 0) else 0.
Proof.
  rewrite frm_code_val_eq; [ | eapply node_pos]. rewrite tag_of_node. rewrite arity_of_node. repeat rewrite child_node. reflexivity.
Qed.

Corollary frm_code_val_nil
  : frm_code_val 0 = 0.
Proof.
  unfold frm_code_val. unfold cov_rec. cbv beta. rewrite frm_code_body_eq. rewrite tag_of_nil. rewrite arity_of_nil. reflexivity.
Qed.

Lemma frm_code_val_shape (tag : nat) (cs : list nat)
  (CODE : 0 < frm_code_val (node tag cs))
  : (exists c0 : nat, exists c1 : nat, (tag = 5 \/ tag = 6 \/ tag = 8) /\ cs = [c0; c1]) \/ (exists c0 : nat, tag = 7 /\ cs = [c0]) \/ (exists y : nat, exists c1 : nat, tag = 9 /\ cs = [y; c1]).
Proof.
  rewrite frm_code_val_node in CODE.
  destruct tag as [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | tag]]]]]]]]]]; cbn [Nat.eqb andb orb] in CODE; try lia.
  - destruct cs as [ | c0 [ | c1 [ | ? ?]]]; cbn [List.length Nat.eqb] in CODE; try lia. left. exists c0, c1. split; [lia | reflexivity].
  - destruct cs as [ | c0 [ | c1 [ | ? ?]]]; cbn [List.length Nat.eqb] in CODE; try lia. left. exists c0, c1. split; [lia | reflexivity].
  - destruct cs as [ | c0 [ | ? ?]]; cbn [List.length Nat.eqb] in CODE; try lia. right. left. exists c0. split; reflexivity.
  - destruct cs as [ | c0 [ | c1 [ | ? ?]]]; cbn [List.length Nat.eqb] in CODE; try lia. left. exists c0, c1. split; [lia | reflexivity].
  - destruct cs as [ | y [ | c1 [ | ? ?]]]; cbn [List.length Nat.eqb] in CODE; try lia. right. right. exists y, c1. split; reflexivity.
Qed.

Corollary frm_code_val_node5 (c0 : nat) (c1 : nat)
  : frm_code_val (node 5 [c0; c1]) = Nat.b2n (is_trm_code c0 && is_trm_code c1).
Proof.
  rewrite frm_code_val_node. reflexivity.
Qed.

Corollary frm_code_val_node6 (c0 : nat) (c1 : nat)
  : frm_code_val (node 6 [c0; c1]) = Nat.b2n (is_trm_code c0 && is_trm_code c1).
Proof.
  rewrite frm_code_val_node. reflexivity.
Qed.

Corollary frm_code_val_node7 (c0 : nat)
  : frm_code_val (node 7 [c0]) = frm_code_val c0.
Proof.
  rewrite frm_code_val_node. reflexivity.
Qed.

Corollary frm_code_val_node8 (c0 : nat) (c1 : nat)
  : frm_code_val (node 8 [c0; c1]) = frm_code_val c0 * frm_code_val c1.
Proof.
  rewrite frm_code_val_node. reflexivity.
Qed.

Corollary frm_code_val_node9 (y : nat) (c1 : nat)
  : frm_code_val (node 9 [y; c1]) = frm_code_val c1.
Proof.
  rewrite frm_code_val_node. reflexivity.
Qed.

Corollary node_child1 (tag : nat) (a : nat)
  : a < node tag [a].
Proof.
  pose proof (child_lt tag [a] 0) as LT. rewrite child_node in LT. exact LT.
Qed.

Corollary node_child2a (tag : nat) (a : nat) (b : nat)
  : a < node tag [a; b].
Proof.
  pose proof (child_lt tag [a; b] 0) as LT. rewrite child_node in LT. exact LT.
Qed.

Corollary node_child2b (tag : nat) (a : nat) (b : nat)
  : b < node tag [a; b].
Proof.
  pose proof (child_lt tag [a; b] 1) as LT. rewrite child_node in LT. exact LT.
Qed.

Lemma is_frm_code_sound_atomic (tag : nat) (c0 : nat) (c1 : nat)
  (TAG : tag = 5 \/ tag = 6)
  (CODE : 0 < Nat.b2n (is_trm_code c0 && is_trm_code c1))
  : exists p : frm L_arith, code_frm p = node tag [c0; c1].
Proof.
  destruct (is_trm_code c0 && is_trm_code c1) eqn: T01.
  - rewrite andb_true_iff in T01. destruct T01 as [T0 T1].
    obtain [t0 EQ0] with T0 by is_trm_code_sound. obtain [t1 EQ1] with T1 by is_trm_code_sound.
    destruct TAG as [TAG | TAG]; subst tag.
    + exists (Lt t0 t1). rewrite code_Lt. rewrite EQ0. rewrite EQ1. reflexivity.
    + exists (Eqn_frm t0 t1). cbn [code_frm]. rewrite EQ0. rewrite EQ1. reflexivity.
  - cbn [Nat.b2n] in CODE. lia.
Qed.

Lemma is_frm_code_sound (c : nat)
  (CODE : is_frm_code c = true)
  : exists p : frm L_arith, code_frm p = c.
Proof.
  revert CODE. induction (lt_wf c) as [c _ IH]. intros CODE.
  unfold is_frm_code in CODE. rewrite Nat.ltb_lt in CODE.
  destruct (Nat.eq_dec c 0) as [EQ | NE].
  { subst c. rewrite frm_code_val_nil in CODE. lia. }
  assert (POS : 0 < c) by lia. obtain [cs EQ] with POS by node_surj. remember (tag_of c) as tag eqn: TAG. clear TAG. subst c.
  obtain [(c0 & c1 & TAG & EQ) | [(c0 & TAG & EQ) | (y & c1 & TAG & EQ)]] with CODE by frm_code_val_shape; subst cs.
  - destruct TAG as [TAG | [TAG | TAG]]; subst tag.
    + rewrite frm_code_val_node5 in CODE. eapply is_frm_code_sound_atomic; [lia | exact CODE].
    + rewrite frm_code_val_node6 in CODE. eapply is_frm_code_sound_atomic; [lia | exact CODE].
    + rewrite frm_code_val_node8 in CODE.
      pose proof (node_child2a 8 c0 c1) as LT0. pose proof (node_child2b 8 c0 c1) as LT1.
      assert (CODE0 : is_frm_code c0 = true).
      { unfold is_frm_code. rewrite Nat.ltb_lt. nia. }
      assert (CODE1 : is_frm_code c1 = true).
      { unfold is_frm_code. rewrite Nat.ltb_lt. nia. }
      obtain [p0 EQ0] with LT0 CODE0 by IH. obtain [p1 EQ1] with LT1 CODE1 by IH.
      exists (Imp_frm p0 p1). cbn [code_frm]. rewrite EQ0. rewrite EQ1. reflexivity.
  - subst tag. rewrite frm_code_val_node7 in CODE.
    pose proof (node_child1 7 c0) as LT0.
    assert (CODE0 : is_frm_code c0 = true).
    { unfold is_frm_code. rewrite Nat.ltb_lt. exact CODE. }
    obtain [p0 EQ0] with LT0 CODE0 by IH.
    exists (Neg_frm p0). cbn [code_frm]. rewrite EQ0. reflexivity.
  - subst tag. rewrite frm_code_val_node9 in CODE.
    pose proof (node_child2b 9 y c1) as LT1.
    assert (CODE1 : is_frm_code c1 = true).
    { unfold is_frm_code. rewrite Nat.ltb_lt. exact CODE. }
    obtain [p1 EQ1] with LT1 CODE1 by IH.
    exists (All_frm y p1). cbn [code_frm]. rewrite EQ1. reflexivity.
Qed.

Lemma is_frm_code_complete (p : frm L_arith)
  : is_frm_code (code_frm p) = true.
Proof.
  unfold is_frm_code. rewrite Nat.ltb_lt. frm_ind p.
  - destruct R. pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. cbn [code_frm code_trms]. rewrite frm_code_val_node5.
    rewrite is_trm_code_complete. rewrite is_trm_code_complete. simpl. lia.
  - cbn [code_frm]. rewrite frm_code_val_node6. rewrite is_trm_code_complete. rewrite is_trm_code_complete. simpl. lia.
  - cbn [code_frm]. rewrite frm_code_val_node7. exact IH1.
  - cbn [code_frm]. rewrite frm_code_val_node8. nia.
  - cbn [code_frm]. rewrite frm_code_val_node9. exact IH1.
Qed.

Theorem is_frm_code_iff (c : nat)
  : is_frm_code c = true <-> (exists p : frm L_arith, code_frm p = c).
Proof.
  split.
  - eapply is_frm_code_sound.
  - intros [p EQ]. subst c. eapply is_frm_code_complete.
Qed.

Corollary isPR2_frm_code_body
  : isPR2 frm_code_body.
Proof.
  unfold isPR2, frm_code_body. auto 40 with pr.
Defined.

Corollary isPR1_frm_code_val
  : isPR1 frm_code_val.
Proof.
  unfold frm_code_val. eapply isPR1_cov_rec0. exact isPR2_frm_code_body.
Defined.

#[local] Hint Resolve isPR1_frm_code_val : pr.

Corollary isPR1_is_frm_code
  : isPR1 (fun c => Nat.b2n (is_frm_code c)).
Proof.
  unfold isPR1, is_frm_code. auto 30 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (is_frm_code _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (is_frm_code c)) : pr.
#[local] Hint Resolve isPR1_is_frm_code : pr.

(** ** Unfolding lemmas for the opaque syntactic functions *)

Corollary fvs_trm_Var (x : ivar)
  : fvs_trm (@Var_trm L_arith x) = [x].
Proof.
  rewrite fvs_trm_unfold. reflexivity.
Qed.

Corollary fvs_trm_Con (c : arith_constant_symbols)
  : fvs_trm (@Con_trm L_arith c) = [].
Proof.
  rewrite fvs_trm_unfold. reflexivity.
Qed.

Corollary is_free_in_trm_Con (z : ivar) (c : arith_constant_symbols)
  : is_free_in_trm z (@Con_trm L_arith c) = false.
Proof.
  rewrite is_free_in_trm_unfold. reflexivity.
Qed.

Corollary subst_trm_Var' (s : subst L_arith) (x : ivar)
  : subst_trm s (Var_trm x) = s x.
Proof.
  rewrite subst_trm_unfold. reflexivity.
Qed.

Corollary subst_trm_Fun (s : subst L_arith) (f : arith_function_symbols) (ts : trms L_arith (arith_function_arity f))
  : subst_trm s (@Fun_trm L_arith f ts) = @Fun_trm L_arith f (subst_trms s ts).
Proof.
  rewrite subst_trm_unfold. reflexivity.
Qed.

Corollary subst_trm_Con (s : subst L_arith) (c : arith_constant_symbols)
  : subst_trm s (@Con_trm L_arith c) = @Con_trm L_arith c.
Proof.
  rewrite subst_trm_unfold. reflexivity.
Qed.

Corollary subst_trms_S (s : subst L_arith) (n : nat) (t : trm L_arith) (ts : trms L_arith n)
  : subst_trms s (S_trms n t ts) = S_trms n (subst_trm s t) (subst_trms s ts).
Proof.
  rewrite subst_trms_unfold. reflexivity.
Qed.

Lemma fvs_trm_Succ (t : trm L_arith)
  : fvs_trm (Succ t) = fvs_trm t.
Proof.
  rewrite fvs_trm_unfold with (t := Succ t). cbv beta iota delta [Succ].
  rewrite fvs_trms_unfold. cbv beta iota. rewrite fvs_trms_unfold. cbv beta iota. rewrite app_nil_r. reflexivity.
Qed.

Lemma fvs_trm_Plus (t1 : trm L_arith) (t2 : trm L_arith)
  : fvs_trm (Plus t1 t2) = fvs_trm t1 ++ fvs_trm t2.
Proof.
  rewrite fvs_trm_unfold with (t := Plus t1 t2). cbv beta iota delta [Plus].
  rewrite fvs_trms_unfold. cbv beta iota. rewrite fvs_trms_unfold. cbv beta iota. rewrite fvs_trms_unfold. cbv beta iota. rewrite app_nil_r. reflexivity.
Qed.

Lemma fvs_trm_Mult (t1 : trm L_arith) (t2 : trm L_arith)
  : fvs_trm (Mult t1 t2) = fvs_trm t1 ++ fvs_trm t2.
Proof.
  rewrite fvs_trm_unfold with (t := Mult t1 t2). cbv beta iota delta [Mult].
  rewrite fvs_trms_unfold. cbv beta iota. rewrite fvs_trms_unfold. cbv beta iota. rewrite fvs_trms_unfold. cbv beta iota. rewrite app_nil_r. reflexivity.
Qed.

Lemma fvs_frm_Lt (t1 : trm L_arith) (t2 : trm L_arith)
  : fvs_frm (Lt t1 t2) = fvs_trm t1 ++ fvs_trm t2.
Proof.
  unfold Lt. cbn [fvs_frm].
  rewrite fvs_trms_unfold. cbv beta iota. rewrite fvs_trms_unfold. cbv beta iota. rewrite fvs_trms_unfold. cbv beta iota. rewrite app_nil_r. reflexivity.
Qed.

Lemma is_free_in_trm_Plus (z : ivar) (t1 : trm L_arith) (t2 : trm L_arith)
  : is_free_in_trm z (Plus t1 t2) = is_free_in_trm z t1 || is_free_in_trm z t2.
Proof.
  rewrite is_free_in_trm_unfold with (t := Plus t1 t2). cbv beta iota delta [Plus].
  rewrite is_free_in_trms_unfold. cbv beta iota. rewrite is_free_in_trms_unfold. cbv beta iota. rewrite is_free_in_trms_unfold. cbv beta iota. rewrite orb_false_r. reflexivity.
Qed.

Lemma is_free_in_trm_Mult (z : ivar) (t1 : trm L_arith) (t2 : trm L_arith)
  : is_free_in_trm z (Mult t1 t2) = is_free_in_trm z t1 || is_free_in_trm z t2.
Proof.
  rewrite is_free_in_trm_unfold with (t := Mult t1 t2). cbv beta iota delta [Mult].
  rewrite is_free_in_trms_unfold. cbv beta iota. rewrite is_free_in_trms_unfold. cbv beta iota. rewrite is_free_in_trms_unfold. cbv beta iota. rewrite orb_false_r. reflexivity.
Qed.

Lemma is_free_in_frm_Lt (z : ivar) (t1 : trm L_arith) (t2 : trm L_arith)
  : is_free_in_frm z (Lt t1 t2) = is_free_in_trm z t1 || is_free_in_trm z t2.
Proof.
  unfold Lt. cbn [is_free_in_frm].
  rewrite is_free_in_trms_unfold. cbv beta iota. rewrite is_free_in_trms_unfold. cbv beta iota. rewrite is_free_in_trms_unfold. cbv beta iota. rewrite orb_false_r. reflexivity.
Qed.

Lemma subst_trm_Plus (s : subst L_arith) (t1 : trm L_arith) (t2 : trm L_arith)
  : subst_trm s (Plus t1 t2) = Plus (subst_trm s t1) (subst_trm s t2).
Proof.
  rewrite subst_trm_unfold with (t := Plus t1 t2). cbv beta iota delta [Plus].
  rewrite subst_trms_unfold. cbv beta iota. rewrite subst_trms_unfold. cbv beta iota. rewrite subst_trms_unfold. cbv beta iota. reflexivity.
Qed.

Lemma subst_trm_Mult (s : subst L_arith) (t1 : trm L_arith) (t2 : trm L_arith)
  : subst_trm s (Mult t1 t2) = Mult (subst_trm s t1) (subst_trm s t2).
Proof.
  rewrite subst_trm_unfold with (t := Mult t1 t2). cbv beta iota delta [Mult].
  rewrite subst_trms_unfold. cbv beta iota. rewrite subst_trms_unfold. cbv beta iota. rewrite subst_trms_unfold. cbv beta iota. reflexivity.
Qed.

(** ** Free variables of a code *)

Definition fvs_body (c : nat) (H : nat) : nat :=
  if tag_of c =? 0 then
    lcode_cons (child c 0) 0
  else if tag_of c =? 1 then
    0
  else if (tag_of c =? 2) || (tag_of c =? 7) then
    hist_get H c (child c 0)
  else if (tag_of c =? 3) || (tag_of c =? 4) || (tag_of c =? 5) || (tag_of c =? 6) || (tag_of c =? 8) then
    lcode_app (hist_get H c (child c 0)) (hist_get H c (child c 1))
  else if tag_of c =? 9 then
    lcode_remove (child c 0) (hist_get H c (child c 1))
  else
    0.

Definition code_fvs (c : nat) : nat :=
  cov_rec (n := 0) (fun c => fun H => fun _ => fvs_body c H) c VNil.

Corollary fvs_body_eq (c : nat) (H : nat)
  : fvs_body c H = if tag_of c =? 0 then lcode_cons (child c 0) 0 else if tag_of c =? 1 then 0 else if (tag_of c =? 2) || (tag_of c =? 7) then hist_get H c (child c 0) else if (tag_of c =? 3) || (tag_of c =? 4) || (tag_of c =? 5) || (tag_of c =? 6) || (tag_of c =? 8) then lcode_app (hist_get H c (child c 0)) (hist_get H c (child c 1)) else if tag_of c =? 9 then lcode_remove (child c 0) (hist_get H c (child c 1)) else 0.
Proof.
  reflexivity.
Qed.

Lemma code_fvs_node (tag : nat) (cs : list nat)
  : code_fvs (node tag cs) = if tag =? 0 then lcode_cons (List.nth 0 cs 0) 0 else if tag =? 1 then 0 else if (tag =? 2) || (tag =? 7) then code_fvs (List.nth 0 cs 0) else if (tag =? 3) || (tag =? 4) || (tag =? 5) || (tag =? 6) || (tag =? 8) then lcode_app (code_fvs (List.nth 0 cs 0)) (code_fvs (List.nth 1 cs 0)) else if tag =? 9 then lcode_remove (List.nth 0 cs 0) (code_fvs (List.nth 1 cs 0)) else 0.
Proof.
  unfold code_fvs at 1. unfold cov_rec. cbv beta. rewrite fvs_body_eq.
  rewrite hist_get_child; [ | eapply node_pos]. rewrite hist_get_child; [ | eapply node_pos].
  rewrite tag_of_node. repeat rewrite child_node. reflexivity.
Qed.

Fixpoint code_fvs_trm (t : trm L_arith) {struct t}
  : code_fvs (code_trm t) = encode_list id (fvs_trm t)
with code_fvs_trms (n : nat) (ts : trms L_arith n) {struct ts}
  : trms_all (fun t => code_fvs (code_trm t) = encode_list id (fvs_trm t)) ts.
Proof.
  - destruct t as [x | f ts | c].
    + cbn [code_trm]. rewrite code_fvs_node. rewrite fvs_trm_Var. reflexivity.
    + pose proof (code_fvs_trms _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t0 EQ]. subst ts. simpl in IHts. destruct IHts as [IH0 _]. fold (Succ t0).
        rewrite code_Succ. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth]. rewrite IH0. rewrite fvs_trm_Succ. reflexivity.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Plus t0 t1).
        rewrite code_Plus. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth]. rewrite IH0. rewrite IH1. rewrite lcode_app_encode. rewrite fvs_trm_Plus. reflexivity.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Mult t0 t1).
        rewrite code_Mult. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth]. rewrite IH0. rewrite IH1. rewrite lcode_app_encode. rewrite fvs_trm_Mult. reflexivity.
    + destruct c. cbn [code_trm]. rewrite code_fvs_node. rewrite fvs_trm_Con. reflexivity.
  - destruct ts as [ | n t ts]; simpl.
    + exact I.
    + split; [eapply code_fvs_trm | eapply code_fvs_trms].
Qed.

Lemma code_fvs_frm (p : frm L_arith)
  : code_fvs (code_frm p) = encode_list id (fvs_frm p).
Proof.
  frm_ind p.
  - destruct R. pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. fold (Lt t0 t1). rewrite code_Lt. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth].
    rewrite code_fvs_trm. rewrite code_fvs_trm. rewrite lcode_app_encode. rewrite fvs_frm_Lt. reflexivity.
  - cbn [code_frm]. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth]. rewrite code_fvs_trm. rewrite code_fvs_trm. rewrite lcode_app_encode. reflexivity.
  - cbn [code_frm]. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth]. rewrite IH1. reflexivity.
  - cbn [code_frm]. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth]. rewrite IH1. rewrite IH2. rewrite lcode_app_encode. reflexivity.
  - cbn [code_frm]. rewrite code_fvs_node. cbn [Nat.eqb orb List.nth]. rewrite IH1. rewrite lcode_remove_encode with (eq_dec := ivar_hasEqDec). reflexivity.
Qed.

Corollary isPR2_fvs_body
  : isPR2 fvs_body.
Proof.
  unfold isPR2, fvs_body. auto 40 with pr.
Defined.

Corollary isPR1_code_fvs
  : isPR1 code_fvs.
Proof.
  unfold code_fvs. eapply isPR1_cov_rec0. exact isPR2_fvs_body.
Defined.

#[local] Hint Resolve isPR1_code_fvs : pr.

(** ** Freeness of a variable in a code *)

Definition free_body (c : nat) (H : nat) (z : nat) : nat :=
  if tag_of c =? 0 then
    Nat.b2n (child c 0 =? z)
  else if tag_of c =? 1 then
    0
  else if (tag_of c =? 2) || (tag_of c =? 7) then
    hist_get H c (child c 0)
  else if (tag_of c =? 3) || (tag_of c =? 4) || (tag_of c =? 5) || (tag_of c =? 6) || (tag_of c =? 8) then
    Nat.max (hist_get H c (child c 0)) (hist_get H c (child c 1))
  else if tag_of c =? 9 then
    hist_get H c (child c 1) * Nat.b2n (negb (z =? child c 0))
  else
    0.

Definition code_is_free (z : nat) (c : nat) : nat :=
  cov_rec (n := 1) (fun c => fun H => fun v => free_body c H (V.head v)) c (VCons 0 z VNil).

Corollary free_body_eq (c : nat) (H : nat) (z : nat)
  : free_body c H z = if tag_of c =? 0 then Nat.b2n (child c 0 =? z) else if tag_of c =? 1 then 0 else if (tag_of c =? 2) || (tag_of c =? 7) then hist_get H c (child c 0) else if (tag_of c =? 3) || (tag_of c =? 4) || (tag_of c =? 5) || (tag_of c =? 6) || (tag_of c =? 8) then Nat.max (hist_get H c (child c 0)) (hist_get H c (child c 1)) else if tag_of c =? 9 then hist_get H c (child c 1) * Nat.b2n (negb (z =? child c 0)) else 0.
Proof.
  reflexivity.
Qed.

Lemma code_is_free_node (z : nat) (tag : nat) (cs : list nat)
  : code_is_free z (node tag cs) = if tag =? 0 then Nat.b2n (List.nth 0 cs 0 =? z) else if tag =? 1 then 0 else if (tag =? 2) || (tag =? 7) then code_is_free z (List.nth 0 cs 0) else if (tag =? 3) || (tag =? 4) || (tag =? 5) || (tag =? 6) || (tag =? 8) then Nat.max (code_is_free z (List.nth 0 cs 0)) (code_is_free z (List.nth 1 cs 0)) else if tag =? 9 then code_is_free z (List.nth 1 cs 0) * Nat.b2n (negb (z =? List.nth 0 cs 0)) else 0.
Proof.
  unfold code_is_free at 1. unfold cov_rec. cbv beta. rewrite free_body_eq. simpl V.head.
  rewrite hist_get_child1; [ | eapply node_pos]. rewrite hist_get_child1; [ | eapply node_pos].
  rewrite tag_of_node. repeat rewrite child_node. reflexivity.
Qed.

Fixpoint code_is_free_trm (z : nat) (t : trm L_arith) {struct t}
  : code_is_free z (code_trm t) = Nat.b2n (is_free_in_trm z t)
with code_is_free_trms (z : nat) (n : nat) (ts : trms L_arith n) {struct ts}
  : trms_all (fun t => code_is_free z (code_trm t) = Nat.b2n (is_free_in_trm z t)) ts.
Proof.
  - destruct t as [x | f ts | c].
    + cbn [code_trm]. rewrite code_is_free_node. rewrite is_free_in_trm_Var. reflexivity.
    + pose proof (code_is_free_trms z _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t0 EQ]. subst ts. simpl in IHts. destruct IHts as [IH0 _]. fold (Succ t0).
        rewrite code_Succ. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth]. rewrite IH0. rewrite is_free_in_trm_Succ. reflexivity.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Plus t0 t1).
        rewrite code_Plus. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth]. rewrite IH0. rewrite IH1. rewrite is_free_in_trm_Plus. rewrite b2n_orb. reflexivity.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Mult t0 t1).
        rewrite code_Mult. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth]. rewrite IH0. rewrite IH1. rewrite is_free_in_trm_Mult. rewrite b2n_orb. reflexivity.
    + destruct c. cbn [code_trm]. rewrite code_is_free_node. rewrite is_free_in_trm_Con. reflexivity.
  - destruct ts as [ | n t ts]; simpl.
    + exact I.
    + split; [eapply code_is_free_trm | eapply code_is_free_trms].
Qed.

Lemma code_is_free_frm (z : nat) (p : frm L_arith)
  : code_is_free z (code_frm p) = Nat.b2n (is_free_in_frm z p).
Proof.
  frm_ind p.
  - destruct R. pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. fold (Lt t0 t1). rewrite code_Lt. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth].
    rewrite code_is_free_trm. rewrite code_is_free_trm. rewrite is_free_in_frm_Lt. rewrite b2n_orb. reflexivity.
  - cbn [code_frm]. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth]. rewrite code_is_free_trm. rewrite code_is_free_trm. cbn [is_free_in_frm]. rewrite b2n_orb. reflexivity.
  - cbn [code_frm]. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth]. rewrite IH1. reflexivity.
  - cbn [code_frm]. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth]. rewrite IH1. rewrite IH2. cbn [is_free_in_frm]. rewrite b2n_orb. reflexivity.
  - cbn [code_frm]. rewrite code_is_free_node. cbn [Nat.eqb orb List.nth]. rewrite IH1. cbn [is_free_in_frm]. rewrite b2n_andb. reflexivity.
Qed.

Corollary isPR3_free_body
  : isPR3 free_body.
Proof.
  unfold isPR3, free_body. auto 40 with pr.
Defined.

Lemma isPR2_code_is_free
  : isPR2 code_is_free.
Proof.
  unfold code_is_free. eapply isPR2_swap with (f := fun c => fun z => cov_rec (n := 1) (fun c => fun H => fun v => free_body c H (V.head v)) c (VCons 0 z VNil)).
  eapply isPR2_cov_rec1. exact isPR3_free_body.
Defined.

#[local] Hint Resolve isPR2_code_is_free : pr.

Lemma isPR_tail2_head (n : nat)
  : isPR (S (S (S n))) (fun v => V.head (V.tail (V.tail v))).
Proof.
  eapply isPR_ext with (f := fun v => v !! FS (FS FZ)); [eapply isPR_proj | ].
  introVCons x xs. revert xs. introVCons y xs. revert xs. introVCons z xs. reflexivity.
Defined.

Lemma isPR_tail3_head (n : nat)
  : isPR (S (S (S (S n)))) (fun v => V.head (V.tail (V.tail (V.tail v)))).
Proof.
  eapply isPR_ext with (f := fun v => v !! FS (FS (FS FZ))); [eapply isPR_proj | ].
  introVCons x xs. revert xs. introVCons y xs. revert xs. introVCons z xs. revert xs. introVCons w xs. reflexivity.
Defined.

#[local] Hint Resolve isPR_tail2_head isPR_tail3_head : pr.

(** * Substitutions as codes

  A substitution is coded as a list of pairs [cpInv y (code_trm t)]; variables
  not in the list are mapped to themselves.
*)

Definition sigma_lookup (sigma : nat) (z : nat) : nat :=
  lrec (n := 1) (fun v => node 0 [V.head v]) (fun e => fun _ => fun acc => fun v => if cp_fst e =? V.head v then cp_snd e else acc) sigma (VCons 0 z VNil).

Corollary sigma_lookup_nil (z : nat)
  : sigma_lookup 0 z = node 0 [z].
Proof.
  unfold sigma_lookup. rewrite lrec_nil. reflexivity.
Qed.

Corollary sigma_lookup_cons (y : nat) (t : nat) (sigma : nat) (z : nat)
  : sigma_lookup (lcode_cons (cpInv y t) sigma) z = if y =? z then t else sigma_lookup sigma z.
Proof.
  unfold sigma_lookup. rewrite lrec_cons. rewrite cp_fst_spec. rewrite cp_snd_spec. simpl V.head. reflexivity.
Qed.

Definition represents (sigma : nat) (s : subst L_arith) : Prop :=
  forall z : ivar, sigma_lookup sigma z = code_trm (s z).

Corollary represents_nil
  : represents 0 nil_subst.
Proof.
  intros z. rewrite sigma_lookup_nil. reflexivity.
Qed.

Lemma represents_cons (sigma : nat) (s : subst L_arith) (y : ivar) (t : trm L_arith)
  (REP : represents sigma s)
  : represents (lcode_cons (cpInv y (code_trm t)) sigma) (cons_subst y t s).
Proof.
  intros z. rewrite sigma_lookup_cons. destruct (y =? z) eqn: E.
  - rewrite Nat.eqb_eq in E. subst z. rewrite cons_subst_same. reflexivity.
  - rewrite Nat.eqb_neq in E. rewrite cons_subst_other; [eapply REP | congruence].
Qed.

Corollary represents_one (x : ivar) (t : trm L_arith)
  : represents (lcode_cons (cpInv x (code_trm t)) 0) (one_subst x t).
Proof.
  unfold one_subst. eapply represents_cons. eapply represents_nil.
Qed.

Lemma isPR2_sigma_lookup
  : isPR2 sigma_lookup.
Proof.
  unfold isPR2, sigma_lookup.
  eapply isPR_ext with (f := fun v => (fun w => lrec (n := 1) (fun v => node 0 [V.head v]) (fun e => fun _ => fun acc => fun v => if cp_fst e =? V.head v then cp_snd e else acc) (V.head w) (V.tail w)) (VCons 1 (v !! FZ) (VCons 0 (v !! FS FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => VCons 1 (v !! FZ) (VCons 0 (v !! FS FZ) VNil)) (h := fun w => lrec (n := 1) (fun v => node 0 [V.head v]) (fun e => fun _ => fun acc => fun v => if cp_fst e =? V.head v then cp_snd e else acc) (V.head w) (V.tail w)).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lrec.
      * unfold node. simpl encode_list. auto 30 with pr.
      * cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Defined.

#[local] Hint Resolve isPR2_sigma_lookup : pr.

(** ** The fresh variable [chi_frm] on codes *)

Definition code_last_ivar (c : nat) : nat :=
  lcode_max (code_fvs c).

Corollary code_last_ivar_trm (t : trm L_arith)
  : code_last_ivar (code_trm t) = last_ivar_trm t.
Proof.
  unfold code_last_ivar, last_ivar_trm. rewrite code_fvs_trm. eapply lcode_max_encode.
Qed.

Corollary isPR1_code_last_ivar
  : isPR1 code_last_ivar.
Proof.
  unfold isPR1, code_last_ivar. auto with pr.
Defined.

#[local] Hint Resolve isPR1_code_last_ivar : pr.

Definition code_chi (sigma : nat) (c : nat) : nat :=
  Name.succ_seed (lcode_max (lcode_map (fun z => fun v => code_last_ivar (sigma_lookup (V.head v) z)) (code_fvs c) (VCons 0 sigma VNil))).

Corollary chi_frm_eq (s : subst L_arith) (p : frm L_arith)
  : chi_frm s p = Name.succ_seed (maxs (List.map (fun z => last_ivar_trm (s z)) (fvs_frm p))).
Proof.
  reflexivity.
Qed.

Lemma code_chi_spec (sigma : nat) (s : subst L_arith) (p : frm L_arith)
  (REP : represents sigma s)
  : code_chi sigma (code_frm p) = chi_frm s p.
Proof.
  unfold code_chi. rewrite chi_frm_eq. f_equal. rewrite code_fvs_frm. rewrite lcode_map_encode. rewrite lcode_max_encode. f_equal.
  eapply List.map_ext. intros z. simpl V.head. rewrite REP. rewrite code_last_ivar_trm. reflexivity.
Qed.

Lemma isPR2_code_chi
  : isPR2 code_chi.
Proof.
  unfold isPR2, code_chi.
  eapply isPR1_compose with (f := Name.succ_seed) (g := fun v => lcode_max (lcode_map (fun z => fun v => code_last_ivar (sigma_lookup (V.head v) z)) (code_fvs (v !! FS FZ)) (VCons 0 (v !! FZ) VNil))); [exact isPR1_succ_seed | ].
  eapply isPR1_compose with (f := lcode_max) (g := fun v => lcode_map (fun z => fun v => code_last_ivar (sigma_lookup (V.head v) z)) (code_fvs (v !! FS FZ)) (VCons 0 (v !! FZ) VNil)); [exact isPR1_lcode_max | ].
  eapply isPR_ext with (f := fun v => (fun w => lcode_map (fun z => fun v => code_last_ivar (sigma_lookup (V.head v) z)) (V.head w) (V.tail w)) (VCons 1 (code_fvs (v !! FS FZ)) (VCons 0 (v !! FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => VCons 1 (code_fvs (v !! FS FZ)) (VCons 0 (v !! FZ) VNil)) (h := fun w => lcode_map (fun z => fun v => code_last_ivar (sigma_lookup (V.head v) z)) (V.head w) (V.tail w)).
    + eapply isPRs_cons; [auto with pr | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lcode_map. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Defined.

#[local] Hint Resolve isPR2_code_chi : pr.

(** ** Substitution traces

  A trace is a list of entries [(sigma, c, r)] claiming that substituting
  [sigma] into the code [c] gives [r]. The checker verifies every entry
  against the entries for the children, so no recursion with a changing
  substitution is needed.
*)

Definition trace_entry (sigma : nat) (c : nat) (r : nat) : nat :=
  cpInv sigma (cpInv c r).

Definition entry_sigma : nat -> nat :=
  cp_fst.

Definition entry_c (e : nat) : nat :=
  cp_fst (cp_snd e).

Definition entry_r (e : nat) : nat :=
  cp_snd (cp_snd e).

Corollary entry_sigma_spec (sigma : nat) (c : nat) (r : nat)
  : entry_sigma (trace_entry sigma c r) = sigma.
Proof.
  unfold entry_sigma, trace_entry. eapply cp_fst_spec.
Qed.

Corollary entry_c_spec (sigma : nat) (c : nat) (r : nat)
  : entry_c (trace_entry sigma c r) = c.
Proof.
  unfold entry_c, trace_entry. rewrite cp_snd_spec. eapply cp_fst_spec.
Qed.

Corollary entry_r_spec (sigma : nat) (c : nat) (r : nat)
  : entry_r (trace_entry sigma c r) = r.
Proof.
  unfold entry_r, trace_entry. rewrite cp_snd_spec. eapply cp_snd_spec.
Qed.

Definition has_entry (tr : nat) (sigma : nat) (c : nat) (r : nat) : bool :=
  lcode_memb (trace_entry sigma c r) tr.

Corollary has_entry_encode (es : list nat) (sigma : nat) (c : nat) (r : nat)
  : has_entry (encode_list id es) sigma c r = true <-> In (trace_entry sigma c r) es.
Proof.
  unfold has_entry. now rewrite <- lcode_memb_encode.
Qed.

Definition result_shape (r : nat) (tag : nat) (ar : nat) : bool :=
  (0 <? r) && (tag_of r =? tag) && (arity_of r =? ar).

Lemma result_shape1 (r : nat) (tag : nat)
  (SHAPE : result_shape r tag 1 = true)
  : exists r0 : nat, r = node tag [r0].
Proof.
  unfold result_shape in SHAPE. rewrite andb_true_iff in SHAPE. rewrite andb_true_iff in SHAPE. destruct SHAPE as [[POS TAG] AR].
  rewrite Nat.ltb_lt in POS. rewrite Nat.eqb_eq in TAG. rewrite Nat.eqb_eq in AR.
  obtain [cs EQ] with POS by node_surj. rewrite TAG in EQ. rewrite EQ in AR. rewrite arity_of_node in AR.
  destruct cs as [ | r0 [ | ? ?]]; simpl in AR; try discriminate AR. exists r0. exact EQ.
Qed.

Lemma result_shape2 (r : nat) (tag : nat)
  (SHAPE : result_shape r tag 2 = true)
  : exists r0 : nat, exists r1 : nat, r = node tag [r0; r1].
Proof.
  unfold result_shape in SHAPE. rewrite andb_true_iff in SHAPE. rewrite andb_true_iff in SHAPE. destruct SHAPE as [[POS TAG] AR].
  rewrite Nat.ltb_lt in POS. rewrite Nat.eqb_eq in TAG. rewrite Nat.eqb_eq in AR.
  obtain [cs EQ] with POS by node_surj. rewrite TAG in EQ. rewrite EQ in AR. rewrite arity_of_node in AR.
  destruct cs as [ | r0 [ | r1 [ | ? ?]]]; simpl in AR; try discriminate AR. exists r0, r1. exact EQ.
Qed.

Lemma result_shape_node (tag : nat) (cs : list nat)
  : result_shape (node tag cs) tag (List.length cs) = true.
Proof.
  unfold result_shape. rewrite tag_of_node. rewrite arity_of_node. rewrite Nat.eqb_refl. rewrite Nat.eqb_refl.
  pose proof (node_pos tag cs) as POS. rewrite <- Nat.ltb_lt in POS. rewrite POS. reflexivity.
Qed.

Definition entry_ok' (tr : nat) (sigma : nat) (c : nat) (r : nat) : bool :=
  if tag_of c =? 0 then
    r =? sigma_lookup sigma (child c 0)
  else if tag_of c =? 1 then
    r =? c
  else if (tag_of c =? 2) || (tag_of c =? 7) then
    (arity_of c =? 1) && result_shape r (tag_of c) 1 && has_entry tr sigma (child c 0) (child r 0)
  else if (tag_of c =? 3) || (tag_of c =? 4) || (tag_of c =? 5) || (tag_of c =? 6) || (tag_of c =? 8) then
    (arity_of c =? 2) && result_shape r (tag_of c) 2 && has_entry tr sigma (child c 0) (child r 0) && has_entry tr sigma (child c 1) (child r 1)
  else if tag_of c =? 9 then
    (arity_of c =? 2) && result_shape r 9 2 && (child r 0 =? code_chi sigma c) && has_entry tr (lcode_cons (cpInv (child c 0) (node 0 [child r 0])) sigma) (child c 1) (child r 1)
  else
    false.

Definition entry_ok (tr : nat) (e : nat) : bool :=
  entry_ok' tr (entry_sigma e) (entry_c e) (entry_r e).

Corollary entry_ok_entry (tr : nat) (sigma : nat) (c : nat) (r : nat)
  : entry_ok tr (trace_entry sigma c r) = entry_ok' tr sigma c r.
Proof.
  unfold entry_ok. rewrite entry_sigma_spec. rewrite entry_c_spec. rewrite entry_r_spec. reflexivity.
Qed.

Corollary entry_ok'_node (tr : nat) (sigma : nat) (tag : nat) (cs : list nat) (r : nat)
  : entry_ok' tr sigma (node tag cs) r = if tag =? 0 then r =? sigma_lookup sigma (List.nth 0 cs 0) else if tag =? 1 then r =? node tag cs else if (tag =? 2) || (tag =? 7) then (List.length cs =? 1) && result_shape r tag 1 && has_entry tr sigma (List.nth 0 cs 0) (child r 0) else if (tag =? 3) || (tag =? 4) || (tag =? 5) || (tag =? 6) || (tag =? 8) then (List.length cs =? 2) && result_shape r tag 2 && has_entry tr sigma (List.nth 0 cs 0) (child r 0) && has_entry tr sigma (List.nth 1 cs 0) (child r 1) else if tag =? 9 then (List.length cs =? 2) && result_shape r 9 2 && (child r 0 =? code_chi sigma (node tag cs)) && has_entry tr (lcode_cons (cpInv (List.nth 0 cs 0) (node 0 [child r 0])) sigma) (List.nth 1 cs 0) (child r 1) else false.
Proof.
  unfold entry_ok'. rewrite tag_of_node. rewrite arity_of_node. repeat rewrite child_node. reflexivity.
Qed.

Definition trace_ok (tr : nat) : bool :=
  lcode_forallb (fun e => fun v => entry_ok (V.head v) e) tr (VCons 0 tr VNil).

Corollary trace_ok_encode (es : list nat)
  : trace_ok (encode_list id es) = true <-> (forall e : nat, In e es -> entry_ok (encode_list id es) e = true).
Proof.
  unfold trace_ok. rewrite lcode_forallb_encode. simpl V.head. reflexivity.
Qed.

Definition subst_check (sigma : nat) (c : nat) (r : nat) (tr : nat) : bool :=
  trace_ok tr && has_entry tr sigma c r.

Corollary isPR4_has_entry
  : isPR4 (fun tr => fun sigma => fun c => fun r => Nat.b2n (has_entry tr sigma c r)).
Proof.
  unfold isPR4, has_entry, trace_entry. auto 30 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (has_entry _ _ _ _))) => simple eapply isPR4_compose with (f := fun tr => fun sigma => fun c => fun r => Nat.b2n (has_entry tr sigma c r)) : pr.
#[local] Hint Resolve isPR4_has_entry : pr.

Corollary isPR3_result_shape
  : isPR3 (fun r => fun tag => fun ar => Nat.b2n (result_shape r tag ar)).
Proof.
  unfold isPR3, result_shape. auto 30 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (result_shape _ _ _))) => simple eapply isPR3_compose with (f := fun r => fun tag => fun ar => Nat.b2n (result_shape r tag ar)) : pr.
#[local] Hint Resolve isPR3_result_shape : pr.

Lemma isPR_b2n_if (n : nat) (b : Vector.t nat n -> bool) (f : Vector.t nat n -> bool) (g : Vector.t nat n -> bool)
  (PR_b : isPR n (fun xs => Nat.b2n (b xs)))
  (PR_f : isPR n (fun xs => Nat.b2n (f xs)))
  (PR_g : isPR n (fun xs => Nat.b2n (g xs)))
  : isPR n (fun xs => Nat.b2n (if b xs then f xs else g xs)).
Proof.
  eapply isPR_ext with (f := fun xs => if b xs then Nat.b2n (f xs) else Nat.b2n (g xs)).
  - eapply isPR_if with (b := b) (f := fun xs => Nat.b2n (f xs)) (g := fun xs => Nat.b2n (g xs)); [exact PR_b | exact PR_f | exact PR_g].
  - intros xs. destruct (b xs); reflexivity.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (if _ then _ else _))) => simple eapply isPR_b2n_if : pr.

Corollary isPR4_entry_ok'
  : isPR4 (fun tr => fun sigma => fun c => fun r => Nat.b2n (entry_ok' tr sigma c r)).
Proof.
  unfold isPR4, entry_ok'. auto 40 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (entry_ok' _ _ _ _))) => simple eapply isPR4_compose with (f := fun tr => fun sigma => fun c => fun r => Nat.b2n (entry_ok' tr sigma c r)) : pr.
#[local] Hint Resolve isPR4_entry_ok' : pr.

Corollary isPR1_entry_sigma
  : isPR1 entry_sigma.
Proof.
  unfold isPR1, entry_sigma. auto with pr.
Defined.

Corollary isPR1_entry_c
  : isPR1 entry_c.
Proof.
  unfold isPR1, entry_c. auto with pr.
Defined.

Corollary isPR1_entry_r
  : isPR1 entry_r.
Proof.
  unfold isPR1, entry_r. auto with pr.
Defined.

#[local] Hint Resolve isPR1_entry_sigma isPR1_entry_c isPR1_entry_r : pr.

Corollary isPR2_entry_ok
  : isPR2 (fun tr => fun e => Nat.b2n (entry_ok tr e)).
Proof.
  unfold isPR2, entry_ok. auto 30 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (entry_ok _ _))) => simple eapply isPR2_compose with (f := fun tr => fun e => Nat.b2n (entry_ok tr e)) : pr.
#[local] Hint Resolve isPR2_entry_ok : pr.

Lemma isPR1_trace_ok
  : isPR1 (fun tr => Nat.b2n (trace_ok tr)).
Proof.
  unfold isPR1, trace_ok.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (lcode_forallb (fun e => fun v => entry_ok (V.head v) e) (V.head w) (V.tail w))) (VCons 1 (v !! FZ) (VCons 0 (v !! FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => VCons 1 (v !! FZ) (VCons 0 (v !! FZ) VNil)) (h := fun w => Nat.b2n (lcode_forallb (fun e => fun v => entry_ok (V.head v) e) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lcode_forallb. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (trace_ok _))) => simple eapply isPR1_compose with (f := fun tr => Nat.b2n (trace_ok tr)) : pr.
#[local] Hint Resolve isPR1_trace_ok : pr.

Corollary isPR4_subst_check
  : isPR4 (fun sigma => fun c => fun r => fun tr => Nat.b2n (subst_check sigma c r tr)).
Proof.
  unfold isPR4, subst_check. auto 30 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (subst_check _ _ _ _))) => simple eapply isPR4_compose with (f := fun sigma => fun c => fun r => fun tr => Nat.b2n (subst_check sigma c r tr)) : pr.
#[local] Hint Resolve isPR4_subst_check : pr.

(** ** Soundness of the trace checker *)

Corollary entry_ok'_Var (tr : nat) (sigma : nat) (x : nat) (r : nat)
  : entry_ok' tr sigma (node 0 [x]) r = (r =? sigma_lookup sigma x).
Proof.
  rewrite entry_ok'_node. reflexivity.
Qed.

Corollary entry_ok'_Zero (tr : nat) (sigma : nat) (r : nat)
  : entry_ok' tr sigma (node 1 []) r = (r =? node 1 []).
Proof.
  rewrite entry_ok'_node. reflexivity.
Qed.

Corollary entry_ok'_un (tr : nat) (sigma : nat) (tag : nat) (c0 : nat) (r : nat)
  (TAG : tag = 2 \/ tag = 7)
  : entry_ok' tr sigma (node tag [c0]) r = result_shape r tag 1 && has_entry tr sigma c0 (child r 0).
Proof.
  destruct TAG as [EQ | EQ]; subst tag; rewrite entry_ok'_node; reflexivity.
Qed.

Corollary entry_ok'_bin (tr : nat) (sigma : nat) (tag : nat) (c0 : nat) (c1 : nat) (r : nat)
  (TAG : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  : entry_ok' tr sigma (node tag [c0; c1]) r = result_shape r tag 2 && has_entry tr sigma c0 (child r 0) && has_entry tr sigma c1 (child r 1).
Proof.
  destruct TAG as [EQ | [EQ | [EQ | [EQ | EQ]]]]; subst tag; rewrite entry_ok'_node; reflexivity.
Qed.

Corollary entry_ok'_All (tr : nat) (sigma : nat) (y : nat) (c1 : nat) (r : nat)
  : entry_ok' tr sigma (node 9 [y; c1]) r = result_shape r 9 2 && (child r 0 =? code_chi sigma (node 9 [y; c1])) && has_entry tr (lcode_cons (cpInv y (node 0 [child r 0])) sigma) c1 (child r 1).
Proof.
  rewrite entry_ok'_node. reflexivity.
Qed.

Corollary subst_frm_Eqn (s : subst L_arith) (t1 : trm L_arith) (t2 : trm L_arith)
  : subst_frm s (Eqn_frm t1 t2) = Eqn_frm (subst_trm s t1) (subst_trm s t2).
Proof.
  reflexivity.
Qed.

Corollary subst_frm_Neg (s : subst L_arith) (p1 : frm L_arith)
  : subst_frm s (Neg_frm p1) = Neg_frm (subst_frm s p1).
Proof.
  reflexivity.
Qed.

Corollary subst_frm_Imp (s : subst L_arith) (p1 : frm L_arith) (p2 : frm L_arith)
  : subst_frm s (Imp_frm p1 p2) = Imp_frm (subst_frm s p1) (subst_frm s p2).
Proof.
  reflexivity.
Qed.

Corollary subst_frm_All (s : subst L_arith) (y : ivar) (p1 : frm L_arith)
  : subst_frm s (All_frm y p1) = All_frm (chi_frm s (All_frm y p1)) (subst_frm (cons_subst y (Var_trm (chi_frm s (All_frm y p1))) s) p1).
Proof.
  reflexivity.
Qed.

Fixpoint subst_trace_sound_trm (es : list nat) (t : trm L_arith) (OK : forall e : nat, In e es -> entry_ok (encode_list id es) e = true) {struct t}
  : forall sigma : nat, forall s : subst L_arith, forall r : nat, represents sigma s -> In (trace_entry sigma (code_trm t) r) es -> r = code_trm (subst_trm s t)
with subst_trace_sound_trms (es : list nat) (n : nat) (ts : trms L_arith n) (OK : forall e : nat, In e es -> entry_ok (encode_list id es) e = true) {struct ts}
  : trms_all (fun t => forall sigma : nat, forall s : subst L_arith, forall r : nat, represents sigma s -> In (trace_entry sigma (code_trm t) r) es -> r = code_trm (subst_trm s t)) ts.
Proof.
  - intros sigma s r REP IN. obtain E with IN by OK. rewrite entry_ok_entry in E. destruct t as [x | f ts | c].
    + cbn [code_trm] in E. rewrite entry_ok'_Var in E. rewrite Nat.eqb_eq in E. rewrite subst_trm_Var'. rewrite <- REP. exact E.
    + pose proof (subst_trace_sound_trms es _ ts OK) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t0 EQ]. subst ts. simpl in IHts. destruct IHts as [IH0 _]. fold (Succ t0) in E |- *.
        rewrite code_Succ in E. rewrite entry_ok'_un in E; [ | lia]. rewrite andb_true_iff in E. destruct E as [SHAPE HAS].
        obtain [r0 EQ] with SHAPE by result_shape1. subst r. rewrite child_node in HAS. cbn [List.nth] in HAS.
        rewrite has_entry_encode in HAS. obtain EQ0 with REP HAS by IH0. subst r0.
        rewrite subst_trm_Succ. rewrite code_Succ. reflexivity.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Plus t0 t1) in E |- *.
        rewrite code_Plus in E. rewrite entry_ok'_bin in E; [ | lia]. rewrite andb_true_iff in E. rewrite andb_true_iff in E. destruct E as [[SHAPE HAS0] HAS1].
        obtain (r0 & r1 & EQ) with SHAPE by result_shape2. subst r. rewrite child_node in HAS0, HAS1. cbn [List.nth] in HAS0, HAS1.
        rewrite has_entry_encode in HAS0, HAS1. obtain EQ0 with REP HAS0 by IH0. obtain EQ1 with REP HAS1 by IH1. subst r0 r1.
        rewrite subst_trm_Plus. rewrite code_Plus. reflexivity.
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Mult t0 t1) in E |- *.
        rewrite code_Mult in E. rewrite entry_ok'_bin in E; [ | lia]. rewrite andb_true_iff in E. rewrite andb_true_iff in E. destruct E as [[SHAPE HAS0] HAS1].
        obtain (r0 & r1 & EQ) with SHAPE by result_shape2. subst r. rewrite child_node in HAS0, HAS1. cbn [List.nth] in HAS0, HAS1.
        rewrite has_entry_encode in HAS0, HAS1. obtain EQ0 with REP HAS0 by IH0. obtain EQ1 with REP HAS1 by IH1. subst r0 r1.
        rewrite subst_trm_Mult. rewrite code_Mult. reflexivity.
    + destruct c. cbn [code_trm] in E. rewrite entry_ok'_Zero in E. rewrite Nat.eqb_eq in E. rewrite subst_trm_Con. exact E.
  - destruct ts as [ | n t ts]; simpl.
    + exact I.
    + split; [exact (subst_trace_sound_trm es t OK) | exact (subst_trace_sound_trms es n ts OK)].
Qed.

Lemma subst_trace_sound_frm (es : list nat) (p : frm L_arith)
  (OK : forall e : nat, In e es -> entry_ok (encode_list id es) e = true)
  : forall sigma : nat, forall s : subst L_arith, forall r : nat, represents sigma s -> In (trace_entry sigma (code_frm p) r) es -> r = code_frm (subst_frm s p).
Proof.
  frm_ind p; intros sigma s r REP IN; obtain E with IN by OK; rewrite entry_ok_entry in E.
  - destruct R. pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. fold (Lt t0 t1) in E |- *. rewrite code_Lt in E.
    rewrite entry_ok'_bin in E; [ | lia]. rewrite andb_true_iff in E. rewrite andb_true_iff in E. destruct E as [[SHAPE HAS0] HAS1].
    obtain (r0 & r1 & EQ) with SHAPE by result_shape2. subst r. rewrite child_node in HAS0, HAS1. cbn [List.nth] in HAS0, HAS1. rewrite has_entry_encode in HAS0, HAS1.
    obtain EQ0 with OK REP HAS0 by subst_trace_sound_trm. obtain EQ1 with OK REP HAS1 by subst_trace_sound_trm. subst r0 r1.
    rewrite subst_frm_Lt. rewrite code_Lt. reflexivity.
  - cbn [code_frm] in E. rewrite entry_ok'_bin in E; [ | lia]. rewrite andb_true_iff in E. rewrite andb_true_iff in E. destruct E as [[SHAPE HAS0] HAS1].
    obtain (r0 & r1 & EQ) with SHAPE by result_shape2. subst r. rewrite child_node in HAS0, HAS1. cbn [List.nth] in HAS0, HAS1. rewrite has_entry_encode in HAS0, HAS1.
    obtain EQ0 with OK REP HAS0 by subst_trace_sound_trm. obtain EQ1 with OK REP HAS1 by subst_trace_sound_trm. subst r0 r1.
    rewrite subst_frm_Eqn. cbn [code_frm]. reflexivity.
  - cbn [code_frm] in E. rewrite entry_ok'_un in E; [ | lia]. rewrite andb_true_iff in E. destruct E as [SHAPE HAS].
    obtain [r0 EQ] with SHAPE by result_shape1. subst r. rewrite child_node in HAS. cbn [List.nth] in HAS. rewrite has_entry_encode in HAS.
    obtain EQ0 with REP HAS by IH1. subst r0. rewrite subst_frm_Neg. cbn [code_frm]. reflexivity.
  - cbn [code_frm] in E. rewrite entry_ok'_bin in E; [ | lia]. rewrite andb_true_iff in E. rewrite andb_true_iff in E. destruct E as [[SHAPE HAS0] HAS1].
    obtain (r0 & r1 & EQ) with SHAPE by result_shape2. subst r. rewrite child_node in HAS0, HAS1. cbn [List.nth] in HAS0, HAS1. rewrite has_entry_encode in HAS0, HAS1.
    obtain EQ0 with REP HAS0 by IH1. obtain EQ1 with REP HAS1 by IH2. subst r0 r1.
    rewrite subst_frm_Imp. cbn [code_frm]. reflexivity.
  - cbn [code_frm] in E. rewrite entry_ok'_All in E. rewrite andb_true_iff in E. rewrite andb_true_iff in E. destruct E as [[SHAPE CHI] HAS].
    obtain (r0 & r1 & EQ) with SHAPE by result_shape2. subst r. rewrite child_node in CHI, HAS. rewrite child_node in HAS. cbn [List.nth] in CHI, HAS.
    rewrite Nat.eqb_eq in CHI. change (node 9 [y; code_frm p1]) with (code_frm (All_frm y p1)) in CHI. rewrite code_chi_spec with (s := s) in CHI; [ | exact REP]. subst r0.
    rewrite has_entry_encode in HAS.
    pose proof (represents_cons sigma s y (Var_trm (chi_frm s (All_frm y p1))) REP) as REP'. obtain EQ1 with REP' HAS by IH1. subst r1.
    rewrite subst_frm_All. cbn [code_frm]. reflexivity.
Qed.

(** ** Construction of traces *)

Section TERM_TRACE.

Context (s : subst L_arith) (sigma : nat).

Fixpoint trm_trace (t : trm L_arith) {struct t} : list nat :=
  trace_entry sigma (code_trm t) (code_trm (subst_trm s t)) :: (
    match t with
    | Var_trm _ => []
    | Fun_trm f ts => trms_trace ts
    | Con_trm _ => []
    end
  )
with trms_trace {n : nat} (ts : trms L_arith n) {struct ts} : list nat :=
  match ts with
  | O_trms => []
  | S_trms n t ts => trm_trace t ++ trms_trace ts
  end.

End TERM_TRACE.

Fixpoint frm_trace (s : subst L_arith) (sigma : nat) (p : frm L_arith) {struct p} : list nat :=
  trace_entry sigma (code_frm p) (code_frm (subst_frm s p)) :: (
    match p with
    | Rel_frm R ts => trms_trace s sigma ts
    | Eqn_frm t1 t2 => trm_trace s sigma t1 ++ trm_trace s sigma t2
    | Neg_frm p1 => frm_trace s sigma p1
    | Imp_frm p1 p2 => frm_trace s sigma p1 ++ frm_trace s sigma p2
    | All_frm y p1 => frm_trace (cons_subst y (Var_trm (chi_frm s (All_frm y p1))) s) (lcode_cons (cpInv y (node 0 [chi_frm s (All_frm y p1)])) sigma) p1
    end
  ).

Corollary trm_trace_head (s : subst L_arith) (sigma : nat) (t : trm L_arith)
  : In (trace_entry sigma (code_trm t) (code_trm (subst_trm s t))) (trm_trace s sigma t).
Proof.
  destruct t; left; reflexivity.
Qed.

Corollary frm_trace_head (s : subst L_arith) (sigma : nat) (p : frm L_arith)
  : In (trace_entry sigma (code_frm p) (code_frm (subst_frm s p))) (frm_trace s sigma p).
Proof.
  destruct p; left; reflexivity.
Qed.

Corollary trm_trace_Succ (s : subst L_arith) (sigma : nat) (t : trm L_arith)
  : trm_trace s sigma (Succ t) = trace_entry sigma (code_trm (Succ t)) (code_trm (subst_trm s (Succ t))) :: trm_trace s sigma t.
Proof.
  unfold Succ. cbn [trm_trace trms_trace]. rewrite app_nil_r. reflexivity.
Qed.

Corollary trm_trace_Plus (s : subst L_arith) (sigma : nat) (t1 : trm L_arith) (t2 : trm L_arith)
  : trm_trace s sigma (Plus t1 t2) = trace_entry sigma (code_trm (Plus t1 t2)) (code_trm (subst_trm s (Plus t1 t2))) :: (trm_trace s sigma t1 ++ trm_trace s sigma t2).
Proof.
  unfold Plus. cbn [trm_trace trms_trace]. rewrite app_nil_r. reflexivity.
Qed.

Corollary trm_trace_Mult (s : subst L_arith) (sigma : nat) (t1 : trm L_arith) (t2 : trm L_arith)
  : trm_trace s sigma (Mult t1 t2) = trace_entry sigma (code_trm (Mult t1 t2)) (code_trm (subst_trm s (Mult t1 t2))) :: (trm_trace s sigma t1 ++ trm_trace s sigma t2).
Proof.
  unfold Mult. cbn [trm_trace trms_trace]. rewrite app_nil_r. reflexivity.
Qed.

Corollary frm_trace_Lt (s : subst L_arith) (sigma : nat) (t1 : trm L_arith) (t2 : trm L_arith)
  : frm_trace s sigma (Lt t1 t2) = trace_entry sigma (code_frm (Lt t1 t2)) (code_frm (subst_frm s (Lt t1 t2))) :: (trm_trace s sigma t1 ++ trm_trace s sigma t2).
Proof.
  unfold Lt. cbn [frm_trace trms_trace]. rewrite app_nil_r. reflexivity.
Qed.

Fixpoint subst_trace_complete_trm (es : list nat) (t : trm L_arith) {struct t}
  : forall sigma : nat, forall s : subst L_arith, represents sigma s -> (forall e : nat, In e (trm_trace s sigma t) -> In e es) -> forall e : nat, In e (trm_trace s sigma t) -> entry_ok (encode_list id es) e = true
with subst_trace_complete_trms (es : list nat) (n : nat) (ts : trms L_arith n) {struct ts}
  : trms_all (fun t => forall sigma : nat, forall s : subst L_arith, represents sigma s -> (forall e : nat, In e (trm_trace s sigma t) -> In e es) -> forall e : nat, In e (trm_trace s sigma t) -> entry_ok (encode_list id es) e = true) ts.
Proof.
  - intros sigma s REP SUB e IN. destruct t as [x | f ts | c].
    + cbn [trm_trace In] in IN. destruct IN as [EQ | []]. subst e. rewrite entry_ok_entry. cbn [code_trm]. rewrite entry_ok'_Var. rewrite subst_trm_Var'. rewrite REP. eapply Nat.eqb_refl.
    + pose proof (subst_trace_complete_trms es _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t0 EQ]. subst ts. simpl in IHts. destruct IHts as [IH0 _]. fold (Succ t0) in SUB, IN.
        rewrite trm_trace_Succ in SUB, IN. cbn [In] in IN. destruct IN as [EQ | IN].
        { subst e. rewrite entry_ok_entry. rewrite code_Succ. rewrite entry_ok'_un; [ | lia]. rewrite subst_trm_Succ. rewrite code_Succ.
          rewrite andb_true_iff. split.
          - exact (result_shape_node 2 [code_trm (subst_trm s t0)]).
          - rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply trm_trace_head.
        }
        { eapply IH0 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. exact IN'. }
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Plus t0 t1) in SUB, IN.
        rewrite trm_trace_Plus in SUB, IN. cbn [In] in IN. destruct IN as [EQ | IN].
        { subst e. rewrite entry_ok_entry. rewrite code_Plus. rewrite entry_ok'_bin; [ | lia]. rewrite subst_trm_Plus. rewrite code_Plus.
          rewrite andb_true_iff. rewrite andb_true_iff. split; [split | ].
          - exact (result_shape_node 3 [code_trm (subst_trm s t0); code_trm (subst_trm s t1)]).
          - rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. left. eapply trm_trace_head.
          - rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. right. eapply trm_trace_head.
        }
        { rewrite in_app_iff in IN. destruct IN as [IN | IN].
          - eapply IH0 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. left. exact IN'.
          - eapply IH1 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. right. exact IN'.
        }
      * pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. simpl in IHts. destruct IHts as (IH0 & IH1 & _). fold (Mult t0 t1) in SUB, IN.
        rewrite trm_trace_Mult in SUB, IN. cbn [In] in IN. destruct IN as [EQ | IN].
        { subst e. rewrite entry_ok_entry. rewrite code_Mult. rewrite entry_ok'_bin; [ | lia]. rewrite subst_trm_Mult. rewrite code_Mult.
          rewrite andb_true_iff. rewrite andb_true_iff. split; [split | ].
          - exact (result_shape_node 4 [code_trm (subst_trm s t0); code_trm (subst_trm s t1)]).
          - rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. left. eapply trm_trace_head.
          - rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. right. eapply trm_trace_head.
        }
        { rewrite in_app_iff in IN. destruct IN as [IN | IN].
          - eapply IH0 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. left. exact IN'.
          - eapply IH1 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. right. exact IN'.
        }
    + destruct c. cbn [trm_trace In] in IN. destruct IN as [EQ | []]. subst e. rewrite entry_ok_entry. cbn [code_trm]. rewrite entry_ok'_Zero. rewrite subst_trm_Con. cbn [code_trm]. eapply Nat.eqb_refl.
  - destruct ts as [ | n t ts]; simpl.
    + exact I.
    + split; [exact (subst_trace_complete_trm es t) | exact (subst_trace_complete_trms es n ts)].
Qed.

Lemma subst_trace_complete_frm (es : list nat) (p : frm L_arith)
  : forall sigma : nat, forall s : subst L_arith, represents sigma s -> (forall e : nat, In e (frm_trace s sigma p) -> In e es) -> forall e : nat, In e (frm_trace s sigma p) -> entry_ok (encode_list id es) e = true.
Proof.
  frm_ind p; intros sigma s REP SUB e IN.
  - destruct R. pose proof (trms2_inv ts) as (t0 & t1 & EQ). subst ts. fold (Lt t0 t1) in SUB, IN.
    rewrite frm_trace_Lt in SUB, IN. cbn [In] in IN. destruct IN as [EQ | IN].
    + subst e. rewrite entry_ok_entry. rewrite code_Lt. rewrite entry_ok'_bin; [ | lia]. rewrite subst_frm_Lt. rewrite code_Lt.
      rewrite andb_true_iff. rewrite andb_true_iff. split; [split | ].
      * exact (result_shape_node 5 [code_trm (subst_trm s t0); code_trm (subst_trm s t1)]).
      * rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. left. eapply trm_trace_head.
      * rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. right. eapply trm_trace_head.
    + rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * eapply subst_trace_complete_trm with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. left. exact IN'.
      * eapply subst_trace_complete_trm with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. right. exact IN'.
  - cbn [frm_trace In] in SUB, IN. destruct IN as [EQ | IN].
    + subst e. rewrite entry_ok_entry. cbn [code_frm]. rewrite entry_ok'_bin; [ | lia]. rewrite subst_frm_Eqn. cbn [code_frm].
      rewrite andb_true_iff. rewrite andb_true_iff. split; [split | ].
      * exact (result_shape_node 6 [code_trm (subst_trm s t1); code_trm (subst_trm s t2)]).
      * rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. left. eapply trm_trace_head.
      * rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. right. eapply trm_trace_head.
    + rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * eapply subst_trace_complete_trm with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. left. exact IN'.
      * eapply subst_trace_complete_trm with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. right. exact IN'.
  - cbn [frm_trace In] in SUB, IN. destruct IN as [EQ | IN].
    + subst e. rewrite entry_ok_entry. cbn [code_frm]. rewrite entry_ok'_un; [ | lia]. rewrite subst_frm_Neg. cbn [code_frm].
      rewrite andb_true_iff. split.
      * exact (result_shape_node 7 [code_frm (subst_frm s p1)]).
      * rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply frm_trace_head.
    + eapply IH1 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. exact IN'.
  - cbn [frm_trace In] in SUB, IN. destruct IN as [EQ | IN].
    + subst e. rewrite entry_ok_entry. cbn [code_frm]. rewrite entry_ok'_bin; [ | lia]. rewrite subst_frm_Imp. cbn [code_frm].
      rewrite andb_true_iff. rewrite andb_true_iff. split; [split | ].
      * exact (result_shape_node 8 [code_frm (subst_frm s p1); code_frm (subst_frm s p2)]).
      * rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. left. eapply frm_trace_head.
      * rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply in_or_app. right. eapply frm_trace_head.
    + rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * eapply IH1 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. left. exact IN'.
      * eapply IH2 with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. eapply SUB. right. eapply in_or_app. right. exact IN'.
  - cbn [frm_trace In] in SUB, IN. destruct IN as [EQ | IN].
    + subst e. rewrite entry_ok_entry. rewrite subst_frm_All. cbn [code_frm]. rewrite entry_ok'_All.
      rewrite andb_true_iff. rewrite andb_true_iff. split; [split | ].
      * exact (result_shape_node 9 [chi_frm s (All_frm y p1); code_frm (subst_frm (cons_subst y (Var_trm (chi_frm s (All_frm y p1))) s) p1)]).
      * rewrite child_node. cbn [List.nth]. change (node 9 [y; code_frm p1]) with (code_frm (All_frm y p1)). rewrite code_chi_spec with (s := s); [ | exact REP]. eapply Nat.eqb_refl.
      * rewrite child_node. rewrite child_node. cbn [List.nth]. rewrite has_entry_encode. eapply SUB. right. eapply frm_trace_head.
    + eapply IH1 with (sigma := lcode_cons (cpInv y (node 0 [chi_frm s (All_frm y p1)])) sigma) (s := cons_subst y (Var_trm (chi_frm s (All_frm y p1))) s).
      * exact (represents_cons sigma s y (Var_trm (chi_frm s (All_frm y p1))) REP).
      * intros e' IN'. eapply SUB. right. exact IN'.
      * exact IN.
Qed.

(** ** The substitution check is correct *)

Theorem subst_check_sound (sigma : nat) (s : subst L_arith) (p : frm L_arith) (r : nat) (tr : nat)
  (REP : represents sigma s)
  (CHECK : subst_check sigma (code_frm p) r tr = true)
  : r = code_frm (subst_frm s p).
Proof.
  unfold subst_check in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [OK HAS].
  pose proof (lcode_is_list tr) as [es EQ]. subst tr. rewrite trace_ok_encode in OK. rewrite has_entry_encode in HAS.
  eapply subst_trace_sound_frm; [exact OK | exact REP | exact HAS].
Qed.

Theorem subst_check_complete (sigma : nat) (s : subst L_arith) (p : frm L_arith)
  (REP : represents sigma s)
  : subst_check sigma (code_frm p) (code_frm (subst_frm s p)) (encode_list id (frm_trace s sigma p)) = true.
Proof.
  unfold subst_check. rewrite andb_true_iff. split.
  - rewrite trace_ok_encode. intros e IN. eapply subst_trace_complete_frm with (sigma := sigma) (s := s); [exact REP | | exact IN]. intros e' IN'. exact IN'.
  - rewrite has_entry_encode. eapply frm_trace_head.
Qed.

Definition one_sigma (x : ivar) (t : trm L_arith) : nat :=
  lcode_cons (cpInv x (code_trm t)) 0.

Corollary subst_check_one_sound (x : ivar) (t : trm L_arith) (p : frm L_arith) (r : nat) (tr : nat)
  (CHECK : subst_check (one_sigma x t) (code_frm p) r tr = true)
  : r = code_frm (subst_frm (one_subst x t) p).
Proof.
  eapply subst_check_sound; [eapply represents_one | exact CHECK].
Qed.

Corollary subst_check_one_complete (x : ivar) (t : trm L_arith) (p : frm L_arith)
  : subst_check (one_sigma x t) (code_frm p) (code_frm (subst_frm (one_subst x t) p)) (encode_list id (frm_trace (one_subst x t) (one_sigma x t) p)) = true.
Proof.
  eapply subst_check_complete. eapply represents_one.
Qed.

(** * Codes of proofs and the proof checker

  A checker result is [res hyps concl = S (cpInv hyps concl)] where [hyps] is
  the list code of the hypothesis codes and [concl] the conclusion code; [0]
  means failure. Proof nodes: 0 AXM [c; w], 1 MP [q1; q2], 2 GEN [q1; x],
  3 IMP1 [p; q], 4 IMP2 [p; q; r], 5 CP [p; q], 6 FA1 [p; x; t; p'; trace],
  7 FA2 [p; x], 8 FA3 [p; q; x], 9 EQN_REFL, 10 EQN_SYM, 11 EQN_TRANS,
  12 EQN_FUN [f], 13 EQN_REL.
*)

Definition res (hs : nat) (c : nat) : nat :=
  S (cpInv hs c).

Definition mp_code (q : nat) (q' : nat) : nat :=
  node 1 [q; q'].

Corollary isPR2_mp_code
  : isPR2 mp_code.
Proof.
  apply isPR2_node2.
Defined.

Definition res_hyps (r : nat) : nat :=
  cp_fst (Nat.pred r).

Definition res_concl (r : nat) : nat :=
  cp_snd (Nat.pred r).

Corollary res_hyps_spec (hs : nat) (c : nat)
  : res_hyps (res hs c) = hs.
Proof.
  unfold res_hyps, res. simpl Nat.pred. eapply cp_fst_spec.
Qed.

Corollary res_concl_spec (hs : nat) (c : nat)
  : res_concl (res hs c) = c.
Proof.
  unfold res_concl, res. simpl Nat.pred. eapply cp_snd_spec.
Qed.

Corollary ltb_0_res (hs : nat) (c : nat)
  : (0 <? res hs c) = true.
Proof.
  reflexivity.
Qed.

Corollary isPR2_res
  : isPR2 res.
Proof.
  exact isPR2_lcode_cons.
Defined.

Corollary isPR1_res_hyps
  : isPR1 res_hyps.
Proof.
  exact isPR1_lcode_hd.
Defined.

Corollary isPR1_res_concl
  : isPR1 res_concl.
Proof.
  exact isPR1_lcode_tl.
Defined.

#[local] Hint Resolve isPR2_res isPR1_res_hyps isPR1_res_concl : pr.

Definition K_refl : nat :=
  code_frm (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 0)).

Definition K_sym : nat :=
  code_frm (Imp_frm (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 1)) (Eqn_frm (@Var_trm L_arith 1) (@Var_trm L_arith 0))).

Definition K_trans : nat :=
  code_frm (Imp_frm (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 1)) (Imp_frm (Eqn_frm (@Var_trm L_arith 1) (@Var_trm L_arith 2)) (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 2)))).

Definition K_fun (f : arith_function_symbols) : nat :=
  code_frm (@Fun_eqAxm L_arith f).

Definition K_rel : nat :=
  code_frm (@Rel_eqAxm L_arith Lt_sym).

Definition fun_index (f : arith_function_symbols) : nat :=
  match f with
  | Succ_sym => 0
  | Plus_sym => 1
  | Mult_sym => 2
  end.

Definition K_fun_of (i : nat) : nat :=
  if i =? 0 then
    K_fun Succ_sym
  else if i =? 1 then
    K_fun Plus_sym
  else
    K_fun Mult_sym.

Corollary isPR1_K_fun_of
  : isPR1 K_fun_of.
Proof.
  unfold isPR1, K_fun_of. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR1_K_fun_of : pr.

Definition one_sigma' (x : nat) (ct : nat) : nat :=
  lcode_cons (cpInv x ct) 0.

Corollary one_sigma_eq (x : ivar) (t : trm L_arith)
  : one_sigma x t = one_sigma' x (code_trm t).
Proof.
  reflexivity.
Qed.

Corollary isPR2_one_sigma'
  : isPR2 one_sigma'.
Proof.
  unfold isPR2, one_sigma'. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR2_one_sigma' : pr.

Definition isPR5 (f : nat -> nat -> nat -> nat -> nat -> nat) : Type :=
  isPR 5 (fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ)) (v !! FS (FS (FS FZ))) (v !! FS (FS (FS (FS FZ))))).

Lemma isPR5_compose (n : nat) (f : nat -> nat -> nat -> nat -> nat -> nat) (g1 : Vector.t nat n -> nat) (g2 : Vector.t nat n -> nat) (g3 : Vector.t nat n -> nat) (g4 : Vector.t nat n -> nat) (g5 : Vector.t nat n -> nat)
  (PR_f : isPR5 f)
  (PR_g1 : isPR n g1)
  (PR_g2 : isPR n g2)
  (PR_g3 : isPR n g3)
  (PR_g4 : isPR n g4)
  (PR_g5 : isPR n g5)
  : isPR n (fun xs => f (g1 xs) (g2 xs) (g3 xs) (g4 xs) (g5 xs)).
Proof.
  eapply isPR_ext with (f := fun xs => (fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ)) (v !! FS (FS (FS FZ))) (v !! FS (FS (FS (FS FZ))))) (VCons 4 (g1 xs) (VCons 3 (g2 xs) (VCons 2 (g3 xs) (VCons 1 (g4 xs) (VCons 0 (g5 xs) VNil)))))).
  - eapply isPR_compose with (gs := fun xs => VCons 4 (g1 xs) (VCons 3 (g2 xs) (VCons 2 (g3 xs) (VCons 1 (g4 xs) (VCons 0 (g5 xs) VNil))))) (h := fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ)) (v !! FS (FS (FS FZ))) (v !! FS (FS (FS (FS FZ))))).
    + eapply isPRs_cons; [exact PR_g1 | ]. eapply isPRs_cons; [exact PR_g2 | ]. eapply isPRs_cons; [exact PR_g3 | ]. eapply isPRs_cons; [exact PR_g4 | ]. eapply isPRs_cons; [exact PR_g5 | eapply isPRs_nil].
    + exact PR_f.
  - intros xs. reflexivity.
Defined.

#[local] Hint Extern 8 (isPR _ (fun _ => _ _ _ _ _ _)) => simple eapply isPR5_compose : pr.

Section PROOF_CHECKER.

Variable axiom_check : nat -> nat -> bool.

Definition hyps_free (x : nat) (hs : nat) : bool :=
  lcode_forallb (fun h => fun v => code_is_free (V.head v) h =? 0) hs (VCons 0 x VNil).

Lemma hyps_free_encode (x : nat) (ps : list (frm L_arith))
  : hyps_free x (encode_list id (List.map code_frm ps)) = true <-> (forall p : frm L_arith, In p ps -> is_free_in_frm x p = false).
Proof.
  unfold hyps_free. rewrite lcode_forallb_encode. split.
  - intros H p IN. pose proof (in_map code_frm ps p IN) as IN'. obtain H' with IN' by H. simpl V.head in H'. rewrite code_is_free_frm in H'. rewrite Nat.eqb_eq in H'.
    destruct (is_free_in_frm x p); [discriminate H' | reflexivity].
  - intros H h IN. rewrite in_map_iff in IN. destruct IN as (p & EQ & IN). subst h. simpl V.head. rewrite code_is_free_frm. rewrite H; [reflexivity | exact IN].
Qed.

Lemma isPR2_hyps_free
  : isPR2 (fun x => fun hs => Nat.b2n (hyps_free x hs)).
Proof.
  unfold isPR2, hyps_free.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (lcode_forallb (fun h => fun v => code_is_free (V.head v) h =? 0) (V.head w) (V.tail w))) (VCons 1 (v !! FS FZ) (VCons 0 (v !! FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => VCons 1 (v !! FS FZ) (VCons 0 (v !! FZ) VNil)) (h := fun w => Nat.b2n (lcode_forallb (fun h => fun v => code_is_free (V.head v) h =? 0) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lcode_forallb. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (hyps_free _ _))) => simple eapply isPR2_compose with (f := fun x => fun hs => Nat.b2n (hyps_free x hs)) : pr.
#[local] Hint Resolve isPR2_hyps_free : pr.

Definition rule_AXM (c : nat) (w : nat) : nat :=
  if is_frm_code c && axiom_check w c then res (lcode_cons c 0) c else 0.

Definition rule_MP (r1 : nat) (r2 : nat) : nat :=
  if (0 <? r1) && (0 <? r2) && (tag_of (res_concl r1) =? 8) && (arity_of (res_concl r1) =? 2) && (child (res_concl r1) 0 =? res_concl r2) then res (lcode_app (res_hyps r1) (res_hyps r2)) (child (res_concl r1) 1) else 0.

Definition rule_GEN (r1 : nat) (x : nat) : nat :=
  if (0 <? r1) && hyps_free x (res_hyps r1) then res (res_hyps r1) (node 9 [x; res_concl r1]) else 0.

Definition rule_IMP1 (cp : nat) (cq : nat) : nat :=
  if is_frm_code cp && is_frm_code cq then res 0 (node 8 [cp; node 8 [cq; cp]]) else 0.

Definition rule_IMP2 (cp : nat) (cq : nat) (cr : nat) : nat :=
  if is_frm_code cp && is_frm_code cq && is_frm_code cr then res 0 (node 8 [node 8 [cp; node 8 [cq; cr]]; node 8 [node 8 [cp; cq]; node 8 [cp; cr]]]) else 0.

Definition rule_CP (cp : nat) (cq : nat) : nat :=
  if is_frm_code cp && is_frm_code cq then res 0 (node 8 [node 8 [node 7 [cq]; node 7 [cp]]; node 8 [cp; cq]]) else 0.

Definition rule_FA1 (cp : nat) (x : nat) (ct : nat) (c' : nat) (tr : nat) : nat :=
  if is_frm_code cp && is_trm_code ct && subst_check (one_sigma' x ct) cp c' tr then res 0 (node 8 [node 9 [x; cp]; c']) else 0.

Definition rule_FA2 (cp : nat) (x : nat) : nat :=
  if is_frm_code cp && (code_is_free x cp =? 0) then res 0 (node 8 [cp; node 9 [x; cp]]) else 0.

Definition rule_FA3 (cp : nat) (cq : nat) (x : nat) : nat :=
  if is_frm_code cp && is_frm_code cq then res 0 (node 8 [node 9 [x; node 8 [cp; cq]]; node 8 [node 9 [x; cp]; node 9 [x; cq]]]) else 0.

Definition rule_EQN_FUN (i : nat) : nat :=
  if i <? 3 then res 0 (K_fun_of i) else 0.

Definition proof_body (q : nat) (H : nat) : nat :=
  if (tag_of q =? 0) && (arity_of q =? 2) then
    rule_AXM (child q 0) (child q 1)
  else if (tag_of q =? 1) && (arity_of q =? 2) then
    rule_MP (hist_get H q (child q 0)) (hist_get H q (child q 1))
  else if (tag_of q =? 2) && (arity_of q =? 2) then
    rule_GEN (hist_get H q (child q 0)) (child q 1)
  else if (tag_of q =? 3) && (arity_of q =? 2) then
    rule_IMP1 (child q 0) (child q 1)
  else if (tag_of q =? 4) && (arity_of q =? 3) then
    rule_IMP2 (child q 0) (child q 1) (child q 2)
  else if (tag_of q =? 5) && (arity_of q =? 2) then
    rule_CP (child q 0) (child q 1)
  else if (tag_of q =? 6) && (arity_of q =? 5) then
    rule_FA1 (child q 0) (child q 1) (child q 2) (child q 3) (child q 4)
  else if (tag_of q =? 7) && (arity_of q =? 2) then
    rule_FA2 (child q 0) (child q 1)
  else if (tag_of q =? 8) && (arity_of q =? 3) then
    rule_FA3 (child q 0) (child q 1) (child q 2)
  else if (tag_of q =? 9) && (arity_of q =? 0) then
    res 0 K_refl
  else if (tag_of q =? 10) && (arity_of q =? 0) then
    res 0 K_sym
  else if (tag_of q =? 11) && (arity_of q =? 0) then
    res 0 K_trans
  else if (tag_of q =? 12) && (arity_of q =? 1) then
    rule_EQN_FUN (child q 0)
  else if (tag_of q =? 13) && (arity_of q =? 0) then
    res 0 K_rel
  else
    0.

Definition proof_check (q : nat) : nat :=
  cov_rec (n := 0) (fun q => fun H => fun _ => proof_body q H) q VNil.

Corollary proof_body_eq (q : nat) (H : nat)
  : proof_body q H = if (tag_of q =? 0) && (arity_of q =? 2) then rule_AXM (child q 0) (child q 1) else if (tag_of q =? 1) && (arity_of q =? 2) then rule_MP (hist_get H q (child q 0)) (hist_get H q (child q 1)) else if (tag_of q =? 2) && (arity_of q =? 2) then rule_GEN (hist_get H q (child q 0)) (child q 1) else if (tag_of q =? 3) && (arity_of q =? 2) then rule_IMP1 (child q 0) (child q 1) else if (tag_of q =? 4) && (arity_of q =? 3) then rule_IMP2 (child q 0) (child q 1) (child q 2) else if (tag_of q =? 5) && (arity_of q =? 2) then rule_CP (child q 0) (child q 1) else if (tag_of q =? 6) && (arity_of q =? 5) then rule_FA1 (child q 0) (child q 1) (child q 2) (child q 3) (child q 4) else if (tag_of q =? 7) && (arity_of q =? 2) then rule_FA2 (child q 0) (child q 1) else if (tag_of q =? 8) && (arity_of q =? 3) then rule_FA3 (child q 0) (child q 1) (child q 2) else if (tag_of q =? 9) && (arity_of q =? 0) then res 0 K_refl else if (tag_of q =? 10) && (arity_of q =? 0) then res 0 K_sym else if (tag_of q =? 11) && (arity_of q =? 0) then res 0 K_trans else if (tag_of q =? 12) && (arity_of q =? 1) then rule_EQN_FUN (child q 0) else if (tag_of q =? 13) && (arity_of q =? 0) then res 0 K_rel else 0.
Proof.
  reflexivity.
Qed.

Corollary proof_check_nil
  : proof_check 0 = 0.
Proof.
  unfold proof_check. unfold cov_rec. cbv beta. rewrite proof_body_eq. rewrite tag_of_nil. rewrite arity_of_nil. reflexivity.
Qed.

Lemma proof_check_node (tag : nat) (cs : list nat)
  : proof_check (node tag cs) = if (tag =? 0) && (List.length cs =? 2) then rule_AXM (List.nth 0 cs 0) (List.nth 1 cs 0) else if (tag =? 1) && (List.length cs =? 2) then rule_MP (proof_check (List.nth 0 cs 0)) (proof_check (List.nth 1 cs 0)) else if (tag =? 2) && (List.length cs =? 2) then rule_GEN (proof_check (List.nth 0 cs 0)) (List.nth 1 cs 0) else if (tag =? 3) && (List.length cs =? 2) then rule_IMP1 (List.nth 0 cs 0) (List.nth 1 cs 0) else if (tag =? 4) && (List.length cs =? 3) then rule_IMP2 (List.nth 0 cs 0) (List.nth 1 cs 0) (List.nth 2 cs 0) else if (tag =? 5) && (List.length cs =? 2) then rule_CP (List.nth 0 cs 0) (List.nth 1 cs 0) else if (tag =? 6) && (List.length cs =? 5) then rule_FA1 (List.nth 0 cs 0) (List.nth 1 cs 0) (List.nth 2 cs 0) (List.nth 3 cs 0) (List.nth 4 cs 0) else if (tag =? 7) && (List.length cs =? 2) then rule_FA2 (List.nth 0 cs 0) (List.nth 1 cs 0) else if (tag =? 8) && (List.length cs =? 3) then rule_FA3 (List.nth 0 cs 0) (List.nth 1 cs 0) (List.nth 2 cs 0) else if (tag =? 9) && (List.length cs =? 0) then res 0 K_refl else if (tag =? 10) && (List.length cs =? 0) then res 0 K_sym else if (tag =? 11) && (List.length cs =? 0) then res 0 K_trans else if (tag =? 12) && (List.length cs =? 1) then rule_EQN_FUN (List.nth 0 cs 0) else if (tag =? 13) && (List.length cs =? 0) then res 0 K_rel else 0.
Proof.
  unfold proof_check at 1. unfold cov_rec. cbv beta. rewrite proof_body_eq.
  rewrite hist_get_child; [ | eapply node_pos]. rewrite hist_get_child; [ | eapply node_pos].
  rewrite tag_of_node. rewrite arity_of_node. repeat rewrite child_node. reflexivity.
Qed.

Corollary proof_check_AXM (c : nat) (w : nat)
  : proof_check (node 0 [c; w]) = rule_AXM c w.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_MP (q1 : nat) (q2 : nat)
  : proof_check (mp_code q1 q2) = rule_MP (proof_check q1) (proof_check q2).
Proof.
  unfold mp_code. rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_GEN (q1 : nat) (x : nat)
  : proof_check (node 2 [q1; x]) = rule_GEN (proof_check q1) x.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_IMP1 (cp : nat) (cq : nat)
  : proof_check (node 3 [cp; cq]) = rule_IMP1 cp cq.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_IMP2 (cp : nat) (cq : nat) (cr : nat)
  : proof_check (node 4 [cp; cq; cr]) = rule_IMP2 cp cq cr.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_CP (cp : nat) (cq : nat)
  : proof_check (node 5 [cp; cq]) = rule_CP cp cq.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_FA1 (cp : nat) (x : nat) (ct : nat) (c' : nat) (tr : nat)
  : proof_check (node 6 [cp; x; ct; c'; tr]) = rule_FA1 cp x ct c' tr.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_FA2 (cp : nat) (x : nat)
  : proof_check (node 7 [cp; x]) = rule_FA2 cp x.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_FA3 (cp : nat) (cq : nat) (x : nat)
  : proof_check (node 8 [cp; cq; x]) = rule_FA3 cp cq x.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_REFL
  : proof_check (node 9 []) = res 0 K_refl.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_SYM
  : proof_check (node 10 []) = res 0 K_sym.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_TRANS
  : proof_check (node 11 []) = res 0 K_trans.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_FUN (i : nat)
  : proof_check (node 12 [i]) = rule_EQN_FUN i.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Corollary proof_check_REL
  : proof_check (node 13 []) = res 0 K_rel.
Proof.
  rewrite proof_check_node. reflexivity.
Qed.

Lemma proof_check_shape (tag : nat) (cs : list nat)
  (POS : 0 < proof_check (node tag cs))
  : ((tag = 0 \/ tag = 1 \/ tag = 2 \/ tag = 3 \/ tag = 5 \/ tag = 7) /\ (exists a : nat, exists b : nat, cs = [a; b])) \/ ((tag = 4 \/ tag = 8) /\ (exists a : nat, exists b : nat, exists c : nat, cs = [a; b; c])) \/ (tag = 6 /\ (exists a : nat, exists b : nat, exists c : nat, exists d : nat, exists e : nat, cs = [a; b; c; d; e])) \/ ((tag = 9 \/ tag = 10 \/ tag = 11 \/ tag = 13) /\ cs = []) \/ (tag = 12 /\ (exists a : nat, cs = [a])).
Proof.
  rewrite proof_check_node in POS.
  destruct tag as [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | tag]]]]]]]]]]]]]]; cbn [Nat.eqb andb] in POS.
  - destruct cs as [ | a [ | b [ | ? ?]]]; cbn [List.length Nat.eqb] in POS; try lia. left. split; [lia | now exists a, b].
  - destruct cs as [ | a [ | b [ | ? ?]]]; cbn [List.length Nat.eqb] in POS; try lia. left. split; [lia | now exists a, b].
  - destruct cs as [ | a [ | b [ | ? ?]]]; cbn [List.length Nat.eqb] in POS; try lia. left. split; [lia | now exists a, b].
  - destruct cs as [ | a [ | b [ | ? ?]]]; cbn [List.length Nat.eqb] in POS; try lia. left. split; [lia | now exists a, b].
  - destruct cs as [ | a [ | b [ | c [ | ? ?]]]]; cbn [List.length Nat.eqb] in POS; try lia. right. left. split; [lia | now exists a, b, c].
  - destruct cs as [ | a [ | b [ | ? ?]]]; cbn [List.length Nat.eqb] in POS; try lia. left. split; [lia | now exists a, b].
  - destruct cs as [ | a [ | b [ | c [ | d [ | e [ | ? ?]]]]]]; cbn [List.length Nat.eqb] in POS; try lia. right. right. left. split; [reflexivity | now exists a, b, c, d, e].
  - destruct cs as [ | a [ | b [ | ? ?]]]; cbn [List.length Nat.eqb] in POS; try lia. left. split; [lia | now exists a, b].
  - destruct cs as [ | a [ | b [ | c [ | ? ?]]]]; cbn [List.length Nat.eqb] in POS; try lia. right. left. split; [lia | now exists a, b, c].
  - destruct cs as [ | ? ?]; cbn [List.length Nat.eqb] in POS; try lia. right. right. right. left. split; [lia | reflexivity].
  - destruct cs as [ | ? ?]; cbn [List.length Nat.eqb] in POS; try lia. right. right. right. left. split; [lia | reflexivity].
  - destruct cs as [ | ? ?]; cbn [List.length Nat.eqb] in POS; try lia. right. right. right. left. split; [lia | reflexivity].
  - destruct cs as [ | a [ | ? ?]]; cbn [List.length Nat.eqb] in POS; try lia. right. right. right. right. split; [reflexivity | now exists a].
  - destruct cs as [ | ? ?]; cbn [List.length Nat.eqb] in POS; try lia. right. right. right. left. split; [lia | reflexivity].
  - lia.
Qed.

Variable axiom_check_isPR : isPR2 (fun w => fun c => Nat.b2n (axiom_check w c)).

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (axiom_check _ _))) => simple eapply isPR2_compose with (f := fun w => fun c => Nat.b2n (axiom_check w c)) : pr.
#[local] Hint Resolve axiom_check_isPR : pr.

Corollary isPR2_rule_AXM
  : isPR2 rule_AXM.
Proof.
  unfold isPR2, rule_AXM. auto 30 with pr.
Defined.

Corollary isPR2_rule_MP
  : isPR2 rule_MP.
Proof.
  unfold isPR2, rule_MP. auto 30 with pr.
Defined.

Corollary isPR2_rule_GEN
  : isPR2 rule_GEN.
Proof.
  unfold isPR2, rule_GEN. auto 30 with pr.
Defined.

Corollary isPR2_rule_IMP1
  : isPR2 rule_IMP1.
Proof.
  unfold isPR2, rule_IMP1. auto 30 with pr.
Defined.

Corollary isPR3_rule_IMP2
  : isPR3 rule_IMP2.
Proof.
  unfold isPR3, rule_IMP2. auto 30 with pr.
Defined.

Corollary isPR2_rule_CP
  : isPR2 rule_CP.
Proof.
  unfold isPR2, rule_CP. auto 30 with pr.
Defined.

Corollary isPR5_rule_FA1
  : isPR5 rule_FA1.
Proof.
  unfold isPR5, rule_FA1. auto 30 with pr.
Defined.

Corollary isPR2_rule_FA2
  : isPR2 rule_FA2.
Proof.
  unfold isPR2, rule_FA2. auto 30 with pr.
Defined.

Corollary isPR3_rule_FA3
  : isPR3 rule_FA3.
Proof.
  unfold isPR3, rule_FA3. auto 30 with pr.
Defined.

Corollary isPR1_rule_EQN_FUN
  : isPR1 rule_EQN_FUN.
Proof.
  unfold isPR1, rule_EQN_FUN. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR2_rule_AXM isPR2_rule_MP isPR2_rule_GEN isPR2_rule_IMP1 isPR3_rule_IMP2 isPR2_rule_CP isPR5_rule_FA1 isPR2_rule_FA2 isPR3_rule_FA3 isPR1_rule_EQN_FUN : pr.

Corollary isPR2_proof_body
  : isPR2 proof_body.
Proof.
  unfold isPR2, proof_body. auto 40 with pr.
Defined.

Corollary isPR1_proof_check
  : isPR1 proof_check.
Proof.
  unfold proof_check. eapply isPR1_cov_rec0. exact isPR2_proof_body.
Defined.

#[local] Hint Resolve isPR1_proof_check : pr.

Definition prf_check (q : nat) (c : nat) : bool :=
  (0 <? proof_check q) && (res_concl (proof_check q) =? c).

Corollary isPR2_prf_check
  : isPR2 (fun q => fun c => Nat.b2n (prf_check q c)).
Proof.
  unfold isPR2, prf_check. auto 30 with pr.
Defined.

(** ** Soundness of the proof checker *)

Lemma code_frm_tag8 (p : frm L_arith)
  (TAG : tag_of (code_frm p) = 8)
  : exists a : frm L_arith, exists b : frm L_arith, p = Imp_frm a b.
Proof.
  destruct p as [R ts | t1 t2 | p1 | p1 p2 | y p1]; cbn [code_frm] in TAG; rewrite tag_of_node in TAG; try discriminate TAG.
  exists p1, p2. reflexivity.
Qed.

Definition sound_at (q : nat) : Prop :=
  0 < proof_check q -> exists ps : list (frm L_arith), exists p : frm L_arith, res_hyps (proof_check q) = encode_list id (List.map code_frm ps) /\ res_concl (proof_check q) = code_frm p /\ inhabited (proof ps p) /\ (forall h : frm L_arith, In h ps -> exists w : nat, axiom_check w (code_frm h) = true).

Lemma sound_AXM (c : nat) (w : nat)
  : sound_at (node 0 [c; w]).
Proof.
  intros POS. rewrite proof_check_AXM in POS |- *. unfold rule_AXM in POS |- *.
  destruct (is_frm_code c && axiom_check w c) eqn: COND; [ | lia].
  rewrite andb_true_iff in COND. destruct COND as [CODE AX]. obtain [p EQ] with CODE by is_frm_code_sound. subst c.
  exists [p], p. rewrite res_hyps_spec. rewrite res_concl_spec. splits; [reflexivity | reflexivity | exact (inhabits (AXM p)) | ].
  intros h [EQ | []]. subst h. exists w. exact AX.
Qed.

Lemma sound_MP (q1 : nat) (q2 : nat)
  (IH1 : sound_at q1)
  (IH2 : sound_at q2)
  : sound_at (node 1 [q1; q2]).
Proof.
  intros POS. fold (mp_code q1 q2) in POS |- *. rewrite proof_check_MP in POS |- *. unfold rule_MP in POS |- *.
  destruct ((0 <? proof_check q1) && (0 <? proof_check q2) && (tag_of (res_concl (proof_check q1)) =? 8) && (arity_of (res_concl (proof_check q1)) =? 2) && (child (res_concl (proof_check q1)) 0 =? res_concl (proof_check q2))) eqn: COND; [ | lia].
  repeat rewrite andb_true_iff in COND. destruct COND as [[[[POS1 POS2] TAG] AR] CH].
  rewrite Nat.ltb_lt in POS1, POS2. rewrite Nat.eqb_eq in TAG, AR, CH.
  obtain (ps1 & p1 & HS1 & C1 & [pf1] & W1) with POS1 by IH1. obtain (ps2 & p2 & HS2 & C2 & [pf2] & W2) with POS2 by IH2.
  rewrite C1 in TAG, CH. rewrite C2 in CH. obtain (a & b & EQ) with TAG by code_frm_tag8. subst p1.
  cbn [code_frm] in CH. rewrite child_node in CH. cbn [List.nth] in CH. apply code_frm_inj in CH. subst a.
  exists (ps1 ++ ps2), b. rewrite res_hyps_spec. rewrite res_concl_spec. rewrite HS1. rewrite HS2. rewrite C1. cbn [code_frm]. rewrite child_node. cbn [List.nth].
  splits; [now rewrite lcode_app_encode, List.map_app | reflexivity | exact (inhabits (MP ps1 ps2 p2 b pf1 pf2)) | ].
  intros h IN. rewrite in_app_iff in IN. destruct IN as [IN | IN]; [exact (W1 h IN) | exact (W2 h IN)].
Qed.

Lemma sound_GEN (q1 : nat) (x : nat)
  (IH1 : sound_at q1)
  : sound_at (node 2 [q1; x]).
Proof.
  intros POS. rewrite proof_check_GEN in POS |- *. unfold rule_GEN in POS |- *.
  destruct ((0 <? proof_check q1) && hyps_free x (res_hyps (proof_check q1))) eqn: COND; [ | lia].
  rewrite andb_true_iff in COND. destruct COND as [POS1 FREE]. rewrite Nat.ltb_lt in POS1.
  obtain (ps1 & p1 & HS1 & C1 & [pf1] & W1) with POS1 by IH1. rewrite HS1 in FREE. rewrite hyps_free_encode in FREE.
  exists ps1, (All_frm x p1). rewrite res_hyps_spec. rewrite res_concl_spec. rewrite HS1. rewrite C1.
  splits; [reflexivity | reflexivity | exact (inhabits (GEN ps1 p1 x FREE pf1)) | exact W1].
Qed.

Lemma sound_IMP1 (cp : nat) (cq : nat)
  : sound_at (node 3 [cp; cq]).
Proof.
  intros POS. rewrite proof_check_IMP1 in POS |- *. unfold rule_IMP1 in POS |- *.
  destruct (is_frm_code cp && is_frm_code cq) eqn: COND; [ | lia]. rewrite andb_true_iff in COND. destruct COND as [CP CQ].
  obtain [p EQp] with CP by is_frm_code_sound. obtain [q EQq] with CQ by is_frm_code_sound. subst cp cq.
  exists [], (Imp_frm p (Imp_frm q p)). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (IMP1 p q)) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_IMP2 (cp : nat) (cq : nat) (cr : nat)
  : sound_at (node 4 [cp; cq; cr]).
Proof.
  intros POS. rewrite proof_check_IMP2 in POS |- *. unfold rule_IMP2 in POS |- *.
  destruct (is_frm_code cp && is_frm_code cq && is_frm_code cr) eqn: COND; [ | lia]. repeat rewrite andb_true_iff in COND. destruct COND as [[CP CQ] CR].
  obtain [p EQp] with CP by is_frm_code_sound. obtain [q EQq] with CQ by is_frm_code_sound. obtain [r EQr] with CR by is_frm_code_sound. subst cp cq cr.
  exists [], (Imp_frm (Imp_frm p (Imp_frm q r)) (Imp_frm (Imp_frm p q) (Imp_frm p r))). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (IMP2 p q r)) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_CP (cp : nat) (cq : nat)
  : sound_at (node 5 [cp; cq]).
Proof.
  intros POS. rewrite proof_check_CP in POS |- *. unfold rule_CP in POS |- *.
  destruct (is_frm_code cp && is_frm_code cq) eqn: COND; [ | lia]. rewrite andb_true_iff in COND. destruct COND as [CODE_p CODE_q].
  obtain [p EQp] with CODE_p by is_frm_code_sound. obtain [q EQq] with CODE_q by is_frm_code_sound. subst cp cq.
  exists [], (Imp_frm (Imp_frm (Neg_frm q) (Neg_frm p)) (Imp_frm p q)). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (CP p q)) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_FA1 (cp : nat) (x : nat) (ct : nat) (c' : nat) (tr : nat)
  : sound_at (node 6 [cp; x; ct; c'; tr]).
Proof.
  intros POS. rewrite proof_check_FA1 in POS |- *. unfold rule_FA1 in POS |- *.
  destruct (is_frm_code cp && is_trm_code ct && subst_check (one_sigma' x ct) cp c' tr) eqn: COND; [ | lia].
  repeat rewrite andb_true_iff in COND. destruct COND as [[CP CT] SUB].
  obtain [p EQp] with CP by is_frm_code_sound. obtain [t EQt] with CT by is_trm_code_sound. subst cp ct.
  obtain EQ with SUB by subst_check_one_sound. subst c'.
  exists [], (Imp_frm (All_frm x p) (subst_frm (one_subst x t) p)). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (FA1 p x t)) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_FA2 (cp : nat) (x : nat)
  : sound_at (node 7 [cp; x]).
Proof.
  intros POS. rewrite proof_check_FA2 in POS |- *. unfold rule_FA2 in POS |- *.
  destruct (is_frm_code cp && (code_is_free x cp =? 0)) eqn: COND; [ | lia]. rewrite andb_true_iff in COND. destruct COND as [CP FREE].
  obtain [p EQ] with CP by is_frm_code_sound. subst cp. rewrite code_is_free_frm in FREE. rewrite Nat.eqb_eq in FREE.
  assert (NF : is_not_free_in_frm x p).
  { unfold is_not_free_in_frm. destruct (is_free_in_frm x p); [discriminate FREE | reflexivity]. }
  exists [], (Imp_frm p (All_frm x p)). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (FA2 p x NF)) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_FA3 (cp : nat) (cq : nat) (x : nat)
  : sound_at (node 8 [cp; cq; x]).
Proof.
  intros POS. rewrite proof_check_FA3 in POS |- *. unfold rule_FA3 in POS |- *.
  destruct (is_frm_code cp && is_frm_code cq) eqn: COND; [ | lia]. rewrite andb_true_iff in COND. destruct COND as [CP CQ].
  obtain [p EQp] with CP by is_frm_code_sound. obtain [q EQq] with CQ by is_frm_code_sound. subst cp cq.
  exists [], (Imp_frm (All_frm x (Imp_frm p q)) (Imp_frm (All_frm x p) (All_frm x q))). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (FA3 p q x)) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_REFL
  : sound_at (node 9 []).
Proof.
  intros POS. rewrite proof_check_REFL. exists [], (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 0)). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits EQN_REFL) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_SYM
  : sound_at (node 10 []).
Proof.
  intros POS. rewrite proof_check_SYM. exists [], (Imp_frm (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 1)) (Eqn_frm (@Var_trm L_arith 1) (@Var_trm L_arith 0))). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits EQN_SYM) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_TRANS
  : sound_at (node 11 []).
Proof.
  intros POS. rewrite proof_check_TRANS. exists [], (Imp_frm (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 1)) (Imp_frm (Eqn_frm (@Var_trm L_arith 1) (@Var_trm L_arith 2)) (Eqn_frm (@Var_trm L_arith 0) (@Var_trm L_arith 2)))). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits EQN_TRANS) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_FUN (i : nat)
  : sound_at (node 12 [i]).
Proof.
  intros POS. rewrite proof_check_FUN in POS |- *. unfold rule_EQN_FUN in POS |- *. destruct (i <? 3) eqn: LT; [ | lia]. rewrite Nat.ltb_lt in LT.
  assert (EX : exists f : arith_function_symbols, K_fun_of i = K_fun f).
  { destruct i as [ | [ | [ | i]]]; [exists Succ_sym | exists Plus_sym | exists Mult_sym | lia]; reflexivity. }
  destruct EX as [f EQ]. rewrite EQ. exists [], (@Fun_eqAxm L_arith f). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (@EQN_FUN L_arith f)) | ]. intros h IN. contradiction IN.
Qed.

Lemma sound_REL
  : sound_at (node 13 []).
Proof.
  intros POS. rewrite proof_check_REL. exists [], (@Rel_eqAxm L_arith Lt_sym). rewrite res_hyps_spec. rewrite res_concl_spec.
  splits; [reflexivity | reflexivity | exact (inhabits (@EQN_REL L_arith Lt_sym)) | ]. intros h IN. contradiction IN.
Qed.

Theorem proof_check_sound (q : nat)
  : sound_at q.
Proof.
  induction (lt_wf q) as [q _ IH]. intros POS.
  destruct (Nat.eq_dec q 0) as [EQ | NE].
  { subst q. rewrite proof_check_nil in POS. lia. }
  assert (POS_q : 0 < q) by lia. obtain [cs EQ] with POS_q by node_surj. remember (tag_of q) as tag eqn: TAG. clear TAG. subst q.
  obtain [(TAGS & a & b & EQ) | [(TAGS & a & b & c & EQ) | [(TAG & a & b & c & d & e & EQ) | [[TAGS EQ] | (TAG & a & EQ)]]]] with POS by proof_check_shape; subst cs.
  - destruct TAGS as [T | [T | [T | [T | [T | T]]]]]; subst tag.
    + eapply sound_AXM. exact POS.
    + eapply sound_MP; [exact (IH _ (node_child2a _ _ _)) | exact (IH _ (node_child2b _ _ _)) | exact POS].
    + eapply sound_GEN; [exact (IH _ (node_child2a _ _ _)) | exact POS].
    + eapply sound_IMP1. exact POS.
    + eapply sound_CP. exact POS.
    + eapply sound_FA2. exact POS.
  - destruct TAGS as [T | T]; subst tag.
    + eapply sound_IMP2. exact POS.
    + eapply sound_FA3. exact POS.
  - subst tag. eapply sound_FA1. exact POS.
  - destruct TAGS as [T | [T | [T | T]]]; subst tag.
    + eapply sound_REFL. exact POS.
    + eapply sound_SYM. exact POS.
    + eapply sound_TRANS. exact POS.
    + eapply sound_REL. exact POS.
  - subst tag. eapply sound_FUN. exact POS.
Qed.

(** ** Codes of proofs *)

Section PROOF_CODE.

Context (wit : frm L_arith -> nat).

Fixpoint code_proof {ps : list (frm L_arith)} {p : frm L_arith} (pf : proof ps p) {struct pf} : nat :=
  match pf with
  | AXM p => node 0 [code_frm p; wit p]
  | MP ps1 ps2 p q pf1 pf2 => mp_code (code_proof pf1) (code_proof pf2)
  | GEN ps q x _ pf1 => node 2 [code_proof pf1; x]
  | IMP1 p q => node 3 [code_frm p; code_frm q]
  | IMP2 p q r => node 4 [code_frm p; code_frm q; code_frm r]
  | CP p q => node 5 [code_frm p; code_frm q]
  | FA1 p x t => node 6 [code_frm p; x; code_trm t; code_frm (subst_frm (one_subst x t) p); encode_list id (frm_trace (one_subst x t) (one_sigma x t) p)]
  | FA2 p x _ => node 7 [code_frm p; x]
  | FA3 p q x => node 8 [code_frm p; code_frm q; x]
  | EQN_REFL => node 9 []
  | EQN_SYM => node 10 []
  | EQN_TRANS => node 11 []
  | EQN_FUN f => node 12 [fun_index f]
  | EQN_REL R => node 13 []
  end.

End PROOF_CODE.

Lemma code_proof_spec (wit : frm L_arith -> nat) (ps : list (frm L_arith)) (p : frm L_arith) (pf : proof ps p)
  (W : forall h : frm L_arith, In h ps -> axiom_check (wit h) (code_frm h) = true)
  : proof_check (code_proof wit pf) = res (encode_list id (List.map code_frm ps)) (code_frm p).
Proof.
  revert W. induction pf; intros W; cbn [code_proof].
  - rewrite proof_check_AXM. unfold rule_AXM. rewrite is_frm_code_complete. rewrite W; [ | now left]. reflexivity.
  - assert (W1 : forall h : frm L_arith, In h ps1 -> axiom_check (wit h) (code_frm h) = true).
    { intros h IN. eapply W. eapply in_or_app. left. exact IN. }
    assert (W2 : forall h : frm L_arith, In h ps2 -> axiom_check (wit h) (code_frm h) = true).
    { intros h IN. eapply W. eapply in_or_app. right. exact IN. }
    rewrite proof_check_MP. rewrite IHpf1 by exact W1. rewrite IHpf2 by exact W2.
    unfold rule_MP. rewrite res_concl_spec. rewrite res_concl_spec. rewrite res_hyps_spec. rewrite res_hyps_spec. rewrite ltb_0_res. rewrite ltb_0_res.
    cbn [code_frm]. rewrite tag_of_node. rewrite arity_of_node. rewrite child_node. rewrite child_node. cbn [List.length List.nth Nat.eqb andb]. rewrite Nat.eqb_refl. cbn [andb].
    rewrite lcode_app_encode. rewrite List.map_app. reflexivity.
  - rewrite proof_check_GEN. rewrite IHpf; [ | exact W]. unfold rule_GEN. rewrite res_hyps_spec. rewrite res_concl_spec. rewrite ltb_0_res.
    obtain FREE with NOT_FREE by hyps_free_encode. rewrite FREE. cbn [andb]. cbn [code_frm]. reflexivity.
  - rewrite proof_check_IMP1. unfold rule_IMP1. rewrite is_frm_code_complete. rewrite is_frm_code_complete. reflexivity.
  - rewrite proof_check_IMP2. unfold rule_IMP2. rewrite is_frm_code_complete. rewrite is_frm_code_complete. rewrite is_frm_code_complete. reflexivity.
  - rewrite proof_check_CP. unfold rule_CP. rewrite is_frm_code_complete. rewrite is_frm_code_complete. reflexivity.
  - rewrite proof_check_FA1. unfold rule_FA1. rewrite is_frm_code_complete. rewrite is_trm_code_complete. rewrite <- one_sigma_eq. rewrite subst_check_one_complete. reflexivity.
  - rewrite proof_check_FA2. unfold rule_FA2. rewrite is_frm_code_complete. rewrite code_is_free_frm. unfold is_not_free_in_frm in NOT_FREE. rewrite NOT_FREE. reflexivity.
  - rewrite proof_check_FA3. unfold rule_FA3. rewrite is_frm_code_complete. rewrite is_frm_code_complete. reflexivity.
  - rewrite proof_check_REFL. reflexivity.
  - rewrite proof_check_SYM. reflexivity.
  - rewrite proof_check_TRANS. reflexivity.
  - rewrite proof_check_FUN. unfold rule_EQN_FUN. destruct f; reflexivity.
  - destruct R. rewrite proof_check_REL. reflexivity.
Qed.

Lemma prf_check_sound (q : nat) (c : nat)
  (CHECK : prf_check q c = true)
  : exists ps : list (frm L_arith), exists p : frm L_arith, code_frm p = c /\ inhabited (proof ps p) /\ (forall h : frm L_arith, In h ps -> exists w : nat, axiom_check w (code_frm h) = true).
Proof.
  unfold prf_check in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [POS EQ]. rewrite Nat.ltb_lt in POS. rewrite Nat.eqb_eq in EQ.
  obtain (ps & p & _ & C & PF & W) with POS by proof_check_sound. exists ps, p. splits; [congruence | exact PF | exact W].
Qed.

Corollary prf_check_complete (wit : frm L_arith -> nat) (ps : list (frm L_arith)) (p : frm L_arith) (pf : proof ps p)
  (W : forall h : frm L_arith, In h ps -> axiom_check (wit h) (code_frm h) = true)
  : prf_check (code_proof wit pf) (code_frm p) = true.
Proof.
  unfold prf_check. rewrite code_proof_spec with (wit := wit); [ | exact W]. rewrite res_concl_spec. rewrite Nat.eqb_refl. rewrite ltb_0_res. reflexivity.
Qed.

End PROOF_CHECKER.

(** * Effective axiomatizations and the arithmetized provability predicate *)

Lemma arith_function_symbols_hasEqDec
  : hasEqDec arith_function_symbols.
Proof.
  red. decide equality.
Defined.

Lemma arith_constant_symbols_hasEqDec
  : hasEqDec arith_constant_symbols.
Proof.
  red. decide equality.
Defined.

Lemma arith_relation_symbols_hasEqDec
  : hasEqDec arith_relation_symbols.
Proof.
  red. decide equality.
Defined.

Definition frm_eq_dec : hasEqDec (frm L_arith) :=
  @frm_hasEqDec L_arith arith_function_symbols_hasEqDec arith_constant_symbols_hasEqDec arith_relation_symbols_hasEqDec.

Lemma finite_witness (ps : list (frm L_arith)) (P : frm L_arith -> nat -> Prop)
  (EX : forall h : frm L_arith, In h ps -> exists w : nat, P h w)
  : exists wit : frm L_arith -> nat, forall h : frm L_arith, In h ps -> P h (wit h).
Proof.
  induction ps as [ | h ps IH].
  - exists (fun _ => 0). intros h [].
  - assert (IN_h : In h (h :: ps)) by now left. obtain [w Hw] with IN_h by EX.
    assert (EX' : forall h' : frm L_arith, In h' ps -> exists w' : nat, P h' w').
    { intros h' IN. eapply EX. right. exact IN. }
    obtain [wit Hwit] with EX' by IH.
    exists (fun h' => if frm_eq_dec h' h then w else wit h'). intros h' [EQ | IN].
    + subst h'. destruct (frm_eq_dec h h) as [_ | NE]; [exact Hw | contradiction (NE eq_refl)].
    + destruct (frm_eq_dec h' h) as [EQ | NE].
      * subst h'. exact Hw.
      * eapply Hwit. exact IN.
Qed.

#[projections(primitive)]
Record axiomatization (T : FolTheory.Theory L_arith) : Type :=
  { ax_check : nat -> nat -> bool
  ; ax_check_isPR : isPR2 (fun w => fun c => Nat.b2n (ax_check w c))
  ; ax_check_spec : forall c : nat, (exists w : nat, ax_check w c = true) <-> (exists p : frm L_arith, code_frm p = c /\ p \in FolTheory.ofTheory T)
  } as A.

#[global] Arguments ax_check {T}.
#[global] Arguments ax_check_isPR {T}.
#[global] Arguments ax_check_spec {T}.

Theorem Proof_theorem (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith)
  : FolTheory.ofTheory T ⊢ p <-> (exists q : nat, prf_check (ax_check A) q (code_frm p) = true).
Proof.
  split.
  - intros (ps & INCL & [pf]).
    assert (EX : forall h : frm L_arith, In h ps -> exists w : nat, ax_check A w (code_frm h) = true).
    { intros h IN. rewrite ax_check_spec. exists h. split; [reflexivity | ]. eapply INCL. rewrite E.in_fromList_iff. exact IN. }
    obtain [wit Hwit] with EX by finite_witness.
    exists (code_proof wit pf). eapply prf_check_complete. exact Hwit.
  - intros [q CHECK]. obtain (ps & p' & EQ & [pf] & W) with CHECK by prf_check_sound.
    apply code_frm_inj in EQ. subst p'. exists ps. split.
    + intros h IN. rewrite E.in_fromList_iff in IN. obtain [w Hw] with IN by W.
      assert (EX_w : exists w' : nat, ax_check A w' (code_frm h) = true) by now exists w. obtain (p'' & EQ & IN') with EX_w by ax_check_spec. apply code_frm_inj in EQ. subst p''. exact IN'.
    + exact (inhabits pf).
Qed.

(** ** The axiomatization of [Q]

  The list code of the axioms of [Q] is a closed term whose unary value is
  astronomically large; it must never be unfolded by a tactic, so it is kept
  opaque and only its defining equation is used.
*)

Definition Q_codes : nat :=
  encode_list id (List.map code_frm Q_frms).

Corollary Q_codes_eq
  : Q_codes = encode_list id (List.map code_frm Q_frms).
Proof.
  reflexivity.
Qed.

#[global] Opaque Q_codes.

Definition Q_check (w : nat) (c : nat) : bool :=
  lcode_memb c Q_codes.

Corollary Q_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (Q_check w c)).
Proof.
  unfold isPR2, Q_check. eapply isPR_lcode_memb with (f := fun v => v !! FS FZ) (g := fun _ => Q_codes); [eapply isPR_proj | eapply isPR_const].
Defined.

Lemma Q_check_spec (c : nat)
  : (exists w : nat, Q_check w c = true) <-> (exists p : frm L_arith, code_frm p = c /\ p \in FolTheory.ofTheory Q).
Proof.
  unfold Q_check. rewrite Q_codes_eq. split.
  - intros [w H]. rewrite lcode_memb_encode in H. rewrite in_map_iff in H. destruct H as (p & EQ & IN). exists p. split; [exact EQ | ]. rewrite in_ofTheory_Q_iff. exact IN.
  - intros (p & EQ & IN). exists 0. rewrite lcode_memb_encode. rewrite in_map_iff. exists p. split; [exact EQ | ]. rewrite <- in_ofTheory_Q_iff. exact IN.
Qed.

Definition Q_axiomatization : axiomatization Q :=
  {| ax_check := Q_check; ax_check_isPR := Q_check_isPR; ax_check_spec := Q_check_spec |}.

(** ** [Prf] and [Prov]

  [Prf_frm A] has the free variables [0] (the proof code) and [1] (the formula
  code) only: it is the representing formula of the checker with the output
  variable [2] set to [numeral 1] and every other variable set to [Zero].
*)

Definition prf_close : subst L_arith :=
  fun z =>
  if z <? 2 then
    Var_trm z
  else if z =? 2 then
    numeral 1
  else
    Zero.

(** Keep the checker factory symbolic while elaborating its representing
    formula. The factory remains Defined, so its program can be unfolded
    explicitly when proving the internal graph laws. *)
#[local] Opaque isPR2_prf_check.

Definition Prf_frm (T : FolTheory.Theory L_arith) (A : axiomatization T) : frm L_arith :=
  subst_frm prf_close (repr_frm (fromPrimRec (isPR_program (isPR2_prf_check (ax_check A) (ax_check_isPR A))))).

Definition Prov_frm (T : FolTheory.Theory L_arith) (A : axiomatization T) : frm L_arith :=
  Exs_frm 0 (Prf_frm T A).

#[global] Arguments Prf_frm {T}.
#[global] Arguments Prov_frm {T}.

Lemma Prf_frm_free (T : FolTheory.Theory L_arith) (A : axiomatization T) (z : ivar)
  (FREE : is_free_in_frm z (Prf_frm A) = true)
  : z < 2.
Proof.
  unfold Prf_frm in FREE. destruct (isPR2_prf_check (ax_check A) (ax_check_isPR A)) as [prog SPEC].
  rewrite <- free_in_frm_wrt_iff in FREE. destruct FREE as (x & _ & FREE). unfold prf_close in FREE.
  destruct (x <? 2) eqn: LT.
  - rewrite is_free_in_trm_Var in FREE. rewrite Nat.eqb_eq in FREE. subst z. rewrite Nat.ltb_lt in LT. exact LT.
  - destruct (x =? 2).
    + rewrite numeral_closed in FREE. discriminate FREE.
    + change Zero with (numeral 0) in FREE. rewrite numeral_closed in FREE. discriminate FREE.
Qed.

Lemma Prov_frm_free (T : FolTheory.Theory L_arith) (A : axiomatization T) (z : ivar)
  (FREE : is_free_in_frm z (Prov_frm A) = true)
  : z = 1.
Proof.
  unfold Prov_frm, Exs_frm in FREE. cbn [is_free_in_frm] in FREE. rewrite andb_true_iff in FREE. destruct FREE as [FREE NE].
  rewrite negb_true_iff in NE. rewrite Nat.eqb_neq in NE. apply Prf_frm_free in FREE. lia.
Qed.

(** ** Numeralwise properties of [Prf] *)

(** [diag_env n m] sends the variable [0] to [n], the variable [1] to [m] and every other variable to [0]. *)

Definition diag_env (n : nat) (m : nat) : ivar -> nat :=
  fun z =>
  if z =? 0 then
    n
  else if z =? 1 then
    m
  else
    0.

Lemma Prf_subst_numeral (prog : PrimRec 2) (env : ivar -> nat)
  : subst_frm (numeral_subst env) (subst_frm prf_close (repr_frm (fromPrimRec prog))) = subst_frm (numeral_subst (fun z => if z <? 2 then env z else if z =? 2 then 1 else 0)) (repr_frm (fromPrimRec prog)).
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _.
  unfold subst_compose, prf_close, numeral_subst. cbv beta. destruct (z <? 2).
  - rewrite subst_trm_Var'. reflexivity.
  - destruct (z =? 2).
    + eapply subst_trm_numeral.
    + change Zero with (numeral 0). eapply subst_trm_numeral.
Qed.

Theorem Prf_check_true (T : FolTheory.Theory L_arith) (A : axiomatization T) (q : nat) (c : nat)
  (CHECK : prf_check (ax_check A) q c = true)
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst (diag_env q c)) (Prf_frm A).
Proof.
  unfold Prf_frm. destruct (isPR2_prf_check (ax_check A) (ax_check_isPR A)) as [prog SPEC].
  rewrite Prf_subst_numeral. eapply repr_frm_true. cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb].
  pose proof (SPEC (VCons 1 q (VCons 0 c VNil))) as SPEC_q. obtain H with SPEC_q by fromPrimRec_good.
  change (VCons 1 q (VCons 0 c VNil) !! FZ) with q in H. change (VCons 1 q (VCons 0 c VNil) !! FS FZ) with c in H.
  rewrite CHECK in H. exact H.
Qed.

Theorem Prf_check_false (T : FolTheory.Theory L_arith) (A : axiomatization T) (q : nat) (c : nat)
  (CHECK : prf_check (ax_check A) q c = false)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (numeral_subst (diag_env q c)) (Prf_frm A)).
Proof.
  unfold Prf_frm. destruct (isPR2_prf_check (ax_check A) (ax_check_isPR A)) as [prog SPEC].
  rewrite Prf_subst_numeral. eapply repr_frm_false with (m := 0).
  - cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb].
    pose proof (SPEC (VCons 1 q (VCons 0 c VNil))) as SPEC_q. obtain H with SPEC_q by fromPrimRec_good.
    change (VCons 1 q (VCons 0 c VNil) !! FZ) with q in H. change (VCons 1 q (VCons 0 c VNil) !! FS FZ) with c in H.
    rewrite CHECK in H. exact H.
  - cbn [Nat.ltb Nat.leb Nat.eqb]. lia.
Qed.

Theorem Prf_true (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith)
  (PROVE : FolTheory.ofTheory T ⊢ p)
  : exists q : nat, FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst (diag_env q (code_frm p))) (Prf_frm A).
Proof.
  rewrite Proof_theorem with (A := A) in PROVE. destruct PROVE as [q CHECK]. exists q.
  eapply Prf_check_true. exact CHECK.
Qed.

Theorem Prf_false (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith) (q : nat)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ p)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (numeral_subst (diag_env q (code_frm p))) (Prf_frm A)).
Proof.
  eapply Prf_check_false.
  destruct (prf_check (ax_check A) q (code_frm p)) eqn: CHECK; [ | reflexivity].
  contradiction NOT_PROVE. rewrite Proof_theorem with (A := A). exists q. exact CHECK.
Qed.

(** ** Existential quantifiers under substitution *)

Definition exs_chi (s : subst L_arith) (y : ivar) (C : frm L_arith) : ivar :=
  chi_frm s (All_frm y (Neg_frm C)).

Corollary exs_subst (s : subst L_arith) (y : ivar) (C : frm L_arith)
  : subst_frm s (Exs_frm y C) = Exs_frm (exs_chi s y C) (subst_frm (cons_subst y (Var_trm (exs_chi s y C)) s) C).
Proof.
  reflexivity.
Qed.

Lemma exs_body_inst (s : subst L_arith) (y : ivar) (C : frm L_arith) (t : trm L_arith)
  : subst_frm (one_subst (exs_chi s y C) t) (subst_frm (cons_subst y (Var_trm (exs_chi s y C)) s) C) = subst_frm (cons_subst y t s) C.
Proof.
  pose proof (subst_frm_cons_chi s y (Neg_frm C) t) as EQ.
  change (Neg_frm (subst_frm (one_subst (exs_chi s y C) t) (subst_frm (cons_subst y (Var_trm (exs_chi s y C)) s) C)) = Neg_frm (subst_frm (cons_subst y t s) C)) in EQ.
  injection EQ as EQ'. exact EQ'.
Qed.

(** ** [Prov] with a numeral substituted for the formula variable *)

Definition prov_chi (T : FolTheory.Theory L_arith) (A : axiomatization T) (n : nat) : ivar :=
  chi_frm (one_subst 1 (numeral n)) (All_frm 0 (Neg_frm (Prf_frm A))).

Definition prov_body (T : FolTheory.Theory L_arith) (A : axiomatization T) (n : nat) : frm L_arith :=
  subst_frm (cons_subst 0 (Var_trm (prov_chi T A n)) (one_subst 1 (numeral n))) (Prf_frm A).

#[global] Arguments prov_chi {T}.
#[global] Arguments prov_body {T}.

Corollary Prov_subst (T : FolTheory.Theory L_arith) (A : axiomatization T) (n : nat)
  : subst_frm (one_subst 1 (numeral n)) (Prov_frm A) = Exs_frm (prov_chi A n) (prov_body A n).
Proof.
  reflexivity.
Qed.

Corollary prov_body_inst_term (T : FolTheory.Theory L_arith) (A : axiomatization T) (n : nat) (t : trm L_arith)
  : subst_frm (one_subst (prov_chi A n) t) (prov_body A n) = subst_frm (cons_subst 0 t (one_subst 1 (numeral n))) (Prf_frm A).
Proof.
  eapply exs_body_inst with (s := one_subst 1 (numeral n)) (y := 0) (C := Prf_frm A) (t := t).
Qed.

Lemma prov_body_inst (T : FolTheory.Theory L_arith) (A : axiomatization T) (n : nat) (q : nat)
  : subst_frm (one_subst (prov_chi A n) (numeral q)) (prov_body A n) = subst_frm (numeral_subst (diag_env q n)) (Prf_frm A).
Proof.
  rewrite prov_body_inst_term.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREEz. apply Prf_frm_free in FREEz.
  destruct (Nat.eq_dec z 0) as [EQ0 | NE0].
  - subst z. rewrite cons_subst_same. unfold numeral_subst, diag_env. reflexivity.
  - assert (EQ1 : z = 1) by lia. subst z. rewrite cons_subst_other by lia. rewrite one_subst_same. unfold numeral_subst, diag_env. reflexivity.
Qed.

(** * The diagonal function and the diagonal lemma

  The diagonal function maps the code of a formula [p] to the code of
  [p[0 := numeral (code p)]]. Since substitution is verified from a trace
  rather than computed, the function is defined by an unbounded search for
  the trace, i.e. as a μ-recursive program; representability in [Q] only
  needs [MuRecSpec].
*)

Definition numeral_code : nat -> nat :=
  primRec1 (node 1 []) (fun _ => fun acc => node 2 [acc]).

Corollary numeral_code_spec (n : nat)
  : numeral_code n = code_trm (numeral n).
Proof.
  induction n as [ | n IH]; [reflexivity | ]. unfold numeral_code in *. cbn [primRec1]. rewrite IH. reflexivity.
Qed.

Corollary isPR1_numeral_code
  : isPR1 numeral_code.
Proof.
  unfold numeral_code. eapply isPR1_primRec. unfold isPR2. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR1_numeral_code : pr.

Definition diag_check (n : nat) (k : nat) : bool :=
  subst_check (one_sigma' 0 (numeral_code n)) n (cp_fst k) (cp_snd k).

Corollary isPR2_diag_g
  : isPR2 (fun k => fun n => 1 - Nat.b2n (diag_check n k)).
Proof.
  unfold isPR2, diag_check. auto 30 with pr.
Qed.

Definition diag_g_prog : PrimRec 2 :=
  match isPR2_diag_g with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary diag_g_prog_spec (k : nat) (n : nat)
  : PrimRecSpec 2 diag_g_prog (VCons 1 k (VCons 0 n VNil)) (1 - Nat.b2n (diag_check n k)).
Proof.
  unfold diag_g_prog. destruct isPR2_diag_g as [prog SPEC]. exact (SPEC (VCons 1 k (VCons 0 n VNil))).
Qed.

Definition cp_fst_prog : PrimRec 1 :=
  match isPR1_cp_fst with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary cp_fst_prog_spec (x : nat)
  : PrimRecSpec 1 cp_fst_prog (VCons 0 x VNil) (cp_fst x).
Proof.
  unfold cp_fst_prog. destruct isPR1_cp_fst as [prog SPEC]. exact (SPEC (VCons 0 x VNil)).
Qed.

Definition diag_prog : MuRec 1 :=
  MR_compose (MRs_cons (MR_mu (fromPrimRec diag_g_prog)) MRs_nil) (fromPrimRec cp_fst_prog).

Lemma diag_spec (p : frm L_arith)
  : MuRecSpec 1 diag_prog (VCons 0 (code_frm p) VNil) (code_frm (subst_frm (one_subst 0 (numeral (code_frm p))) p)).
Proof.
  set (n := code_frm p). set (r := code_frm (subst_frm (one_subst 0 (numeral n)) p)).
  set (tr := encode_list id (frm_trace (one_subst 0 (numeral n)) (one_sigma 0 (numeral n)) p)).
  assert (CHECK : diag_check n (cpInv r tr) = true).
  { unfold diag_check. rewrite cp_fst_spec. rewrite cp_snd_spec. rewrite numeral_code_spec. rewrite <- one_sigma_eq. eapply subst_check_one_complete. }
  set (P := fun k : nat => fun _ : Vector.t nat 0 => diag_check n k).
  set (z := bmin P (S (cpInv r tr)) VNil).
  assert (Z_LT : z < S (cpInv r tr)).
  { assert (LT_r : cpInv r tr < S (cpInv r tr)) by lia. pose proof (bmin_min P (S (cpInv r tr)) VNil (cpInv r tr) LT_r CHECK) as LE. lia. }
  assert (Z_TRUE : diag_check n z = true).
  { exact (bmin_true P (S (cpInv r tr)) VNil Z_LT). }
  assert (Z_MIN : forall y : nat, y < z -> diag_check n y = false).
  { intros y LT. exact (bmin_false P (S (cpInv r tr)) VNil y LT). }
  assert (Z_R : cp_fst z = r).
  { unfold diag_check in Z_TRUE. rewrite numeral_code_spec in Z_TRUE. rewrite <- one_sigma_eq in Z_TRUE.
    exact (subst_check_one_sound 0 (numeral n) p (cp_fst z) (cp_snd z) Z_TRUE).
  }
  unfold diag_prog. rewrite <- Z_R.
  eapply MR_compose_spec with (ys := VCons 0 z VNil).
  - eapply MRs_cons_spec; [ | eapply MRs_nil_spec].
    eapply MR_mu_spec.
    + pose proof (diag_g_prog_spec z n) as SPEC_z. obtain SPEC with SPEC_z by fromPrimRec_good. rewrite Z_TRUE in SPEC. change (1 - Nat.b2n true) with 0 in SPEC. exact SPEC.
    + intros y LT. pose proof (diag_g_prog_spec y n) as SPEC_y. obtain SPEC with SPEC_y by fromPrimRec_good. rewrite Z_MIN in SPEC by exact LT. change (1 - Nat.b2n false) with 1 in SPEC.
      exists 1. split; [lia | exact SPEC].
  - eapply fromPrimRec_good. eapply cp_fst_prog_spec.
Qed.

(** ** The representing formula of the diagonal function with free variables [0] and [1] only *)

Definition close_subst (k : nat) : subst L_arith :=
  fun z => if z <? k then Var_trm z else Zero.

Definition Diag_frm : frm L_arith :=
  subst_frm (close_subst 2) (repr_frm diag_prog).

Lemma Diag_frm_free (z : ivar)
  (FREE : is_free_in_frm z Diag_frm = true)
  : z < 2.
Proof.
  unfold Diag_frm in FREE. rewrite <- free_in_frm_wrt_iff in FREE. destruct FREE as (x & _ & FREE). unfold close_subst in FREE.
  destruct (x <? 2) eqn: LT.
  - rewrite is_free_in_trm_Var in FREE. rewrite Nat.eqb_eq in FREE. subst z. rewrite Nat.ltb_lt in LT. exact LT.
  - change Zero with (numeral 0) in FREE. rewrite numeral_closed in FREE. discriminate FREE.
Qed.

Lemma Diag_subst_numeral (env : ivar -> nat)
  : subst_frm (numeral_subst env) Diag_frm = subst_frm (numeral_subst (fun z => if z <? 2 then env z else 0)) (repr_frm diag_prog).
Proof.
  unfold Diag_frm. rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _.
  unfold subst_compose, close_subst, numeral_subst. cbv beta. destruct (z <? 2).
  - rewrite subst_trm_Var'. reflexivity.
  - change Zero with (numeral 0). eapply subst_trm_numeral.
Qed.

Lemma Diag_subst_var (env : ivar -> nat) (y : ivar)
  : subst_frm (cons_subst 1 (Var_trm y) (numeral_subst env)) Diag_frm = subst_frm (cons_subst 1 (Var_trm y) (numeral_subst (fun z => if z <? 2 then env z else 0))) (repr_frm diag_prog).
Proof.
  unfold Diag_frm. rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _.
  unfold subst_compose, close_subst. destruct (Nat.eq_dec z 1) as [EQ | NE].
  - subst z. cbn [Nat.ltb Nat.leb]. rewrite subst_trm_Var'. rewrite cons_subst_same. rewrite cons_subst_same. reflexivity.
  - rewrite cons_subst_other by exact NE. destruct (z <? 2) eqn: LT.
    + rewrite subst_trm_Var'. rewrite cons_subst_other by exact NE. unfold numeral_subst. cbv beta. rewrite LT. reflexivity.
    + change Zero with (numeral 0). rewrite subst_trm_numeral. unfold numeral_subst. cbv beta. rewrite LT. reflexivity.
Qed.

Definition dcode (p : frm L_arith) : nat :=
  code_frm (subst_frm (one_subst 0 (numeral (code_frm p))) p).

Corollary Diag_true (p : frm L_arith)
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst (diag_env (code_frm p) (dcode p))) Diag_frm.
Proof.
  rewrite Diag_subst_numeral. eapply repr_frm_true. cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb]. eapply diag_spec.
Qed.

Corollary Diag_unique (p : frm L_arith) (y : ivar)
  : FolTheory.ofTheory Q ⊢ Imp_frm (subst_frm (cons_subst 1 (Var_trm y) (numeral_subst (diag_env (code_frm p) 0))) Diag_frm) (Eqn_frm (Var_trm y) (numeral (dcode p))).
Proof.
  rewrite Diag_subst_var. eapply repr_frm_unique. cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb]. eapply diag_spec.
Qed.

(** ** The diagonal lemma *)

Definition fixed_point (F : frm L_arith) : frm L_arith :=
  subst_frm (one_subst 0 (numeral (code_frm (All_frm 1 (Imp_frm Diag_frm F))))) (All_frm 1 (Imp_frm Diag_frm F)).

Lemma closed_subst_one (F : frm L_arith) (t : trm L_arith) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  (CLOSED : forall z : ivar, is_free_in_trm z t = false)
  : is_free_in_frm z (subst_frm (one_subst 1 t) F) = false.
Proof.
  eapply Diagonal.closed_subst_one; [exact FREE | exact CLOSED].
Qed.

Lemma fixed_point_closed (F : frm L_arith) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  : is_free_in_frm z (fixed_point F) = false.
Proof.
  eapply Diagonal.fixed_point_closed; [intros n x; eapply numeral_closed | exact Diag_frm_free | exact FREE].
Qed.

Theorem diagonal_lemma (F : frm L_arith)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  : FolTheory.ofTheory Q ⊢ Iff_frm (fixed_point F) (subst_frm (one_subst 1 (numeral (code_frm (fixed_point F)))) F).
Proof.
  eapply Diagonal.diagonal_lemma.
  - exact Q_is_not_free.
  - intros n x. eapply numeral_closed.
  - exact Diag_frm_free.
  - exact Diag_true.
  - exact Diag_unique.
  - exact FREE.
Qed.
