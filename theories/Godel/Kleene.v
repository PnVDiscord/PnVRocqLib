Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** * Kleene's normal form, the universal program and the computational first incompleteness theorem

  A computation of a [MuRec] program is certified by a trace: a list of
  entries [(e, args, y, w)] claiming that the program with code [e] applied
  to the arguments with list code [args] returns [y], where [w] is auxiliary
  witness data (the intermediate values of a composition or of a primitive
  recursion step). Every entry is checked against the other entries of the
  trace, so the checker is primitive recursive and [MuRecSpec] is the
  projection of a primitive recursive predicate (Kleene's normal form). The
  universal program searches for a trace. No classical axiom is used.
*)

#[local] Hint Resolve isPR2_node2 isPR1_node1 isPR1_tag_of isPR2_child isPR1_arity_of : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_])) => simple eapply isPR1_compose with (f := fun a => node tag [a]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_; _])) => simple eapply isPR2_compose with (f := fun a => fun b => node tag [a; b]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (if _ then _ else _))) => simple eapply isPR_b2n_if : pr.

(** ** Codes of programs

  Tags: 0 successor, 1 zero, 2 projection [i], 3 composition [gs; h] where
  [gs] is the list code of the codes of the components, 4 primitive
  recursion [g; h], 5 minimization [g].
*)

Fixpoint code_MuRec {k : nat} (p : MuRec k) {struct p} : nat :=
  match p with
  | MR_succ => node 0 []
  | MR_zero => node 1 []
  | MR_proj i => node 2 [Fin.evalFin i]
  | MR_compose gs h => node 3 [encode_list id (code_MuRecs gs); code_MuRec h]
  | MR_primRec g h => node 4 [code_MuRec g; code_MuRec h]
  | MR_mu g => node 5 [code_MuRec g]
  end
with code_MuRecs {n : nat} {m : nat} (gs : MuRecs n m) {struct gs} : list nat :=
  match gs with
  | MRs_nil => []
  | MRs_cons f fs => code_MuRec f :: code_MuRecs fs
  end.

Corollary code_MuRecs_length (n : nat) (m : nat) (gs : MuRecs n m)
  : List.length (code_MuRecs gs) = m.
Proof.
  induction gs as [ | n m f fs IH]; simpl; [reflexivity | ]. rewrite IH. reflexivity.
Qed.

(** ** Trace entries *)

Definition mu_entry (e : nat) (args : nat) (y : nat) (w : nat) : nat :=
  cpInv e (cpInv args (cpInv y w)).

Definition mu_e : nat -> nat :=
  cp_fst.

Definition mu_args (en : nat) : nat :=
  cp_fst (cp_snd en).

Definition mu_y (en : nat) : nat :=
  cp_fst (cp_snd (cp_snd en)).

Definition mu_w (en : nat) : nat :=
  cp_snd (cp_snd (cp_snd en)).

Corollary mu_e_spec (e : nat) (args : nat) (y : nat) (w : nat)
  : mu_e (mu_entry e args y w) = e.
Proof.
  unfold mu_e, mu_entry. eapply cp_fst_spec.
Qed.

Corollary mu_args_spec (e : nat) (args : nat) (y : nat) (w : nat)
  : mu_args (mu_entry e args y w) = args.
Proof.
  unfold mu_args, mu_entry. rewrite cp_snd_spec. eapply cp_fst_spec.
Qed.

Corollary mu_y_spec (e : nat) (args : nat) (y : nat) (w : nat)
  : mu_y (mu_entry e args y w) = y.
Proof.
  unfold mu_y, mu_entry. rewrite cp_snd_spec. rewrite cp_snd_spec. eapply cp_fst_spec.
Qed.

Corollary mu_w_spec (e : nat) (args : nat) (y : nat) (w : nat)
  : mu_w (mu_entry e args y w) = w.
Proof.
  unfold mu_w, mu_entry. rewrite cp_snd_spec. rewrite cp_snd_spec. eapply cp_snd_spec.
Qed.

Corollary cp_eta (c : nat)
  : cpInv (cp_fst c) (cp_snd c) = c.
Proof.
  rewrite cp_fst_cp. rewrite cp_snd_cp. eapply cpInv_leftInv.
Qed.

Corollary mu_entry_eta (en : nat)
  : mu_entry (mu_e en) (mu_args en) (mu_y en) (mu_w en) = en.
Proof.
  unfold mu_entry, mu_e, mu_args, mu_y, mu_w. repeat rewrite cp_eta. reflexivity.
Qed.

Corollary isPR1_mu_e
  : isPR1 mu_e.
Proof.
  unfold isPR1, mu_e. auto with pr.
Qed.

Corollary isPR1_mu_args
  : isPR1 mu_args.
Proof.
  unfold isPR1, mu_args. auto with pr.
Qed.

Corollary isPR1_mu_y
  : isPR1 mu_y.
Proof.
  unfold isPR1, mu_y. auto with pr.
Qed.

Corollary isPR1_mu_w
  : isPR1 mu_w.
Proof.
  unfold isPR1, mu_w. auto with pr.
Qed.

#[local] Hint Resolve isPR1_mu_e isPR1_mu_args isPR1_mu_y isPR1_mu_w : pr.

(** [mu_has tr e args y] holds when some entry of [tr] claims [e(args) = y]; [mu_has_pos tr e args] when some entry claims a positive value. *)

Definition mu_has (tr : nat) (e : nat) (args : nat) (y : nat) : bool :=
  lcode_existsb (n := 3) (fun en => fun v => (mu_e en =? v !! FZ) && (mu_args en =? v !! FS FZ) && (mu_y en =? v !! FS (FS FZ))) tr (VCons 2 e (VCons 1 args (VCons 0 y VNil))).

Definition mu_has_pos (tr : nat) (e : nat) (args : nat) : bool :=
  lcode_existsb (n := 2) (fun en => fun v => (mu_e en =? v !! FZ) && (mu_args en =? v !! FS FZ) && (0 <? mu_y en)) tr (VCons 1 e (VCons 0 args VNil)).

Lemma mu_has_encode (es : list nat) (e : nat) (args : nat) (y : nat)
  : mu_has (encode_list id es) e args y = true <-> (exists w : nat, In (mu_entry e args y w) es).
Proof.
  unfold mu_has. rewrite lcode_existsb_encode. split.
  - intros (en & IN & EQ). simpl in EQ. rewrite andb_true_iff in EQ. rewrite andb_true_iff in EQ. destruct EQ as [[EQe EQargs] EQy].
    rewrite Nat.eqb_eq in EQe, EQargs, EQy. exists (mu_w en). rewrite <- EQe. rewrite <- EQargs. rewrite <- EQy. rewrite mu_entry_eta. exact IN.
  - intros [w IN]. exists (mu_entry e args y w). split; [exact IN | ]. simpl.
    rewrite mu_e_spec. rewrite mu_args_spec. rewrite mu_y_spec. repeat rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma mu_has_pos_encode (es : list nat) (e : nat) (args : nat)
  : mu_has_pos (encode_list id es) e args = true <-> (exists y : nat, exists w : nat, 0 < y /\ In (mu_entry e args y w) es).
Proof.
  unfold mu_has_pos. rewrite lcode_existsb_encode. split.
  - intros (en & IN & EQ). simpl in EQ. rewrite andb_true_iff in EQ. rewrite andb_true_iff in EQ. destruct EQ as [[EQe EQargs] POS].
    rewrite Nat.eqb_eq in EQe, EQargs. rewrite Nat.ltb_lt in POS. exists (mu_y en), (mu_w en). split; [exact POS | ].
    rewrite <- EQe. rewrite <- EQargs. rewrite mu_entry_eta. exact IN.
  - intros (y & w & POS & IN). exists (mu_entry e args y w). split; [exact IN | ]. simpl.
    rewrite mu_e_spec. rewrite mu_args_spec. rewrite mu_y_spec. repeat rewrite Nat.eqb_refl. rewrite <- Nat.ltb_lt in POS. rewrite POS. reflexivity.
Qed.

Corollary mu_has_mono (es : list nat) (es' : list nat) (e : nat) (args : nat) (y : nat)
  (INCL : forall en : nat, In en es -> In en es')
  (HAS : mu_has (encode_list id es) e args y = true)
  : mu_has (encode_list id es') e args y = true.
Proof.
  rewrite mu_has_encode in HAS |- *. destruct HAS as [w IN]. exists w. eapply INCL. exact IN.
Qed.

Corollary mu_has_pos_mono (es : list nat) (es' : list nat) (e : nat) (args : nat)
  (INCL : forall en : nat, In en es -> In en es')
  (HAS : mu_has_pos (encode_list id es) e args = true)
  : mu_has_pos (encode_list id es') e args = true.
Proof.
  rewrite mu_has_pos_encode in HAS |- *. destruct HAS as (y & w & POS & IN). exists y, w. split; [exact POS | ]. eapply INCL. exact IN.
Qed.

Lemma isPR4_mu_has
  : isPR4 (fun tr => fun e => fun args => fun y => Nat.b2n (mu_has tr e args y)).
Proof.
  unfold isPR4, mu_has.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (lcode_existsb (n := 3) (fun en => fun v => (mu_e en =? v !! FZ) && (mu_args en =? v !! FS FZ) && (mu_y en =? v !! FS (FS FZ))) (V.head w) (V.tail w))) (VCons 3 (v !! FZ) (VCons 2 (v !! FS FZ) (VCons 1 (v !! FS (FS FZ)) (VCons 0 (v !! FS (FS (FS FZ))) VNil))))).
  - eapply isPR_compose with (gs := fun v => VCons 3 (v !! FZ) (VCons 2 (v !! FS FZ) (VCons 1 (v !! FS (FS FZ)) (VCons 0 (v !! FS (FS (FS FZ))) VNil)))) (h := fun w => Nat.b2n (lcode_existsb (n := 3) (fun en => fun v => (mu_e en =? v !! FZ) && (mu_args en =? v !! FS FZ) && (mu_y en =? v !! FS (FS FZ))) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lcode_existsb. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Qed.

Lemma isPR3_mu_has_pos
  : isPR3 (fun tr => fun e => fun args => Nat.b2n (mu_has_pos tr e args)).
Proof.
  unfold isPR3, mu_has_pos.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (lcode_existsb (n := 2) (fun en => fun v => (mu_e en =? v !! FZ) && (mu_args en =? v !! FS FZ) && (0 <? mu_y en)) (V.head w) (V.tail w))) (VCons 2 (v !! FZ) (VCons 1 (v !! FS FZ) (VCons 0 (v !! FS (FS FZ)) VNil)))).
  - eapply isPR_compose with (gs := fun v => VCons 2 (v !! FZ) (VCons 1 (v !! FS FZ) (VCons 0 (v !! FS (FS FZ)) VNil))) (h := fun w => Nat.b2n (lcode_existsb (n := 2) (fun en => fun v => (mu_e en =? v !! FZ) && (mu_args en =? v !! FS FZ) && (0 <? mu_y en)) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lcode_existsb. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Qed.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (mu_has _ _ _ _))) => simple eapply isPR4_compose with (f := fun tr => fun e => fun args => fun y => Nat.b2n (mu_has tr e args y)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (mu_has_pos _ _ _))) => simple eapply isPR3_compose with (f := fun tr => fun e => fun args => Nat.b2n (mu_has_pos tr e args)) : pr.
#[local] Hint Resolve isPR4_mu_has isPR3_mu_has_pos : pr.

(** ** The checker for one entry *)

(** [compose_ok tr gs args w] checks that the [j]-th component code of [gs] applied to [args] has the [j]-th value of [w] in [tr], for every [j]. *)

Definition compose_ok (tr : nat) (gs : nat) (args : nat) (w : nat) : bool :=
  ball (n := 4) (fun j => fun v => mu_has (v !! FZ) (lcode_nth (v !! FS FZ) j) (v !! FS (FS FZ)) (lcode_nth (v !! FS (FS (FS FZ))) j)) (lcode_length gs) (VCons 3 tr (VCons 2 gs (VCons 1 args (VCons 0 w VNil)))).

(** [mu_below_ok tr g args y] checks that [g] applied to [i :: args] has a positive value in [tr] for every [i < y]. *)

Definition mu_below_ok (tr : nat) (g : nat) (args : nat) (y : nat) : bool :=
  ball (n := 3) (fun i => fun v => mu_has_pos (v !! FZ) (v !! FS FZ) (lcode_cons i (v !! FS (FS FZ)))) y (VCons 2 tr (VCons 1 g (VCons 0 args VNil))).

Corollary compose_ok_spec (tr : nat) (gs : nat) (args : nat) (w : nat)
  : compose_ok tr gs args w = true <-> (forall j : nat, j < lcode_length gs -> mu_has tr (lcode_nth gs j) args (lcode_nth w j) = true).
Proof.
  unfold compose_ok. rewrite ball_spec. simpl. reflexivity.
Qed.

Corollary mu_below_ok_spec (tr : nat) (g : nat) (args : nat) (y : nat)
  : mu_below_ok tr g args y = true <-> (forall i : nat, i < y -> mu_has_pos tr g (lcode_cons i args) = true).
Proof.
  unfold mu_below_ok. rewrite ball_spec. simpl. reflexivity.
Qed.

Lemma isPR4_compose_ok
  : isPR4 (fun tr => fun gs => fun args => fun w => Nat.b2n (compose_ok tr gs args w)).
Proof.
  unfold isPR4, compose_ok.
  eapply isPR_ext with (f := fun v => (fun u => Nat.b2n (ball (n := 4) (fun j => fun v => mu_has (v !! FZ) (lcode_nth (v !! FS FZ) j) (v !! FS (FS FZ)) (lcode_nth (v !! FS (FS (FS FZ))) j)) (V.head u) (V.tail u))) (VCons 4 (lcode_length (v !! FS FZ)) (VCons 3 (v !! FZ) (VCons 2 (v !! FS FZ) (VCons 1 (v !! FS (FS FZ)) (VCons 0 (v !! FS (FS (FS FZ))) VNil)))))).
  - eapply isPR_compose with (gs := fun v => VCons 4 (lcode_length (v !! FS FZ)) (VCons 3 (v !! FZ) (VCons 2 (v !! FS FZ) (VCons 1 (v !! FS (FS FZ)) (VCons 0 (v !! FS (FS (FS FZ))) VNil))))) (h := fun u => Nat.b2n (ball (n := 4) (fun j => fun v => mu_has (v !! FZ) (lcode_nth (v !! FS FZ) j) (v !! FS (FS FZ)) (lcode_nth (v !! FS (FS (FS FZ))) j)) (V.head u) (V.tail u))).
    + eapply isPRs_cons; [auto 30 with pr | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_ball. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Qed.

Lemma isPR4_mu_below_ok
  : isPR4 (fun tr => fun g => fun args => fun y => Nat.b2n (mu_below_ok tr g args y)).
Proof.
  unfold isPR4, mu_below_ok.
  eapply isPR_ext with (f := fun v => (fun u => Nat.b2n (ball (n := 3) (fun i => fun v => mu_has_pos (v !! FZ) (v !! FS FZ) (lcode_cons i (v !! FS (FS FZ)))) (V.head u) (V.tail u))) (VCons 3 (v !! FS (FS (FS FZ))) (VCons 2 (v !! FZ) (VCons 1 (v !! FS FZ) (VCons 0 (v !! FS (FS FZ)) VNil))))).
  - eapply isPR_compose with (gs := fun v => VCons 3 (v !! FS (FS (FS FZ))) (VCons 2 (v !! FZ) (VCons 1 (v !! FS FZ) (VCons 0 (v !! FS (FS FZ)) VNil)))) (h := fun u => Nat.b2n (ball (n := 3) (fun i => fun v => mu_has_pos (v !! FZ) (v !! FS FZ) (lcode_cons i (v !! FS (FS FZ)))) (V.head u) (V.tail u))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_ball. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Qed.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (compose_ok _ _ _ _))) => simple eapply isPR4_compose with (f := fun tr => fun gs => fun args => fun w => Nat.b2n (compose_ok tr gs args w)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (mu_below_ok _ _ _ _))) => simple eapply isPR4_compose with (f := fun tr => fun g => fun args => fun y => Nat.b2n (mu_below_ok tr g args y)) : pr.
#[local] Hint Resolve isPR4_compose_ok isPR4_mu_below_ok : pr.

Definition mu_ok' (tr : nat) (e : nat) (args : nat) (y : nat) (w : nat) : bool :=
  if tag_of e =? 0 then
    y =? S (lcode_hd args)
  else if tag_of e =? 1 then
    y =? 0
  else if tag_of e =? 2 then
    y =? lcode_nth args (child e 0)
  else if tag_of e =? 3 then
    (lcode_length w =? lcode_length (child e 0)) && compose_ok tr (child e 0) args w && mu_has tr (child e 1) w y
  else if tag_of e =? 4 then
    if lcode_hd args =? 0 then mu_has tr (child e 0) (lcode_tl args) y else mu_has tr e (lcode_cons (pred (lcode_hd args)) (lcode_tl args)) w && mu_has tr (child e 1) (lcode_cons (pred (lcode_hd args)) (lcode_cons w (lcode_tl args))) y
  else if tag_of e =? 5 then
    mu_has tr (child e 0) (lcode_cons y args) 0 && mu_below_ok tr (child e 0) args y
  else
    false.

Definition mu_ok (tr : nat) (en : nat) : bool :=
  mu_ok' tr (mu_e en) (mu_args en) (mu_y en) (mu_w en).

Corollary mu_ok_entry (tr : nat) (e : nat) (args : nat) (y : nat) (w : nat)
  : mu_ok tr (mu_entry e args y w) = mu_ok' tr e args y w.
Proof.
  unfold mu_ok. rewrite mu_e_spec. rewrite mu_args_spec. rewrite mu_y_spec. rewrite mu_w_spec. reflexivity.
Qed.

Definition mu_trace_ok (tr : nat) : bool :=
  lcode_forallb (n := 1) (fun en => fun v => mu_ok (V.head v) en) tr (VCons 0 tr VNil).

Corollary mu_trace_ok_encode (es : list nat)
  : mu_trace_ok (encode_list id es) = true <-> (forall en : nat, In en es -> mu_ok (encode_list id es) en = true).
Proof.
  unfold mu_trace_ok. rewrite lcode_forallb_encode. simpl V.head. reflexivity.
Qed.

Corollary isPR5_mu_ok'
  : isPR5 (fun tr => fun e => fun args => fun y => fun w => Nat.b2n (mu_ok' tr e args y w)).
Proof.
  unfold isPR5, mu_ok'. auto 40 with pr.
Qed.

#[local] Hint Resolve isPR5_mu_ok' : pr.

Corollary isPR2_mu_ok
  : isPR2 (fun tr => fun en => Nat.b2n (mu_ok tr en)).
Proof.
  unfold isPR2, mu_ok. eapply isPR5_compose with (f := fun tr => fun e => fun args => fun y => fun w => Nat.b2n (mu_ok' tr e args y w)); auto 30 with pr.
Qed.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (mu_ok _ _))) => simple eapply isPR2_compose with (f := fun tr => fun en => Nat.b2n (mu_ok tr en)) : pr.
#[local] Hint Resolve isPR2_mu_ok : pr.

Lemma isPR1_mu_trace_ok
  : isPR1 (fun tr => Nat.b2n (mu_trace_ok tr)).
Proof.
  unfold isPR1, mu_trace_ok.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (lcode_forallb (n := 1) (fun en => fun v => mu_ok (V.head v) en) (V.head w) (V.tail w))) (VCons 1 (v !! FZ) (VCons 0 (v !! FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => VCons 1 (v !! FZ) (VCons 0 (v !! FZ) VNil)) (h := fun w => Nat.b2n (lcode_forallb (n := 1) (fun en => fun v => mu_ok (V.head v) en) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_lcode_forallb. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Qed.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (mu_trace_ok _))) => simple eapply isPR1_compose with (f := fun tr => Nat.b2n (mu_trace_ok tr)) : pr.
#[local] Hint Resolve isPR1_mu_trace_ok : pr.

(** ** The checker on the codes of the constructors *)

Corollary mu_ok'_node (tr : nat) (tag : nat) (cs : list nat) (args : nat) (y : nat) (w : nat)
  : mu_ok' tr (node tag cs) args y w = if tag =? 0 then y =? S (lcode_hd args) else if tag =? 1 then y =? 0 else if tag =? 2 then y =? lcode_nth args (List.nth 0 cs 0) else if tag =? 3 then (lcode_length w =? lcode_length (List.nth 0 cs 0)) && compose_ok tr (List.nth 0 cs 0) args w && mu_has tr (List.nth 1 cs 0) w y else if tag =? 4 then (if lcode_hd args =? 0 then mu_has tr (List.nth 0 cs 0) (lcode_tl args) y else mu_has tr (node tag cs) (lcode_cons (pred (lcode_hd args)) (lcode_tl args)) w && mu_has tr (List.nth 1 cs 0) (lcode_cons (pred (lcode_hd args)) (lcode_cons w (lcode_tl args))) y) else if tag =? 5 then mu_has tr (List.nth 0 cs 0) (lcode_cons y args) 0 && mu_below_ok tr (List.nth 0 cs 0) args y else false.
Proof.
  unfold mu_ok'. rewrite tag_of_node. repeat rewrite child_node. reflexivity.
Qed.

Corollary mu_ok'_succ (tr : nat) (args : nat) (y : nat) (w : nat)
  : mu_ok' tr (node 0 []) args y w = (y =? S (lcode_hd args)).
Proof.
  rewrite mu_ok'_node. reflexivity.
Qed.

Corollary mu_ok'_zero (tr : nat) (args : nat) (y : nat) (w : nat)
  : mu_ok' tr (node 1 []) args y w = (y =? 0).
Proof.
  rewrite mu_ok'_node. reflexivity.
Qed.

Corollary mu_ok'_proj (tr : nat) (i : nat) (args : nat) (y : nat) (w : nat)
  : mu_ok' tr (node 2 [i]) args y w = (y =? lcode_nth args i).
Proof.
  rewrite mu_ok'_node. reflexivity.
Qed.

Corollary mu_ok'_compose (tr : nat) (gs : nat) (h : nat) (args : nat) (y : nat) (w : nat)
  : mu_ok' tr (node 3 [gs; h]) args y w = (lcode_length w =? lcode_length gs) && compose_ok tr gs args w && mu_has tr h w y.
Proof.
  rewrite mu_ok'_node. reflexivity.
Qed.

Corollary mu_ok'_primRec (tr : nat) (g : nat) (h : nat) (args : nat) (y : nat) (w : nat)
  : mu_ok' tr (node 4 [g; h]) args y w = if lcode_hd args =? 0 then mu_has tr g (lcode_tl args) y else mu_has tr (node 4 [g; h]) (lcode_cons (pred (lcode_hd args)) (lcode_tl args)) w && mu_has tr h (lcode_cons (pred (lcode_hd args)) (lcode_cons w (lcode_tl args))) y.
Proof.
  rewrite mu_ok'_node. reflexivity.
Qed.

Corollary mu_ok'_mu (tr : nat) (g : nat) (args : nat) (y : nat) (w : nat)
  : mu_ok' tr (node 5 [g]) args y w = mu_has tr g (lcode_cons y args) 0 && mu_below_ok tr g args y.
Proof.
  rewrite mu_ok'_node. reflexivity.
Qed.

Lemma to_list_nth_evalFin (n : nat) (xs : Vector.t nat n) (i : Fin.t n)
  : List.nth (Fin.evalFin i) (V.to_list xs) 0 = xs !! i.
Proof.
  revert i. induction xs as [ | n x xs IH].
  - Fin.case0.
  - Fin.caseS i.
    + rewrite Fin.evalFin_unfold. reflexivity.
    + rewrite Fin.evalFin_unfold. simpl. eapply IH.
Qed.

Lemma to_list_vec_of_fun (m : nat) (ws : list nat)
  (LEN : List.length ws = m)
  : V.to_list (vec_of_fun m (fun j : nat => List.nth j ws 0)) = ws.
Proof.
  revert ws LEN. induction m as [ | m IH]; intros ws LEN; destruct ws as [ | w ws]; simpl in LEN; try discriminate LEN.
  - reflexivity.
  - simpl. f_equal. eapply IH. lia.
Qed.

Corollary encode_to_list_cons (n : nat) (x : nat) (xs : Vector.t nat n)
  : encode_list id (V.to_list (VCons n x xs)) = lcode_cons x (encode_list id (V.to_list xs)).
Proof.
  reflexivity.
Qed.

(** ** Soundness of the checker *)

Definition mu_trace_good (es : list nat) : Prop :=
  forall en : nat, In en es -> mu_ok (encode_list id es) en = true.

Fixpoint mu_trace_sound (es : list nat) (k : nat) (p : MuRec k) (GOOD : mu_trace_good es) {struct p}
  : forall xs : Vector.t nat k, forall y : nat, forall w : nat, In (mu_entry (code_MuRec p) (encode_list id (V.to_list xs)) y w) es -> MuRecGraph p xs y
with mu_traces_sound (es : list nat) (n : nat) (m : nat) (gs : MuRecs n m) (GOOD : mu_trace_good es) {struct gs}
  : forall xs : Vector.t nat n, forall ys : Vector.t nat m, (forall j : nat, j < m -> exists w : nat, In (mu_entry (List.nth j (code_MuRecs gs) 0) (encode_list id (V.to_list xs)) (List.nth j (V.to_list ys) 0) w) es) -> MuRecsGraph gs xs ys.
Proof.
  - destruct p as [ | | n i | n m gs h | n g h | n g].
    + introVCons x xs. revert xs. introVNil. intros y w IN. obtain E with IN by GOOD. rewrite mu_ok_entry in E. cbn [code_MuRec] in E.
      rewrite mu_ok'_succ in E. rewrite encode_to_list_cons in E. rewrite lcode_hd_cons in E. rewrite Nat.eqb_eq in E. simpl. symmetry. exact E.
    + introVNil. intros y w IN. obtain E with IN by GOOD. rewrite mu_ok_entry in E. cbn [code_MuRec] in E.
      rewrite mu_ok'_zero in E. rewrite Nat.eqb_eq in E. simpl. symmetry. exact E.
    + intros xs y w IN. obtain E with IN by GOOD. rewrite mu_ok_entry in E. cbn [code_MuRec] in E.
      rewrite mu_ok'_proj in E. rewrite Nat.eqb_eq in E. rewrite lcode_nth_encode in E. rewrite to_list_nth_evalFin in E. simpl. symmetry. exact E.
    + intros xs y w IN. obtain E with IN by GOOD. rewrite mu_ok_entry in E. cbn [code_MuRec] in E.
      rewrite mu_ok'_compose in E. rewrite andb_true_iff in E. rewrite andb_true_iff in E. destruct E as [[LEN COMP] HAS].
      rewrite Nat.eqb_eq in LEN. rewrite lcode_length_encode in LEN. rewrite code_MuRecs_length in LEN.
      pose proof (lcode_is_list w) as [ws EQ]. subst w. rewrite lcode_length_encode in LEN.
      rewrite compose_ok_spec in COMP. rewrite lcode_length_encode in COMP. rewrite code_MuRecs_length in COMP.
      set (ys := vec_of_fun m (fun j : nat => List.nth j ws 0)).
      assert (YS : V.to_list ys = ws).
      { eapply to_list_vec_of_fun. exact LEN. }
      simpl. exists ys. split.
      * eapply mu_traces_sound with (es := es); [exact GOOD | ]. intros j LT. pose proof (COMP j LT) as HASj.
        rewrite lcode_nth_encode in HASj. rewrite lcode_nth_encode in HASj. rewrite mu_has_encode in HASj. rewrite YS. exact HASj.
      * rewrite mu_has_encode in HAS. destruct HAS as [w' IN']. eapply mu_trace_sound with (es := es) (w := w'); [exact GOOD | ]. rewrite YS. exact IN'.
    + introVCons a xs. revert xs. induction a as [ | a IH]; intros xs y w IN; obtain E with IN by GOOD; rewrite mu_ok_entry in E; cbn [code_MuRec] in E; rewrite mu_ok'_primRec in E; rewrite encode_to_list_cons in E; rewrite lcode_hd_cons in E; rewrite lcode_tl_cons in E; cbn [Nat.eqb Nat.pred] in E.
      * rewrite mu_has_encode in E. destruct E as [w' IN']. simpl. unfold V.tail. simpl.
        eapply mu_trace_sound with (es := es) (w := w'); [exact GOOD | exact IN'].
      * rewrite andb_true_iff in E. destruct E as [ACC HH]. rewrite mu_has_encode in ACC, HH. destruct ACC as [w1 IN1]. destruct HH as [w2 IN2].
        rewrite <- encode_to_list_cons in IN1. rewrite <- encode_to_list_cons in IN2. rewrite <- encode_to_list_cons in IN2.
        pose proof (IH xs w w1 IN1) as ACC. pose proof (mu_trace_sound es _ h GOOD (VCons (S n) a (VCons n w xs)) y w2 IN2) as HH.
        simpl in ACC |- *. unfold V.tail in ACC |- *. simpl in ACC |- *. exists w. split; [exact ACC | exact HH].
    + intros xs y w IN. obtain E with IN by GOOD. rewrite mu_ok_entry in E. cbn [code_MuRec] in E.
      rewrite mu_ok'_mu in E. rewrite andb_true_iff in E. destruct E as [ZERO BELOW]. rewrite mu_has_encode in ZERO. destruct ZERO as [w0 IN0].
      rewrite mu_below_ok_spec in BELOW. simpl. split.
      * intros i LT. pose proof (BELOW i LT) as POS. rewrite mu_has_pos_encode in POS. destruct POS as (v & w' & VPOS & IN').
        exists v. split; [lia | ]. rewrite <- encode_to_list_cons in IN'. eapply mu_trace_sound with (es := es) (w := w'); [exact GOOD | exact IN'].
      * rewrite <- encode_to_list_cons in IN0. eapply mu_trace_sound with (es := es) (w := w0); [exact GOOD | exact IN0].
  - destruct gs as [n | n m f fs].
    + intros xs. introVNil. intros _. simpl. reflexivity.
    + intros xs. introVCons y ys. intros HAS. simpl. exists y, ys. splits.
      * assert (LT0 : 0 < S m) by lia. pose proof (HAS 0 LT0) as [w IN]. cbn [List.nth code_MuRecs V.to_list] in IN.
        eapply mu_trace_sound with (es := es) (w := w); [exact GOOD | exact IN].
      * eapply mu_traces_sound with (es := es); [exact GOOD | ]. intros j LT. assert (LT' : S j < S m) by lia.
        pose proof (HAS (S j) LT') as [w IN]. cbn [List.nth code_MuRecs V.to_list] in IN. exists w. exact IN.
      * reflexivity.
Qed.

(** ** Completeness of the checker *)

Lemma mu_ok_mono (es : list nat) (es' : list nat) (en : nat)
  (INCL : forall en' : nat, In en' es -> In en' es')
  (OK : mu_ok (encode_list id es) en = true)
  : mu_ok (encode_list id es') en = true.
Proof.
  unfold mu_ok, mu_ok' in OK |- *.
  destruct (tag_of (mu_e en) =? 0); [exact OK | ].
  destruct (tag_of (mu_e en) =? 1); [exact OK | ].
  destruct (tag_of (mu_e en) =? 2); [exact OK | ].
  destruct (tag_of (mu_e en) =? 3).
  { rewrite andb_true_iff in OK |- *. rewrite andb_true_iff in OK |- *. destruct OK as [[LEN COMP] HAS]. split; [split | ].
    - exact LEN.
    - rewrite compose_ok_spec in COMP |- *. intros j LT. eapply mu_has_mono; [exact INCL | ]. eapply COMP. exact LT.
    - eapply mu_has_mono; [exact INCL | exact HAS].
  }
  destruct (tag_of (mu_e en) =? 4).
  { destruct (lcode_hd (mu_args en) =? 0).
    - eapply mu_has_mono; [exact INCL | exact OK].
    - rewrite andb_true_iff in OK |- *. destruct OK as [H1 H2].
      split; [eapply mu_has_mono with (es := es) | eapply mu_has_mono with (es := es)]; [exact INCL | exact H1 | exact INCL | exact H2].
  }
  destruct (tag_of (mu_e en) =? 5).
  { rewrite andb_true_iff in OK |- *. destruct OK as [H1 H2]. split.
    - eapply mu_has_mono; [exact INCL | exact H1].
    - rewrite mu_below_ok_spec in H2 |- *. intros i LT. eapply mu_has_pos_mono; [exact INCL | ]. eapply H2. exact LT.
  }
  exact OK.
Qed.

Lemma mu_trace_good_app (es : list nat) (es' : list nat)
  (GOOD : mu_trace_good es)
  (GOOD' : mu_trace_good es')
  : mu_trace_good (es ++ es').
Proof.
  intros en IN. rewrite in_app_iff in IN. destruct IN as [IN | IN].
  - eapply mu_ok_mono with (es := es).
    + intros en' IN'. eapply in_or_app. now left.
    + eapply GOOD. exact IN.
  - eapply mu_ok_mono with (es := es').
    + intros en' IN'. eapply in_or_app. now right.
    + eapply GOOD'. exact IN.
Qed.

Lemma mu_trace_good_cons (en : nat) (es : list nat)
  (OK : mu_ok (encode_list id (en :: es)) en = true)
  (GOOD : mu_trace_good es)
  : mu_trace_good (en :: es).
Proof.
  intros en' [EQ | IN].
  - subst en'. exact OK.
  - eapply mu_ok_mono with (es := es).
    + intros en'' IN''. now right.
    + eapply GOOD. exact IN.
Qed.

Corollary mu_trace_good_nil
  : mu_trace_good [].
Proof.
  intros en IN. contradiction IN.
Qed.

Fixpoint mu_trace_complete (k : nat) (p : MuRec k) {struct p}
  : forall xs : Vector.t nat k, forall y : nat, MuRecGraph p xs y -> exists es : list nat, mu_trace_good es /\ (exists w : nat, In (mu_entry (code_MuRec p) (encode_list id (V.to_list xs)) y w) es)
with mu_traces_complete (n : nat) (m : nat) (gs : MuRecs n m) {struct gs}
  : forall xs : Vector.t nat n, forall ys : Vector.t nat m, MuRecsGraph gs xs ys -> exists es : list nat, mu_trace_good es /\ (forall j : nat, j < m -> exists w : nat, In (mu_entry (List.nth j (code_MuRecs gs) 0) (encode_list id (V.to_list xs)) (List.nth j (V.to_list ys) 0) w) es).
Proof.
  - destruct p as [ | | n i | n m gs h | n g h | n g].
    + introVCons x xs. revert xs. introVNil. intros y CALL. simpl in CALL. subst y.
      exists [mu_entry (code_MuRec MR_succ) (encode_list id (V.to_list (VCons 0 x VNil))) (S x) 0]. split.
      * intros en [EQ | []]. subst en. rewrite mu_ok_entry. cbn [code_MuRec]. rewrite mu_ok'_succ. rewrite encode_to_list_cons. rewrite lcode_hd_cons. eapply Nat.eqb_refl.
      * exists 0. now left.
    + introVNil. intros y CALL. simpl in CALL. subst y.
      exists [mu_entry (code_MuRec MR_zero) (encode_list id (V.to_list VNil)) 0 0]. split.
      * intros en [EQ | []]. subst en. rewrite mu_ok_entry. cbn [code_MuRec]. rewrite mu_ok'_zero. reflexivity.
      * exists 0. now left.
    + intros xs y CALL. simpl in CALL. subst y.
      exists [mu_entry (code_MuRec (MR_proj i)) (encode_list id (V.to_list xs)) (xs !! i) 0]. split.
      * intros en [EQ | []]. subst en. rewrite mu_ok_entry. cbn [code_MuRec]. rewrite mu_ok'_proj. rewrite lcode_nth_encode. rewrite to_list_nth_evalFin. eapply Nat.eqb_refl.
      * exists 0. now left.
    + intros xs y CALL. simpl in CALL. destruct CALL as (ys & CALLs & CALL).
      obtain (es1 & GOOD1 & HAS1) with CALLs by mu_traces_complete. obtain (es2 & GOOD2 & w2 & IN2) with CALL by mu_trace_complete.
      set (en := mu_entry (code_MuRec (MR_compose gs h)) (encode_list id (V.to_list xs)) y (encode_list id (V.to_list ys))).
      assert (GOOD12 : mu_trace_good (es1 ++ es2)).
      { eapply mu_trace_good_app; [exact GOOD1 | exact GOOD2]. }
      exists (en :: es1 ++ es2). split.
      * eapply mu_trace_good_cons; [ | exact GOOD12]. unfold en. rewrite mu_ok_entry. cbn [code_MuRec]. rewrite mu_ok'_compose.
        rewrite andb_true_iff. rewrite andb_true_iff. split; [split | ].
        { rewrite lcode_length_encode. rewrite lcode_length_encode. rewrite to_list_length. rewrite code_MuRecs_length. eapply Nat.eqb_refl. }
        { rewrite compose_ok_spec. rewrite lcode_length_encode. rewrite code_MuRecs_length. intros j LT. rewrite lcode_nth_encode. rewrite lcode_nth_encode.
          rewrite mu_has_encode. pose proof (HAS1 j LT) as [w IN]. exists w. right. eapply in_or_app. left. exact IN.
        }
        { rewrite mu_has_encode. exists w2. right. eapply in_or_app. right. exact IN2. }
      * exists (encode_list id (V.to_list ys)). now left.
    + introVCons a xs. revert xs. induction a as [ | a IH]; intros xs y CALL; simpl in CALL; unfold V.tail in CALL; simpl in CALL.
      * obtain (es1 & GOOD1 & w1 & IN1) with CALL by mu_trace_complete.
        set (en := mu_entry (code_MuRec (MR_primRec g h)) (encode_list id (V.to_list (VCons n 0 xs))) y 0).
        exists (en :: es1). split.
        { eapply mu_trace_good_cons; [ | exact GOOD1]. unfold en. rewrite mu_ok_entry. cbn [code_MuRec]. rewrite mu_ok'_primRec.
          rewrite encode_to_list_cons. rewrite lcode_hd_cons. rewrite lcode_tl_cons. cbn [Nat.eqb]. rewrite mu_has_encode. exists w1. right. exact IN1.
        }
        { exists 0. now left. }
      * destruct CALL as (y0 & ACC & CALL).
        pose proof (IH xs y0 ACC) as (es1 & GOOD1 & w1 & IN1).
        obtain (es2 & GOOD2 & w2 & IN2) with CALL by mu_trace_complete.
        set (en := mu_entry (code_MuRec (MR_primRec g h)) (encode_list id (V.to_list (VCons n (S a) xs))) y y0).
        assert (GOOD12 : mu_trace_good (es1 ++ es2)).
        { eapply mu_trace_good_app; [exact GOOD1 | exact GOOD2]. }
        exists (en :: es1 ++ es2). split.
        { eapply mu_trace_good_cons; [ | exact GOOD12]. unfold en. rewrite mu_ok_entry. cbn [code_MuRec]. rewrite mu_ok'_primRec.
          rewrite encode_to_list_cons. rewrite lcode_hd_cons. rewrite lcode_tl_cons. cbn [Nat.eqb Nat.pred]. rewrite andb_true_iff. split.
          - rewrite mu_has_encode. exists w1. right. eapply in_or_app. left. cbn [code_MuRec] in IN1. rewrite encode_to_list_cons in IN1. exact IN1.
          - rewrite mu_has_encode. exists w2. right. eapply in_or_app. right. rewrite encode_to_list_cons in IN2. rewrite encode_to_list_cons in IN2. exact IN2.
        }
        { exists y0. now left. }
    + intros xs y CALL. simpl in CALL. destruct CALL as [MIN ZERO].
      obtain (es0 & GOOD0 & w0 & IN0) with ZERO by mu_trace_complete.
      assert (BELOW : forall b : nat, b <= y -> exists es : list nat, mu_trace_good es /\ (forall i : nat, i < b -> mu_has_pos (encode_list id es) (code_MuRec g) (lcode_cons i (encode_list id (V.to_list xs))) = true)).
      { induction b as [ | b IHb]; intros LE.
        - exists []. split; [exact mu_trace_good_nil | ]. intros i LT. lia.
        - assert (LE' : b <= y) by lia. obtain (es1 & GOOD1 & HAS1) with LE' by IHb.
          assert (LT : b < y) by lia. obtain (v & VPOS & CALLv) with LT by MIN.
          obtain (es2 & GOOD2 & w2 & IN2) with CALLv by mu_trace_complete.
          assert (GOOD12 : mu_trace_good (es1 ++ es2)).
          { eapply mu_trace_good_app; [exact GOOD1 | exact GOOD2]. }
          exists (es1 ++ es2). split; [exact GOOD12 | ]. intros i LT'. destruct (Nat.eq_dec i b) as [EQ | NE].
          + subst i. rewrite mu_has_pos_encode. exists v, w2. split; [lia | ]. eapply in_or_app. right. rewrite encode_to_list_cons in IN2. exact IN2.
          + assert (LT'' : i < b) by lia. eapply mu_has_pos_mono with (es := es1).
            * intros en IN. eapply in_or_app. now left.
            * eapply HAS1. exact LT''.
      }
      assert (LE_y : y <= y) by lia. obtain (es1 & GOOD1 & HAS1) with LE_y by BELOW.
      set (en := mu_entry (code_MuRec (MR_mu g)) (encode_list id (V.to_list xs)) y 0).
      assert (GOOD01 : mu_trace_good (es0 ++ es1)).
      { eapply mu_trace_good_app; [exact GOOD0 | exact GOOD1]. }
      exists (en :: es0 ++ es1). split.
      * eapply mu_trace_good_cons; [ | exact GOOD01]. unfold en. rewrite mu_ok_entry. cbn [code_MuRec]. rewrite mu_ok'_mu. rewrite andb_true_iff. split.
        { rewrite mu_has_encode. exists w0. right. eapply in_or_app. left. rewrite encode_to_list_cons in IN0. exact IN0. }
        { rewrite mu_below_ok_spec. intros i LT. eapply mu_has_pos_mono with (es := es1).
          - intros en' IN'. right. eapply in_or_app. now right.
          - eapply HAS1. exact LT.
        }
      * exists 0. now left.
  - destruct gs as [n | n m f fs].
    + intros xs ys CALL. exists []. split; [exact mu_trace_good_nil | ]. intros j LT. lia.
    + intros xs ys CALL. simpl in CALL. destruct CALL as (y & ys' & CALL & CALLs & EQ). subst ys.
      obtain (es1 & GOOD1 & w1 & IN1) with CALL by mu_trace_complete. obtain (es2 & GOOD2 & HAS2) with CALLs by mu_traces_complete.
      assert (GOOD12 : mu_trace_good (es1 ++ es2)).
      { eapply mu_trace_good_app; [exact GOOD1 | exact GOOD2]. }
      exists (es1 ++ es2). split; [exact GOOD12 | ]. intros j LT. cbn [code_MuRecs List.nth V.to_list]. destruct j as [ | j].
      * exists w1. eapply in_or_app. left. exact IN1.
      * assert (LT' : j < m) by lia. pose proof (HAS2 j LT') as [w IN]. exists w. eapply in_or_app. right. exact IN.
Qed.

(** ** Kleene's normal form

  [kleene_T e args s] checks that [s] pairs a good trace with a value [y]
  claimed for [e(args)]; [cp_snd s] is that value.
*)

Definition kleene_T (e : nat) (args : nat) (s : nat) : bool :=
  mu_trace_ok (cp_fst s) && mu_has (cp_fst s) e args (cp_snd s).

Theorem kleene_T_sound (k : nat) (p : MuRec k) (xs : Vector.t nat k) (s : nat)
  (CHECK : kleene_T (code_MuRec p) (encode_list id (V.to_list xs)) s = true)
  : MuRecSpec k p xs (cp_snd s).
Proof.
  unfold kleene_T in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [OK HAS].
  pose proof (lcode_is_list (cp_fst s)) as [es EQ]. rewrite EQ in OK, HAS. rewrite mu_trace_ok_encode in OK. rewrite mu_has_encode in HAS. destruct HAS as [w IN].
  eapply MuRecGraph_sound. eapply mu_trace_sound with (es := es) (w := w); [exact OK | exact IN].
Qed.

Theorem kleene_T_complete (k : nat) (p : MuRec k) (xs : Vector.t nat k) (y : nat)
  (SPEC : MuRecSpec k p xs y)
  : exists s : nat, kleene_T (code_MuRec p) (encode_list id (V.to_list xs)) s = true /\ cp_snd s = y.
Proof.
  obtain GRAPH with SPEC by MuRecGraph_complete. obtain (es & GOOD & w & IN) with GRAPH by mu_trace_complete.
  exists (cpInv (encode_list id es) y). unfold kleene_T. rewrite cp_fst_spec. rewrite cp_snd_spec. split; [ | reflexivity].
  rewrite andb_true_iff. split.
  - rewrite mu_trace_ok_encode. exact GOOD.
  - rewrite mu_has_encode. exists w. exact IN.
Qed.

Theorem Kleene_normal_form (k : nat) (p : MuRec k) (xs : Vector.t nat k) (y : nat)
  : MuRecSpec k p xs y <-> (exists s : nat, kleene_T (code_MuRec p) (encode_list id (V.to_list xs)) s = true /\ cp_snd s = y).
Proof.
  split.
  - intros SPEC. eapply kleene_T_complete. exact SPEC.
  - intros (s & CHECK & EQ). subst y. eapply kleene_T_sound. exact CHECK.
Qed.

Corollary isPR3_kleene_T
  : isPR3 (fun e => fun args => fun s => Nat.b2n (kleene_T e args s)).
Proof.
  unfold isPR3, kleene_T. auto 30 with pr.
Qed.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (kleene_T _ _ _))) => simple eapply isPR3_compose with (f := fun e => fun args => fun s => Nat.b2n (kleene_T e args s)) : pr.
#[local] Hint Resolve isPR3_kleene_T : pr.

(** * The universal program

  [univ_prog] applied to [code_MuRec p] and [x] searches for a certified
  value of [p] at [x] and returns it.
*)

Corollary isPR3_univ_g
  : isPR3 (fun s => fun e => fun x => 1 - Nat.b2n (kleene_T e (lcode_cons x 0) s)).
Proof.
  unfold isPR3. auto 30 with pr.
Qed.

Definition univ_g_prog : PrimRec 3 :=
  match isPR3_univ_g with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary univ_g_prog_spec (s : nat) (e : nat) (x : nat)
  : PrimRecSpec 3 univ_g_prog (VCons 2 s (VCons 1 e (VCons 0 x VNil))) (1 - Nat.b2n (kleene_T e (lcode_cons x 0) s)).
Proof.
  unfold univ_g_prog. destruct isPR3_univ_g as [prog SPEC]. exact (SPEC (VCons 2 s (VCons 1 e (VCons 0 x VNil)))).
Qed.

Definition cp_snd_prog : PrimRec 1 :=
  match isPR1_cp_snd with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary cp_snd_prog_spec (x : nat)
  : PrimRecSpec 1 cp_snd_prog (VCons 0 x VNil) (cp_snd x).
Proof.
  unfold cp_snd_prog. destruct isPR1_cp_snd as [prog SPEC]. exact (SPEC (VCons 0 x VNil)).
Qed.

Definition univ_prog : MuRec 2 :=
  MR_compose (MRs_cons (MR_mu (fromPrimRec univ_g_prog)) MRs_nil) (fromPrimRec cp_snd_prog).

Corollary encode_one (x : nat)
  : encode_list id (V.to_list (VCons 0 x VNil)) = lcode_cons x 0.
Proof.
  reflexivity.
Qed.

Lemma univ_spec_intro (p : MuRec 1) (x : nat) (y : nat)
  (SPEC : MuRecSpec 1 p (VCons 0 x VNil) y)
  : MuRecSpec 2 univ_prog (VCons 1 (code_MuRec p) (VCons 0 x VNil)) y.
Proof.
  obtain (s & CHECK & EQ) with SPEC by kleene_T_complete. rewrite encode_one in CHECK.
  set (P := fun k : nat => fun v : Vector.t nat 2 => kleene_T (v !! FZ) (lcode_cons (v !! FS FZ) 0) k).
  set (z := bmin P (S s) (VCons 1 (code_MuRec p) (VCons 0 x VNil))).
  assert (Z_LT : z < S s).
  { assert (LT_s : s < S s) by lia. pose proof (bmin_min P (S s) (VCons 1 (code_MuRec p) (VCons 0 x VNil)) s LT_s CHECK) as LE. lia. }
  assert (Z_TRUE : kleene_T (code_MuRec p) (lcode_cons x 0) z = true).
  { exact (bmin_true P (S s) (VCons 1 (code_MuRec p) (VCons 0 x VNil)) Z_LT). }
  assert (Z_MIN : forall k : nat, k < z -> kleene_T (code_MuRec p) (lcode_cons x 0) k = false).
  { intros k LT. exact (bmin_false P (S s) (VCons 1 (code_MuRec p) (VCons 0 x VNil)) k LT). }
  assert (Z_Y : cp_snd z = y).
  { rewrite <- encode_one in Z_TRUE. pose proof (kleene_T_sound 1 p (VCons 0 x VNil) z Z_TRUE) as SPEC'. eapply MuRec_isPartialFunction; [exact SPEC' | exact SPEC]. }
  unfold univ_prog. rewrite <- Z_Y.
  eapply MR_compose_spec with (ys := VCons 0 z VNil).
  - eapply MRs_cons_spec; [ | eapply MRs_nil_spec].
    eapply MR_mu_spec.
    + pose proof (univ_g_prog_spec z (code_MuRec p) x) as SPEC_z. obtain SPEC'' with SPEC_z by fromPrimRec_good. rewrite Z_TRUE in SPEC''. change (1 - Nat.b2n true) with 0 in SPEC''. exact SPEC''.
    + intros k LT. pose proof (univ_g_prog_spec k (code_MuRec p) x) as SPEC_k. obtain SPEC'' with SPEC_k by fromPrimRec_good. rewrite Z_MIN in SPEC'' by exact LT. change (1 - Nat.b2n false) with 1 in SPEC''.
      exists 1. split; [lia | exact SPEC''].
  - eapply fromPrimRec_good. eapply cp_snd_prog_spec.
Qed.

Lemma univ_spec_elim (p : MuRec 1) (x : nat) (y : nat)
  (SPEC : MuRecSpec 2 univ_prog (VCons 1 (code_MuRec p) (VCons 0 x VNil)) y)
  : MuRecSpec 1 p (VCons 0 x VNil) y.
Proof.
  obtain GRAPH with SPEC by MuRecGraph_complete. destruct GRAPH as (ys & GRAPHs & GRAPH).
  destruct GRAPHs as (z & ys' & GRAPHz & GRAPHnil & EQ). subst ys. simpl in GRAPHnil. subst ys'.
  destruct GRAPHz as [MIN ZERO].
  obtain SPECz with ZERO by MuRecGraph_sound. pose proof (univ_g_prog_spec z (code_MuRec p) x) as SPEC_z. obtain SPEC_z' with SPEC_z by fromPrimRec_good.
  obtain EQz with SPECz SPEC_z' by MuRec_isPartialFunction.
  assert (CHECK : kleene_T (code_MuRec p) (lcode_cons x 0) z = true).
  { destruct (kleene_T (code_MuRec p) (lcode_cons x 0) z); [reflexivity | discriminate EQz]. }
  obtain SPECy with GRAPH by MuRecGraph_sound. pose proof (cp_snd_prog_spec z) as SPEC_snd. obtain SPEC_snd' with SPEC_snd by fromPrimRec_good.
  obtain EQy with SPECy SPEC_snd' by MuRec_isPartialFunction. subst y.
  rewrite <- encode_one in CHECK. eapply kleene_T_sound. exact CHECK.
Qed.

Theorem univ_spec (p : MuRec 1) (x : nat) (y : nat)
  : MuRecSpec 2 univ_prog (VCons 1 (code_MuRec p) (VCons 0 x VNil)) y <-> MuRecSpec 1 p (VCons 0 x VNil) y.
Proof.
  split; [eapply univ_spec_elim | eapply univ_spec_intro].
Qed.

(** ** The halting problem *)

Definition diverge_g (k : nat) (v : nat) : nat :=
  if0 v 1 0.

Corollary isPR2_diverge_g
  : isPR2 diverge_g.
Proof.
  unfold isPR2, diverge_g. auto 30 with pr.
Qed.

Definition diverge_g_prog : PrimRec 2 :=
  match isPR2_diverge_g with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary diverge_g_prog_spec (k : nat) (v : nat)
  : PrimRecSpec 2 diverge_g_prog (VCons 1 k (VCons 0 v VNil)) (diverge_g k v).
Proof.
  unfold diverge_g_prog. destruct isPR2_diverge_g as [prog SPEC]. exact (SPEC (VCons 1 k (VCons 0 v VNil))).
Qed.

(** [diverge_prog] returns [0] on a positive input and diverges on [0]. *)

Definition diverge_prog : MuRec 1 :=
  MR_mu (fromPrimRec diverge_g_prog).

Lemma diverge_prog_halts (v : nat)
  (NE : v <> 0)
  : MuRecSpec 1 diverge_prog (VCons 0 v VNil) 0.
Proof.
  unfold diverge_prog. eapply MR_mu_spec.
  - pose proof (diverge_g_prog_spec 0 v) as SPEC. obtain SPEC' with SPEC by fromPrimRec_good. unfold diverge_g in SPEC'. destruct v as [ | v]; [contradiction (NE eq_refl) | ]. exact SPEC'.
  - intros y LT. lia.
Qed.

Lemma diverge_prog_diverges (y : nat)
  (SPEC : MuRecSpec 1 diverge_prog (VCons 0 0 VNil) y)
  : False.
Proof.
  obtain GRAPH with SPEC by MuRecGraph_complete. destruct GRAPH as [_ ZERO]. obtain SPEC' with ZERO by MuRecGraph_sound.
  pose proof (diverge_g_prog_spec y 0) as SPEC''. obtain SPEC''' with SPEC'' by fromPrimRec_good.
  obtain EQ with SPEC' SPEC''' by MuRec_isPartialFunction. discriminate EQ.
Qed.

Theorem halting_undecidable (dec : MuRec 1)
  (TOTAL : forall e : nat, exists y : nat, MuRecSpec 1 dec (VCons 0 e VNil) y)
  (DECIDES : forall e : nat, forall y : nat, MuRecSpec 1 dec (VCons 0 e VNil) y -> (y = 0 <-> (exists v : nat, MuRecSpec 2 univ_prog (VCons 1 e (VCons 0 e VNil)) v)))
  : False.
Proof.
  set (h := MR_compose (MRs_cons dec MRs_nil) diverge_prog). set (e := code_MuRec h).
  pose proof (TOTAL e) as [y DEC]. pose proof (DECIDES e y DEC) as IFF.
  destruct (Nat.eq_dec y 0) as [EQ | NE].
  - subst y. assert (HALT : exists v : nat, MuRecSpec 2 univ_prog (VCons 1 e (VCons 0 e VNil)) v).
    { eapply IFF. reflexivity. }
    destruct HALT as [v HALT]. pose proof (univ_spec_elim h e v HALT) as H.
    obtain GRAPH with H by MuRecGraph_complete. destruct GRAPH as (ys & GRAPHs & GRAPHv). destruct GRAPHs as (y' & ys' & GRAPHy & GRAPHnil & EQys). subst ys. simpl in GRAPHnil. subst ys'.
    obtain DECy with GRAPHy by MuRecGraph_sound. obtain EQ' with DEC DECy by MuRec_isPartialFunction. subst y'.
    obtain DIV with GRAPHv by MuRecGraph_sound. eapply diverge_prog_diverges. exact DIV.
  - assert (H : MuRecSpec 1 h (VCons 0 e VNil) 0).
    { unfold h. eapply MR_compose_spec with (ys := VCons 0 y VNil).
      - eapply MRs_cons_spec; [exact DEC | eapply MRs_nil_spec].
      - eapply diverge_prog_halts. exact NE.
    }
    pose proof (univ_spec_intro h e 0 H) as HALT. apply NE. eapply IFF. exists 0. exact HALT.
Qed.

(** * The diagonal program [d(n) = flip (univ n n)] and its representing formula *)

Definition flip (v : nat) : nat :=
  Nat.b2n (v =? 0).

Corollary isPR1_flip
  : isPR1 flip.
Proof.
  unfold isPR1, flip. auto 30 with pr.
Qed.

Definition flip_prog : PrimRec 1 :=
  match isPR1_flip with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary flip_prog_spec (x : nat)
  : PrimRecSpec 1 flip_prog (VCons 0 x VNil) (flip x).
Proof.
  unfold flip_prog. destruct isPR1_flip as [prog SPEC]. exact (SPEC (VCons 0 x VNil)).
Qed.

Definition dup_prog : MuRecs 1 2 :=
  MRs_cons (MR_proj FZ) (MRs_cons (MR_proj FZ) MRs_nil).

Definition d_prog : MuRec 1 :=
  MR_compose (MRs_cons (MR_compose dup_prog univ_prog) MRs_nil) (fromPrimRec flip_prog).

Lemma d_spec (p : MuRec 1) (y : nat)
  (SPEC : MuRecSpec 1 p (VCons 0 (code_MuRec p) VNil) y)
  : MuRecSpec 1 d_prog (VCons 0 (code_MuRec p) VNil) (flip y).
Proof.
  unfold d_prog. eapply MR_compose_spec with (ys := VCons 0 y VNil).
  - eapply MRs_cons_spec; [ | eapply MRs_nil_spec]. eapply MR_compose_spec with (ys := VCons 1 (code_MuRec p) (VCons 0 (code_MuRec p) VNil)).
    + unfold dup_prog. eapply MRs_cons_spec; [eapply MR_proj_spec | ]. eapply MRs_cons_spec; [eapply MR_proj_spec | eapply MRs_nil_spec].
    + eapply univ_spec_intro. exact SPEC.
  - eapply fromPrimRec_good. eapply flip_prog_spec.
Qed.

Definition D_frm : frm L_arith :=
  subst_frm (close_subst 2) (repr_frm d_prog).

Corollary D_frm_free (z : ivar)
  (FREE : is_free_in_frm z D_frm = true)
  : z < 2.
Proof.
  eapply close2_free. exact FREE.
Qed.

Lemma D_true (n : nat) (m : nat)
  (SPEC : MuRecSpec 1 d_prog (VCons 0 n VNil) m)
  : FolTheory.ofTheory Q ⊢ inst2 D_frm (numeral n) (numeral m).
Proof.
  rewrite inst2_numeral by eapply D_frm_free. unfold D_frm. rewrite close2_subst_numeral. eapply repr_frm_true.
  cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb]. exact SPEC.
Qed.

Lemma D_false (n : nat) (m : nat) (m' : nat)
  (SPEC : MuRecSpec 1 d_prog (VCons 0 n VNil) m)
  (NE : m' <> m)
  : FolTheory.ofTheory Q ⊢ Neg_frm (inst2 D_frm (numeral n) (numeral m')).
Proof.
  rewrite inst2_numeral by eapply D_frm_free. unfold D_frm. rewrite close2_subst_numeral. eapply repr_frm_false with (m := m).
  - cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb]. exact SPEC.
  - unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb]. exact NE.
Qed.

(** [sigma_frm n] is [D(n, 0)], written as a substitution into [D0_frm = D(x, 0)] so that its code is computed by [subst0_prog]. *)

Definition D0_frm : frm L_arith :=
  inst2 D_frm (Var_trm 0) (numeral 0).

Definition sigma_frm (n : nat) : frm L_arith :=
  subst_frm (one_subst 0 (numeral n)) D0_frm.

Corollary sigma_frm_eq (n : nat)
  : sigma_frm n = inst2 D_frm (numeral n) (numeral 0).
Proof.
  unfold sigma_frm, D0_frm. rewrite inst2_subst by eapply D_frm_free. rewrite subst_trm_Var'. rewrite one_subst_same. rewrite subst_trm_numeral. reflexivity.
Qed.

(** ** Substituting a numeral for the variable [0] on codes *)

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (subst_check _ _ _ _))) => simple eapply isPR4_compose with (f := fun sigma => fun c => fun r => fun tr => Nat.b2n (subst_check sigma c r tr)) : pr.
#[local] Hint Resolve isPR4_subst_check isPR2_one_sigma' isPR1_numeral_code isPR1_neg_code : pr.

Definition subst0_check (c : nat) (n : nat) (k : nat) : bool :=
  subst_check (one_sigma' 0 (numeral_code n)) c (cp_fst k) (cp_snd k).

Corollary isPR2_subst0_g (c : nat)
  : isPR2 (fun k => fun n => 1 - Nat.b2n (subst0_check c n k)).
Proof.
  unfold isPR2, subst0_check. auto 30 with pr.
Qed.

Definition subst0_g_prog (c : nat) : PrimRec 2 :=
  match isPR2_subst0_g c with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary subst0_g_prog_spec (c : nat) (k : nat) (n : nat)
  : PrimRecSpec 2 (subst0_g_prog c) (VCons 1 k (VCons 0 n VNil)) (1 - Nat.b2n (subst0_check c n k)).
Proof.
  unfold subst0_g_prog. destruct (isPR2_subst0_g c) as [prog SPEC]. exact (SPEC (VCons 1 k (VCons 0 n VNil))).
Qed.

Definition subst0_prog (c : nat) : MuRec 1 :=
  MR_compose (MRs_cons (MR_mu (fromPrimRec (subst0_g_prog c))) MRs_nil) (fromPrimRec cp_fst_prog).

Lemma subst0_spec (p : frm L_arith) (n : nat)
  : MuRecSpec 1 (subst0_prog (code_frm p)) (VCons 0 n VNil) (code_frm (subst_frm (one_subst 0 (numeral n)) p)).
Proof.
  set (c := code_frm p). set (r := code_frm (subst_frm (one_subst 0 (numeral n)) p)).
  set (tr := encode_list id (frm_trace (one_subst 0 (numeral n)) (one_sigma 0 (numeral n)) p)).
  assert (CHECK : subst0_check c n (cpInv r tr) = true).
  { unfold subst0_check. rewrite cp_fst_spec. rewrite cp_snd_spec. rewrite numeral_code_spec. rewrite <- one_sigma_eq. eapply subst_check_one_complete. }
  set (P := fun k : nat => fun _ : Vector.t nat 0 => subst0_check c n k).
  set (z := bmin P (S (cpInv r tr)) VNil).
  assert (Z_LT : z < S (cpInv r tr)).
  { assert (LT_r : cpInv r tr < S (cpInv r tr)) by lia. pose proof (bmin_min P (S (cpInv r tr)) VNil (cpInv r tr) LT_r CHECK) as LE. lia. }
  assert (Z_TRUE : subst0_check c n z = true).
  { exact (bmin_true P (S (cpInv r tr)) VNil Z_LT). }
  assert (Z_MIN : forall y : nat, y < z -> subst0_check c n y = false).
  { intros y LT. exact (bmin_false P (S (cpInv r tr)) VNil y LT). }
  assert (Z_R : cp_fst z = r).
  { unfold subst0_check in Z_TRUE. rewrite numeral_code_spec in Z_TRUE. rewrite <- one_sigma_eq in Z_TRUE.
    exact (subst_check_one_sound 0 (numeral n) p (cp_fst z) (cp_snd z) Z_TRUE).
  }
  unfold subst0_prog. rewrite <- Z_R.
  eapply MR_compose_spec with (ys := VCons 0 z VNil).
  - eapply MRs_cons_spec; [ | eapply MRs_nil_spec].
    eapply MR_mu_spec.
    + pose proof (subst0_g_prog_spec c z n) as SPEC_z. obtain SPEC with SPEC_z by fromPrimRec_good. rewrite Z_TRUE in SPEC. change (1 - Nat.b2n true) with 0 in SPEC. exact SPEC.
    + intros y LT. pose proof (subst0_g_prog_spec c y n) as SPEC_y. obtain SPEC with SPEC_y by fromPrimRec_good. rewrite Z_MIN in SPEC by exact LT. change (1 - Nat.b2n false) with 1 in SPEC.
      exists 1. split; [lia | exact SPEC].
  - eapply fromPrimRec_good. eapply cp_fst_prog_spec.
Qed.

Corollary sigma_code_spec (n : nat)
  : MuRecSpec 1 (subst0_prog (code_frm D0_frm)) (VCons 0 n VNil) (code_frm (sigma_frm n)).
Proof.
  unfold sigma_frm. eapply subst0_spec.
Qed.

(** * Church's theorem

  No [MuRec] program decides the theorems of a consistent extension of [Q].
*)

Theorem Church (T : FolTheory.Theory L_arith) (dec : MuRec 1)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  (TOTAL : forall c : nat, exists y : nat, MuRecSpec 1 dec (VCons 0 c VNil) y)
  (DECIDES : forall p : frm L_arith, forall y : nat, MuRecSpec 1 dec (VCons 0 (code_frm p) VNil) y -> (y = 0 <-> FolTheory.ofTheory T ⊢ p))
  : False.
Proof.
  obtain EXT with EXTENDS by ofTheory_mono.
  set (h := MR_compose (MRs_cons (subst0_prog (code_frm D0_frm)) MRs_nil) dec).
  set (e := code_MuRec h). set (sigma := sigma_frm e).
  pose proof (TOTAL (code_frm sigma)) as [y DEC].
  assert (H : MuRecSpec 1 h (VCons 0 e VNil) y).
  { unfold h. eapply MR_compose_spec with (ys := VCons 0 (code_frm sigma) VNil).
    - eapply MRs_cons_spec; [ | eapply MRs_nil_spec]. eapply sigma_code_spec.
    - exact DEC.
  }
  pose proof (d_spec h y H) as HD. fold e in HD.
  pose proof (DECIDES sigma y DEC) as IFF.
  destruct (Nat.eq_dec y 0) as [EQ | NE].
  - subst y. change (flip 0) with 1 in HD.
    assert (PROVE : FolTheory.ofTheory T ⊢ sigma).
    { eapply IFF. reflexivity. }
    assert (NE' : 0 <> 1) by lia. pose proof (D_false e 1 0 HD NE') as NEG.
    apply CONSISTENT. eapply ContradictionI with (A := sigma); [exact PROVE | ]. unfold sigma. rewrite sigma_frm_eq. eapply extend_proves; [exact EXT | exact NEG].
  - assert (FLIP : flip y = 0).
    { unfold flip. rewrite <- Nat.eqb_neq in NE. rewrite NE. reflexivity. }
    rewrite FLIP in HD. pose proof (D_true e 0 HD) as TRUE.
    assert (PROVE : FolTheory.ofTheory T ⊢ sigma).
    { unfold sigma. rewrite sigma_frm_eq. eapply extend_proves; [exact EXT | exact TRUE]. }
    rewrite <- IFF in PROVE. contradiction NE.
Qed.

(** * The computational first incompleteness theorem

  [hT_prog A] searches for a proof of [sigma_frm n] or of its negation and
  returns [0] or [1] accordingly. With [e] its own code, [sigma_frm e] is
  independent of [T].
*)

Section PROOF_SEARCH.

Variable T : FolTheory.Theory L_arith.
Variable A : axiomatization T.

Corollary prf_check_A_isPR
  : isPR2 (fun q => fun c => Nat.b2n (prf_check (ax_check A) q c)).
Proof.
  exact (isPR2_prf_check (ax_check A) (ax_check_isPR A)).
Qed.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (prf_check (ax_check A) _ _))) => simple eapply isPR2_compose with (f := fun q => fun c => Nat.b2n (prf_check (ax_check A) q c)) : pr.
#[local] Hint Resolve prf_check_A_isPR : pr.

Definition search_g (q : nat) (c : nat) : nat :=
  1 - Nat.b2n (prf_check (ax_check A) q c || prf_check (ax_check A) q (neg_code c)).

Corollary isPR2_search_g
  : isPR2 search_g.
Proof.
  unfold isPR2, search_g. auto 30 with pr.
Qed.

Definition search_g_prog : PrimRec 2 :=
  match isPR2_search_g with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary search_g_prog_spec (q : nat) (c : nat)
  : PrimRecSpec 2 search_g_prog (VCons 1 q (VCons 0 c VNil)) (search_g q c).
Proof.
  unfold search_g_prog. destruct isPR2_search_g as [prog SPEC]. exact (SPEC (VCons 1 q (VCons 0 c VNil))).
Qed.

Definition verdict_g (q : nat) (c : nat) : nat :=
  Nat.b2n (negb (prf_check (ax_check A) q c)).

Corollary isPR2_verdict_g
  : isPR2 verdict_g.
Proof.
  unfold isPR2, verdict_g. auto 30 with pr.
Qed.

Definition verdict_g_prog : PrimRec 2 :=
  match isPR2_verdict_g with
  | isPR_intro _ _ prog _ => prog
  end.

Corollary verdict_g_prog_spec (q : nat) (c : nat)
  : PrimRecSpec 2 verdict_g_prog (VCons 1 q (VCons 0 c VNil)) (verdict_g q c).
Proof.
  unfold verdict_g_prog. destruct isPR2_verdict_g as [prog SPEC]. exact (SPEC (VCons 1 q (VCons 0 c VNil))).
Qed.

(** [search_prog c] is the least proof code of [c] or of [neg_code c]; [verdict_prog c] is [0] if it proves [c] and [1] otherwise. *)

Definition search_prog : MuRec 1 :=
  MR_mu (fromPrimRec search_g_prog).

Definition verdict_prog : MuRec 1 :=
  MR_compose (MRs_cons search_prog (MRs_cons (MR_proj FZ) MRs_nil)) (fromPrimRec verdict_g_prog).

Definition hT_prog : MuRec 1 :=
  MR_compose (MRs_cons (subst0_prog (code_frm D0_frm)) MRs_nil) verdict_prog.

Lemma search_spec (c : nat) (q : nat)
  (FOUND : prf_check (ax_check A) q c || prf_check (ax_check A) q (neg_code c) = true)
  : exists q0 : nat, MuRecSpec 1 search_prog (VCons 0 c VNil) q0 /\ prf_check (ax_check A) q0 c || prf_check (ax_check A) q0 (neg_code c) = true.
Proof.
  set (P := fun k : nat => fun v : Vector.t nat 1 => prf_check (ax_check A) k (v !! FZ) || prf_check (ax_check A) k (neg_code (v !! FZ))).
  set (q0 := bmin P (S q) (VCons 0 c VNil)).
  assert (LT : q0 < S q).
  { assert (LT_q : q < S q) by lia. pose proof (bmin_min P (S q) (VCons 0 c VNil) q LT_q FOUND) as LE. lia. }
  assert (TRUE : prf_check (ax_check A) q0 c || prf_check (ax_check A) q0 (neg_code c) = true).
  { exact (bmin_true P (S q) (VCons 0 c VNil) LT). }
  assert (MIN : forall k : nat, k < q0 -> prf_check (ax_check A) k c || prf_check (ax_check A) k (neg_code c) = false).
  { intros k LTk. exact (bmin_false P (S q) (VCons 0 c VNil) k LTk). }
  exists q0. split; [ | exact TRUE]. unfold search_prog. eapply MR_mu_spec.
  - pose proof (search_g_prog_spec q0 c) as SPEC. obtain SPEC' with SPEC by fromPrimRec_good. unfold search_g in SPEC'. rewrite TRUE in SPEC'. change (1 - Nat.b2n true) with 0 in SPEC'. exact SPEC'.
  - intros k LTk. pose proof (search_g_prog_spec k c) as SPEC. obtain SPEC' with SPEC by fromPrimRec_good. unfold search_g in SPEC'. rewrite MIN in SPEC' by exact LTk. change (1 - Nat.b2n false) with 1 in SPEC'.
    exists 1. split; [lia | exact SPEC'].
Qed.

Lemma verdict_spec (c : nat) (q0 : nat)
  (SEARCH : MuRecSpec 1 search_prog (VCons 0 c VNil) q0)
  : MuRecSpec 1 verdict_prog (VCons 0 c VNil) (verdict_g q0 c).
Proof.
  unfold verdict_prog. eapply MR_compose_spec with (ys := VCons 1 q0 (VCons 0 c VNil)).
  - eapply MRs_cons_spec; [exact SEARCH | ]. eapply MRs_cons_spec; [eapply MR_proj_spec | eapply MRs_nil_spec].
  - eapply fromPrimRec_good. eapply verdict_g_prog_spec.
Qed.

Lemma hT_spec (n : nat) (q0 : nat)
  (SEARCH : MuRecSpec 1 search_prog (VCons 0 (code_frm (sigma_frm n)) VNil) q0)
  : MuRecSpec 1 hT_prog (VCons 0 n VNil) (verdict_g q0 (code_frm (sigma_frm n))).
Proof.
  unfold hT_prog. eapply MR_compose_spec with (ys := VCons 0 (code_frm (sigma_frm n)) VNil).
  - eapply MRs_cons_spec; [ | eapply MRs_nil_spec]. eapply sigma_code_spec.
  - eapply verdict_spec. exact SEARCH.
Qed.

Lemma hT_zero (n : nat)
  (PROVE : FolTheory.ofTheory T ⊢ sigma_frm n)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ Neg_frm (sigma_frm n))
  : MuRecSpec 1 hT_prog (VCons 0 n VNil) 0.
Proof.
  set (c := code_frm (sigma_frm n)).
  rewrite Proof_theorem with (A := A) in PROVE. destruct PROVE as [q CHECK].
  assert (FOUND : prf_check (ax_check A) q c || prf_check (ax_check A) q (neg_code c) = true).
  { unfold c. rewrite CHECK. reflexivity. }
  obtain (q0 & SEARCH & TRUE) with FOUND by search_spec.
  assert (CHECK0 : prf_check (ax_check A) q0 c = true).
  { destruct (prf_check (ax_check A) q0 c) eqn: E; [reflexivity | ]. simpl in TRUE.
    contradiction NOT_PROVE. rewrite Proof_theorem with (A := A). exists q0. unfold c in TRUE. rewrite neg_code_spec in TRUE. exact TRUE.
  }
  pose proof (hT_spec n q0 SEARCH) as SPEC. unfold verdict_g in SPEC. fold c in SPEC. rewrite CHECK0 in SPEC. exact SPEC.
Qed.

Lemma hT_one (n : nat)
  (PROVE : FolTheory.ofTheory T ⊢ Neg_frm (sigma_frm n))
  (NOT_PROVE : FolTheory.ofTheory T ⊬ sigma_frm n)
  : MuRecSpec 1 hT_prog (VCons 0 n VNil) 1.
Proof.
  set (c := code_frm (sigma_frm n)).
  rewrite Proof_theorem with (A := A) in PROVE. destruct PROVE as [q CHECK].
  assert (FOUND : prf_check (ax_check A) q c || prf_check (ax_check A) q (neg_code c) = true).
  { unfold c. rewrite neg_code_spec. rewrite CHECK. rewrite orb_true_r. reflexivity. }
  obtain (q0 & SEARCH & TRUE) with FOUND by search_spec.
  assert (CHECK0 : prf_check (ax_check A) q0 c = false).
  { destruct (prf_check (ax_check A) q0 c) eqn: E; [ | reflexivity].
    contradiction NOT_PROVE. rewrite Proof_theorem with (A := A). exists q0. exact E.
  }
  pose proof (hT_spec n q0 SEARCH) as SPEC. unfold verdict_g in SPEC. fold c in SPEC. rewrite CHECK0 in SPEC. exact SPEC.
Qed.

Definition kleene_code : nat :=
  code_MuRec hT_prog.

Definition Kleene_frm : frm L_arith :=
  sigma_frm kleene_code.

Theorem Kleene_unprovable
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Kleene_frm.
Proof.
  intros PROVE. obtain EXT with EXTENDS by ofTheory_mono.
  assert (NOT_NEG : FolTheory.ofTheory T ⊬ Neg_frm Kleene_frm).
  { intros PROVE'. apply CONSISTENT. eapply ContradictionI; [exact PROVE | exact PROVE']. }
  pose proof (hT_zero kleene_code PROVE NOT_NEG) as H0. pose proof (d_spec hT_prog 0 H0) as H1. change (flip 0) with 1 in H1.
  assert (NE : 0 <> 1) by lia. pose proof (D_false kleene_code 1 0 H1 NE) as NEG.
  apply NOT_NEG. unfold Kleene_frm. rewrite sigma_frm_eq. eapply extend_proves; [exact EXT | exact NEG].
Qed.

Theorem Kleene_unrefutable
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Neg_frm Kleene_frm.
Proof.
  intros PROVE. obtain EXT with EXTENDS by ofTheory_mono.
  assert (NOT_K : FolTheory.ofTheory T ⊬ Kleene_frm).
  { intros PROVE'. apply CONSISTENT. eapply ContradictionI; [exact PROVE' | exact PROVE]. }
  pose proof (hT_one kleene_code PROVE NOT_K) as H0. pose proof (d_spec hT_prog 1 H0) as H1. change (flip 1) with 0 in H1.
  pose proof (D_true kleene_code 0 H1) as TRUE.
  apply NOT_K. unfold Kleene_frm. rewrite sigma_frm_eq. eapply extend_proves; [exact EXT | exact TRUE].
Qed.

Corollary Kleene_incompleteness
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Kleene_frm /\ FolTheory.ofTheory T ⊬ Neg_frm Kleene_frm.
Proof.
  split; [eapply Kleene_unprovable | eapply Kleene_unrefutable]; [exact EXTENDS | exact CONSISTENT | exact EXTENDS | exact CONSISTENT].
Qed.

End PROOF_SEARCH.

#[global] Arguments hT_prog {T}.
#[global] Arguments kleene_code {T}.
#[global] Arguments Kleene_frm {T}.
