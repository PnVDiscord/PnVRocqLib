Require Import Stdlib.ZArith.ZArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Logic.BasicFol.

Module LinearArithmetic.

Import ListNotations.
Import FolNotations.
Import DoNotations.

#[local] Open Scope monad_scope.
#[local] Open Scope Z_scope.

(** The two front ends share this syntax. Products are accepted only when
    one of the two operands is a closed arithmetic expression. *)
Inductive expr : Set :=
  | Lit (n : Z)
  | Var (x : ivar)
  | Add (t : expr) (t' : expr)
  | Sub (t : expr) (t' : expr)
  | Mul (t : expr) (t' : expr).

Variant comparison : Set :=
  | Equal
  | Less
  | LessEqual.

Inductive formula : Set :=
  | Atom (op : comparison) (t : expr) (t' : expr)
  | Bottom
  | Not (p : formula)
  | Imp (p : formula) (p' : formula).

Definition eval (rho : ivar -> Z) : expr -> Z :=
  fix go (t : expr) : Z :=
    match t with
    | Lit n => n
    | Var x => rho x
    | Add t t' => go t + go t'
    | Sub t t' => go t - go t'
    | Mul t t' => go t * go t'
    end.

Definition compare (op : comparison) (n : Z) (n' : Z) : Prop :=
  match op with Equal => n = n' | Less => n < n' | LessEqual => n <= n' end.

Definition interpret (rho : ivar -> Z) : formula -> Prop :=
  fix go (p : formula) : Prop :=
    match p with
    | Atom op t t' => compare op (eval rho t) (eval rho t')
    | Bottom => False
    | Not p => ~ go p
    | Imp p p' => go p -> go p'
    end.

Lemma interpret_decidable (rho : ivar -> Z) (p : formula)
  : interpret rho p \/ ~ interpret rho p.
Proof.
  induction p as [op t t' | | p IH | p IH p' IH']; simpl; try tauto.
  destruct op; simpl; lia.
Qed.

Section FRONTEND.

Context {L : language}.

Definition bot_bodyb (p : frm L) : bool :=
  match p with
  | All_frm x (Eqn_frm (Var_trm y) (Var_trm z)) => Nat.eqb x y && Nat.eqb x z
  | _ => false
  end.

Lemma bot_bodyb_spec (p : frm L)
  : bot_bodyb p = true <-> (exists x, p = All_frm x (Eqn_frm (Var_trm x) (Var_trm x))).
Proof.
  split.
  - destruct p as [ | | | | x [ | [y | | ] [z | | ] | | | ]]; try discriminate.
    simpl. rewrite andb_true_iff, Nat.eqb_eq, Nat.eqb_eq. intros (<- & <-). now exists x.
  - intros (x & ->). simpl. now rewrite Nat.eqb_refl.
Qed.

Lemma bot_bodyb_alpha (p : frm L)
  (BODY : bot_bodyb p = true)
  : Neg_frm p ≡ Bot_frm.
Proof.
  rewrite bot_bodyb_spec in BODY. destruct BODY as (x & ->).
  apply alpha_Neg_frm. apply alpha_All_frm with (z := x).
  - rewrite subst_frm_unfold, subst_frm_unfold. rewrite subst_trm_unfold, subst_trm_unfold.
    unfold one_subst, cons_subst. destruct (B.decide (x = x)); [reflexivity | contradiction].
  - rewrite is_free_in_frm_unfold, Nat.eqb_refl. now rewrite andb_false_r.
  - destruct x; reflexivity.
Qed.

Context (read_trm : trm L -> option expr) (read_atom : frm L -> option formula).

Fixpoint read_formula (p : frm L) : option formula :=
  match p with
  | Rel_frm _ _ => read_atom p
  | Eqn_frm t t' => liftM2 (Atom Equal) (read_trm t) (read_trm t')
  | Neg_frm p => if bot_bodyb p then Some Bottom else fmap Not (read_formula p)
  | Imp_frm p p' => liftM2 Imp (read_formula p) (read_formula p')
  | All_frm _ _ => None
  end.

(** Both arithmetic readers reduce preservation of truth to their atomic cases. *)
Lemma read_formula_spec (M : isStructureOf L) (env : ivar -> M.(domain_of_discourse)) (rho : ivar -> Z) (phi : frm L) (p : formula)
  (REL : forall R, forall ts, forall q, read_atom (Rel_frm R ts) = Some q -> (interpret rho q <-> interpret_frm M env (Rel_frm R ts)))
  (EQ : forall t, forall t', forall a, forall a', read_trm t = Some a -> read_trm t' = Some a' -> (eval rho a = eval rho a' <-> interpret_frm M env (Eqn_frm t t')))
  (READ : read_formula phi = Some p)
  : interpret rho p <-> interpret_frm M env phi.
Proof.
  revert p READ. induction phi as [R ts | t t' | phi IH | phi IH psi IH' | x phi IH]; intros p READ.
  - now apply REL.
  - simpl in READ. destruct (read_trm t) as [a | ] eqn: ARG; [ | discriminate].
    destruct (read_trm t') as [a' | ] eqn: ARG'; inv READ. now apply EQ.
  - simpl in READ. destruct (bot_bodyb phi) eqn: BODY.
    + inv READ. rewrite bot_bodyb_spec in BODY. destruct BODY as (x & ->).
      simpl. split; [contradiction | ]. intros NEG. apply NEG. intros d. reflexivity.
    + destruct (read_formula phi) as [q | ]; inv READ. simpl. now rewrite IH by reflexivity.
  - simpl in READ. destruct (read_formula phi) as [q | ]; [ | discriminate].
    destruct (read_formula psi) as [q' | ]; inv READ. simpl. now rewrite IH, IH' by reflexivity.
  - discriminate.
Qed.

End FRONTEND.

Fixpoint expr_vars (t : expr) : list ivar :=
  match t with
  | Lit _ => []
  | Var x => [x]
  | Add t t' | Sub t t' | Mul t t' => expr_vars t ++ expr_vars t'
  end.

Fixpoint formula_vars (p : formula) : list ivar :=
  match p with
  | Atom _ t t' => expr_vars t ++ expr_vars t'
  | Bottom => []
  | Not p => formula_vars p
  | Imp p p' => formula_vars p ++ formula_vars p'
  end.

Definition columns (p : formula) : list ivar :=
  nodup Nat.eq_dec (formula_vars p).

Fixpoint closed (t : expr) : option Z :=
  match t with
  | Lit n => Some n
  | Var _ => None
  | Add t t' => liftM2 Z.add (closed t) (closed t')
  | Sub t t' => liftM2 Z.sub (closed t) (closed t')
  | Mul t t' => liftM2 Z.mul (closed t) (closed t')
  end.

Lemma closed_eval (rho : ivar -> Z) (t : expr) (n : Z)
  (CLOSED : closed t = Some n)
  : eval rho t = n.
Proof.
  revert n CLOSED. induction t as [n | x | t IH t' IH' | t IH t' IH' | t IH t' IH']; simpl; intros m CLOSED.
  - now injection CLOSED.
  - discriminate.
  - destruct (closed t), (closed t'); inv CLOSED. now f_equal; apply IH + apply IH'; reflexivity.
  - destruct (closed t), (closed t'); inv CLOSED. now f_equal; apply IH + apply IH'; reflexivity.
  - destruct (closed t), (closed t'); inv CLOSED. now f_equal; apply IH + apply IH'; reflexivity.
Qed.

(** A row [a · v <= b] is also the affine expression [a · v - b].
    This convention lets comparisons, linear combinations and integer
    division use one representation. *)
#[projections(primitive)]
Record row : Set :=
  mkRow
  { coeff : list Z
  ; bound : Z
  } as r.

Fixpoint dot (a : list Z) (vs : list Z) : Z :=
  match a, vs with
  | m :: a', v :: vs' => m * v + dot a' vs'
  | _, _ => 0
  end.

Definition holds (vs : list Z) (r : row) : Prop :=
  dot r.(coeff) vs <= r.(bound).

Definition value (vs : list Z) (r : row) : Z :=
  dot r.(coeff) vs - r.(bound).

Definition weighted (m : Z) (m' : Z) : list Z -> list Z -> list Z :=
  fix go (a : list Z) (a' : list Z) {struct a} : list Z :=
    match a, a' with
    | n :: ns, n' :: ns' => (m * n + m' * n') :: go ns ns'
    | _, _ => []
    end.

Definition scale (m : Z) (r : row) : row :=
  mkRow (map (Z.mul m) r.(coeff)) (m * r.(bound)).

Definition lin (m : Z) (m' : Z) (r : row) (r' : row) : option row :=
  if Nat.eqb (length r.(coeff)) (length r'.(coeff)) then
    Some (mkRow (weighted m m' r.(coeff) r'.(coeff)) (m * r.(bound) + m' * r'.(bound)))
  else
    None.

Definition round (d : Z) (r : row) : option row :=
  if (0 <? d) && forallb (fun n => (n mod d =? 0)) r.(coeff) then
    Some (mkRow (map (fun n => n / d) r.(coeff)) (r.(bound) / d))
  else
    None.

Definition closes (r : row) : bool :=
  (r.(bound) <? 0) && forallb (Z.eqb 0) r.(coeff).

Lemma weighted_length (m : Z) (m' : Z) (a : list Z) (a' : list Z)
  (LEN : length a = length a')
  : length (weighted m m' a a') = length a.
Proof.
  revert a' LEN. induction a as [ | n a IH]; intros [ | n' a'] LEN; try discriminate.
  - reflexivity.
  - simpl. f_equal. apply IH. now injection LEN.
Qed.

Lemma dot_weighted (m : Z) (m' : Z) (a : list Z) (a' : list Z) (vs : list Z)
  (LEN : length a = length a')
  : dot (weighted m m' a a') vs = m * dot a vs + m' * dot a' vs.
Proof.
  revert a' vs LEN. induction a as [ | n a IH]; intros [ | n' a'] [ | v vs] LEN; try discriminate; simpl; try ring.
  - rewrite IH by now injection LEN. ring.
Qed.

Lemma dot_scale (m : Z) (a : list Z) (vs : list Z)
  : dot (map (Z.mul m) a) vs = m * dot a vs.
Proof.
  revert vs. induction a as [ | n a IH]; intros [ | v vs]; simpl; try ring.
  rewrite IH. ring.
Qed.

Lemma lin_value (vs : list Z) (m : Z) (m' : Z) (r : row) (r' : row) (r'' : row)
  (LIN : lin m m' r r' = Some r'')
  : value vs r'' = m * value vs r + m' * value vs r'.
Proof.
  unfold lin in LIN. destruct (Nat.eqb _ _) eqn: LEN; [ | discriminate]. inv LIN.
  rewrite Nat.eqb_eq in LEN. unfold value. simpl. rewrite dot_weighted by exact LEN. ring.
Qed.

Corollary scale_value (vs : list Z) (m : Z) (r : row)
  : value vs (scale m r) = m * value vs r.
Proof.
  unfold value, scale. simpl. rewrite dot_scale. ring.
Qed.

Corollary lin_holds (vs : list Z) (m : Z) (m' : Z) (r : row) (r' : row) (r'' : row)
  (NONNEG : 0 <= m)
  (NONNEG' : 0 <= m')
  (FIRST : holds vs r)
  (SECOND : holds vs r')
  (LIN : lin m m' r r' = Some r'')
  : holds vs r''.
Proof.
  pose proof (lin_value vs m m' r r' r'' LIN) as EQ. unfold value, holds in *. nia.
Qed.

Lemma dot_round (d : Z) (a : list Z) (vs : list Z)
  (POS : 0 < d)
  (DIVIDES : forallb (fun n => (n mod d =? 0)) a = true)
  : d * dot (map (fun n => n / d) a) vs = dot a vs.
Proof.
  revert vs. induction a as [ | n a IH]; intros [ | v vs]; simpl; try ring.
  simpl in DIVIDES. rewrite andb_true_iff, Z.eqb_eq in DIVIDES. destruct DIVIDES as (EQ & REST).
  pose proof (Z.div_mod n d) as DIV. assert (NE : d ≠ 0) by lia.
  obtain E with NE by DIV. rewrite EQ, Z.add_0_r in E.
  rewrite Z.mul_add_distr_l, Z.mul_assoc, <- E, IH by exact REST. reflexivity.
Qed.

Lemma round_holds (vs : list Z) (d : Z) (r : row) (r' : row)
  (FIRST : holds vs r)
  (ROUND : round d r = Some r')
  : holds vs r'.
Proof.
  unfold round in ROUND. destruct (_ && _)%bool eqn: CHECK; [ | discriminate]. inv ROUND.
  rewrite andb_true_iff, Z.ltb_lt in CHECK. destruct CHECK as (POS & DIVIDES).
  unfold holds. simpl. apply Z.div_le_lower_bound; [exact POS | ].
  rewrite dot_round by assumption. exact FIRST.
Qed.

Lemma closes_false (vs : list Z) (r : row)
  (FIRST : holds vs r)
  (CLOSE : closes r = true)
  : False.
Proof.
  unfold closes in CLOSE. rewrite andb_true_iff, Z.ltb_lt in CLOSE. destruct CLOSE as (NEG & ZERO).
  assert (EQ : dot r.(coeff) vs = 0).
  { clear FIRST. revert vs. induction r.(coeff) as [ | n a IH]; intros [ | v vs]; try reflexivity.
    cbn [forallb] in ZERO. rewrite andb_true_iff, Z.eqb_eq in ZERO. destruct ZERO as (<- & ZERO). simpl. now apply IH.
  }
  unfold holds in FIRST. lia.
Qed.

Variant step : Set :=
  | Lin (i : nat) (m : N) (i' : nat) (m' : N)
  | Round (i : nat) (d : positive)
  | Close (i : nat).

Definition certificate : Set :=
  list (list step).

Fixpoint check_steps (rs : list row) (steps : list step) {struct steps} : bool :=
  match steps with
  | [] => false
  | Lin i m i' m' :: steps' =>
    match nth_error rs i, nth_error rs i' with
    | Some r, Some r' => maybe false (fun r'' => check_steps (rs ++ [r'']) steps') (lin (Z.of_N m) (Z.of_N m') r r')
    | _, _ => false
    end
  | Round i d :: steps' =>
    maybe false (fun r => maybe false (fun r' => check_steps (rs ++ [r']) steps') (round (Zpos d) r)) (nth_error rs i)
  | Close i :: steps' => if L.null steps' then maybe false closes (nth_error rs i) else false
  end.

Section REPLAY.

Context (P : row -> Prop) (C : Prop).
Context (LIN : forall m : N, forall m' : N, forall r : row, forall r' : row, forall r'' : row, P r -> P r' -> lin (Z.of_N m) (Z.of_N m') r r' = Some r'' -> P r'').
Context (ROUND : forall d : positive, forall r : row, forall r' : row, P r -> round (Zpos d) r = Some r' -> P r').
Context (CLOSE : forall r : row, P r -> closes r = true -> C).

Theorem check_steps_ind (rs : list row) (steps : list step)
  (INIT : Forall P rs)
  (CHECK : check_steps rs steps = true)
  : C.
Proof.
  revert rs INIT CHECK. induction steps as [ | [i m i' m' | i d | i] steps IH]; intros rs INIT CHECK; simpl in CHECK; [discriminate | | | ].
  - destruct (nth_error rs i) as [r | ] eqn: LEFT; [ | discriminate].
    destruct (nth_error rs i') as [r' | ] eqn: RIGHT; [ | discriminate].
    destruct (lin (Z.of_N m) (Z.of_N m') r r') as [r'' | ] eqn: NEW; [ | discriminate].
    eapply IH; [ | exact CHECK]. rewrite Forall_app. split; [exact INIT | ]. econs; [ | econs].
    rewrite Forall_forall in INIT. eapply LIN; [ | | exact NEW].
    + apply INIT. now apply nth_error_In with (n := i).
    + apply INIT. now apply nth_error_In with (n := i').
  - destruct (nth_error rs i) as [r | ] eqn: LEFT; [ | discriminate]. simpl in CHECK.
    destruct (round (Zpos d) r) as [r' | ] eqn: NEW; [ | discriminate].
    eapply IH; [ | exact CHECK]. rewrite Forall_app. split; [exact INIT | ]. econs; [ | econs].
    rewrite Forall_forall in INIT. eapply ROUND; [ | exact NEW]. apply INIT. now apply nth_error_In with (n := i).
  - destruct (L.null steps); [ | discriminate]. destruct (nth_error rs i) as [r | ] eqn: LEFT; [ | discriminate].
    rewrite Forall_forall in INIT. apply CLOSE with (r := r); [ | exact CHECK]. apply INIT. now apply nth_error_In with (n := i).
Qed.

End REPLAY.

Definition basis (n : nat) (i : nat) : list Z :=
  map (fun j => if Nat.eqb j i then 1 else 0) (seq 0 n).

Definition variable (n : nat) (i : nat) : row :=
  mkRow (basis n i) 0.

Definition constant (n : nat) (m : Z) : row :=
  mkRow (repeat 0 n) (-m).

Corollary dot_zero (n : nat) (vs : list Z)
  : dot (repeat 0 n) vs = 0.
Proof.
  revert vs. induction n as [ | n IH]; intros [ | v vs]; simpl; auto.
Qed.

Lemma dot_basis (vs : list Z) (i : nat) (v : Z)
  (LOOKUP : nth_error vs i = Some v)
  : dot (basis (length vs) i) vs = v.
Proof.
  unfold basis. revert i LOOKUP. induction vs as [ | v' vs IH]; intros [ | i] LOOKUP; try discriminate.
  - injection LOOKUP as ->. cbn [length seq map]. rewrite <- seq_shift, map_map.
    change (1 * v + dot (map (fun _ : nat => 0) (seq 0 (length vs))) vs = v).
    rewrite map_const, length_seq, dot_zero. ring.
  - cbn [length seq map]. rewrite <- seq_shift, map_map.
    change (0 * v' + dot (map (fun j => if Nat.eqb j i then 1 else 0) (seq 0 (length vs))) vs = v).
    simpl. now apply IH.
Qed.

Definition binary (m : Z) (o : option row) (o' : option row) : option row := do
  'r <- o;
  'r' <- o';
  lin 1 m r r'.

Definition linearize (xs : list ivar) : expr -> option row :=
  fix go (t : expr) : option row :=
    match t with
    | Lit m => Some (constant (length xs) m)
    | Var x => fmap (variable (length xs)) (list_index x xs)
    | Add t t' => binary 1 (go t) (go t')
    | Sub t t' => binary (-1) (go t) (go t')
    | Mul t t' =>
      match closed t with
      | Some m => fmap (scale m) (go t')
      | None => liftM2 scale (closed t') (go t)
      end
    end.

Lemma linearize_value (rho : ivar -> Z) (xs : list ivar) (t : expr) (r : row)
  (READ : linearize xs t = Some r)
  : value (map rho xs) r = eval rho t.
Proof.
  revert r READ. induction t as [m | x | t IH t' IH' | t IH t' IH' | t IH t' IH']; intros r READ; cbn [linearize eval] in *.
  - inv READ. unfold value, constant. simpl. rewrite dot_zero. ring.
  - destruct (list_index x xs) as [i | ] eqn: INDEX; inv READ.
    unfold value, variable. simpl. rewrite Z.sub_0_r, <- length_map with (f := rho).
    apply dot_basis. rewrite nth_error_map, list_index_sound with (x := x) by exact INDEX. reflexivity.
  - destruct (linearize xs t) as [r' | ], (linearize xs t') as [r'' | ]; try discriminate.
    change (lin 1 1 r' r'' = Some r) in READ.
    rewrite lin_value with (LIN := READ), IH, IH' by reflexivity. ring.
  - destruct (linearize xs t) as [r' | ], (linearize xs t') as [r'' | ]; try discriminate.
    change (lin 1 (-1) r' r'' = Some r) in READ.
    rewrite lin_value with (LIN := READ), IH, IH' by reflexivity. ring.
  - destruct (closed t) as [m | ] eqn: CLOSED.
    + destruct (linearize xs t') as [r' | ]; inv READ.
      rewrite scale_value, IH' by reflexivity. now rewrite closed_eval with (CLOSED := CLOSED).
    + destruct (closed t') as [m | ] eqn: CLOSED'; [ | discriminate]. destruct (linearize xs t) as [r' | ]; inv READ.
      rewrite scale_value, IH by reflexivity. rewrite closed_eval with (CLOSED := CLOSED'). ring.
Qed.

Definition strict (r : row) : row :=
  mkRow r.(coeff) (r.(bound) - 1).

Definition branches : Set :=
  list (list row).

Definition split_atom (sign : bool) (op : comparison) (r : row) : branches :=
  let r' := scale (-1) r in
  match sign, op with
  | true, Equal => [[r; r']]
  | false, Equal => [[strict r]; [strict r']]
  | true, Less => [[strict r]]
  | false, Less => [[r']]
  | true, LessEqual => [[r]]
  | false, LessEqual => [[strict r']]
  end.

Definition product (bs : branches) (bs' : branches) : branches :=
  flat_map (fun rs => map (app rs) bs') bs.

Definition decompose (xs : list ivar) : bool -> formula -> option branches :=
  fix go (sign : bool) (p : formula) {struct p} : option branches :=
    match p with
    | Atom op t t' => fmap (split_atom sign op) (binary (-1) (linearize xs t) (linearize xs t'))
    | Bottom => Some (if sign then [] else [[]])
    | Not p => go (negb sign) p
    | Imp p p' =>
      if sign then
        liftM2 (@app (list row)) (go false p) (go true p')
      else
        liftM2 product (go true p) (go false p')
    end.

Variant feasible (P : row -> Prop) (bs : branches) : Prop :=
  | feasible_intro (rs : list row)
    (BRANCH : In rs bs)
    (SAT : Forall P rs).

Section FEASIBILITY.

Context (P : row -> Prop).

Lemma feasible_app (bs : branches) (bs' : branches)
  : feasible P (bs ++ bs') <-> (feasible P bs \/ feasible P bs').
Proof.
  split.
  - intros [rs IN SAT]. rewrite in_app_iff in IN. destruct IN as [IN | IN].
    + left. now exists rs.
    + right. now exists rs.
  - intros [[rs IN SAT] | [rs IN SAT]]; exists rs; try assumption; rewrite in_app_iff; tauto.
Qed.

Lemma feasible_product (bs : branches) (bs' : branches)
  : feasible P (product bs bs') <-> (feasible P bs /\ feasible P bs').
Proof.
  unfold product. split.
  - intros [rs IN SAT]. rewrite in_flat_map in IN. destruct IN as (rs' & IN & IN').
    rewrite in_map_iff in IN'. destruct IN' as (rs'' & <- & IN'). rewrite Forall_app in SAT.
    destruct SAT as (SAT & SAT'). split; [now exists rs' | now exists rs''].
  - intros ([rs IN SAT] & [rs' IN' SAT']). exists (rs ++ rs').
    + rewrite in_flat_map. exists rs. split; [exact IN | now apply in_map].
    + now rewrite Forall_app.
Qed.

Corollary feasible_nil
  : ~ feasible P [].
Proof.
  intros [rs IN _]. contradiction.
Qed.

Lemma feasible_cons (rs : list row) (bs : branches)
  : feasible P (rs :: bs) <-> (Forall P rs \/ feasible P bs).
Proof.
  split.
  - intros [rs' [<- | IN] SAT]; [now left | ]. right. now exists rs'.
  - intros [SAT | [rs' IN SAT]].
    + exists rs; [now left | exact SAT].
    + exists rs'; [now right | exact SAT].
Qed.

End FEASIBILITY.

Definition signed (sign : bool) (P : Prop) : Prop :=
  if sign then P else ~ P.

Corollary holds_iff (vs : list Z) (r : row)
  : holds vs r <-> value vs r <= 0.
Proof.
  unfold holds, value. lia.
Qed.

Corollary holds_strict_iff (vs : list Z) (r : row)
  : holds vs (strict r) <-> value vs r < 0.
Proof.
  unfold strict, holds, value. simpl. lia.
Qed.

Lemma split_atom_spec (vs : list Z) (sign : bool) (op : comparison) (r : row) (m : Z) (m' : Z)
  (DIFF : value vs r = m - m')
  : feasible (holds vs) (split_atom sign op r) <-> signed sign (compare op m m').
Proof.
  pose proof (scale_value vs (-1) r) as OPP.
  assert (EMP : Forall (holds vs) [] <-> True) by now split.
  assert (NIL : feasible (holds vs) [] <-> False) by now split; apply feasible_nil + contradiction.
  destruct sign, op; cbn [signed compare split_atom]; repeat rewrite feasible_cons; repeat rewrite Forall_cons_iff; repeat rewrite holds_strict_iff; repeat rewrite holds_iff; rewrite EMP, NIL; lia.
Qed.

Lemma decompose_spec (xs : list ivar) (rho : ivar -> Z) (p : formula) (sign : bool) (bs : branches)
  (READ : decompose xs sign p = Some bs)
  : feasible (holds (map rho xs)) bs <-> signed sign (interpret rho p).
Proof.
  revert sign bs READ. induction p as [op t t' | | p IH | p IH p' IH']; intros sign bs READ; cbn [decompose interpret] in *.
  - destruct (linearize xs t) as [r | ] eqn: LEFT; [ | discriminate].
    destruct (linearize xs t') as [r' | ] eqn: RIGHT; [ | discriminate].
    change (fmap (split_atom sign op) (lin 1 (-1) r r') = Some bs) in READ.
    destruct (lin 1 (-1) r r') as [r'' | ] eqn: LIN; inv READ.
    apply split_atom_spec. rewrite lin_value with (LIN := LIN), linearize_value with (READ := LEFT), linearize_value with (READ := RIGHT). ring.
  - destruct sign; inv READ; simpl.
    + split; [apply feasible_nil | contradiction].
    + split; [tauto | ]. intros _. exists []; [now left | econs].
  - rewrite IH with (sign := negb sign) by exact READ. pose proof (interpret_decidable rho p) as DEC.
    destruct sign; simpl; tauto.
  - pose proof (interpret_decidable rho p) as DEC. pose proof (interpret_decidable rho p') as DEC'. destruct sign.
    + destruct (decompose xs false p) as [bs' | ] eqn: A; [ | discriminate].
      destruct (decompose xs true p') as [bs'' | ] eqn: B; inv READ.
      rewrite feasible_app, IH with (sign := false), IH' with (sign := true) by assumption. simpl. tauto.
    + destruct (decompose xs true p) as [bs' | ] eqn: A; [ | discriminate].
      destruct (decompose xs false p') as [bs'' | ] eqn: B; inv READ.
      rewrite feasible_product, IH with (sign := true), IH' with (sign := false) by assumption. simpl. tauto.
Qed.

Definition lower_bounds (n : nat) : list row :=
  map (fun i => scale (-1) (variable n i)) (seq 0 n).

Definition prepare (natural : bool) (p : formula) : option branches := do
  let xs := columns p;
  let extra := if natural then lower_bounds (length xs) else [];
  'bs <- decompose xs false p;
  ret (map (fun rs => rs ++ extra) bs).

Definition check_leaf (n : nat) (rs : list row) (steps : list step) : bool :=
  forallb (fun r => Nat.eqb (length r.(coeff)) n) rs && check_steps rs steps.

Definition check_branches (n : nat) : branches -> certificate -> bool :=
  fix go (bs : branches) (c : certificate) {struct bs} : bool :=
    match bs, c with
    | [], [] => true
    | rs :: bs', steps :: c' => check_leaf n rs steps && go bs' c'
    | _, _ => false
    end.

Definition check (natural : bool) (p : formula) (c : certificate) : bool :=
  maybe false (fun bs => check_branches (length (columns p)) bs c) (prepare natural p).

Lemma checked_leaf (n : nat) (bs : branches) (c : certificate) (rs : list row)
  (CHECK : check_branches n bs c = true)
  (IN : In rs bs)
  : exists steps, check_leaf n rs steps = true.
Proof.
  revert c CHECK. induction bs as [ | rs' bs IH]; intros [ | steps c] CHECK; try contradiction; try discriminate.
  simpl in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as (FIRST & REST). destruct IN as [<- | IN].
  - now exists steps.
  - eapply IH; [exact IN | exact REST].
Qed.

(** Search keeps the source of each inequality. The continuation receives the
    next free index and the index of this row. Only the part used to close a
    branch is emitted as a straight-line certificate. *)
#[projections(primitive)]
Record derived : Set :=
  mkDerived
  { inequality : row
  ; emit (next : nat) (k : nat -> nat -> list step) : list step
  } as a.

Definition initial (entry : nat * row) : derived :=
  mkDerived (snd entry) (fun next => fun k => k next (fst entry)).

Definition coefficient_gcd (r : row) : Z :=
  fold_right Z.gcd 0 r.(coeff).

Definition normalize (a : derived) : derived :=
  let d := coefficient_gcd a.(inequality) in
  if 1 <? d then
    match round d a.(inequality) with
    | Some r => mkDerived r (fun next => fun k => a.(emit) next (fun j => fun i => Round i (Z.to_pos d) :: k (S j) j))
    | None => a
    end
  else
    a.

Definition activate (rs : list row) : list derived :=
  map (fun entry => normalize (initial entry)) (combine (seq O (length rs)) rs).

Definition combine_rows (m : N) (m' : N) (a : derived) (a' : derived) : option derived := do
  'r <- lin (Z.of_N m) (Z.of_N m') a.(inequality) a'.(inequality);
  ret (normalize (mkDerived r (fun next => fun k => a.(emit) next (fun j => fun i => a'.(emit) j (fun j' => fun i' => Lin i m i' m' :: k (S j') j'))))).

Definition pivot (i : nat) (a : derived) : Z :=
  nth i a.(inequality).(coeff) 0.

Definition cancel (i : nat) (a : derived) (a' : derived) : option derived :=
  let m := pivot i a in let m' := -pivot i a' in let d := Z.gcd m m' in combine_rows (Z.to_N (m' / d)) (Z.to_N (m / d)) a a'.

Definition eliminate (i : nat) (rs : list derived) : list derived :=
  let pos := filter (fun a => 0 <? pivot i a) rs in
  let neg := filter (fun a => pivot i a <? 0) rs in
  filter (fun a => pivot i a =? 0) rs ++ flat_map (fun a => L.mapMaybe (cancel i a) neg) pos.

Definition closing (a : derived) : bool :=
  closes a.(inequality).

Fixpoint eliminate_all (is : list nat) (rs : list derived) {struct is} : option derived :=
  match find closing rs with
  | Some a => Some a
  | None =>
    match is with
    | [] => None
    | i :: is' => eliminate_all is' (eliminate i rs)
    end
  end.

Definition leaf_search (n : nat) (rs : list row) : option (list step) :=
  fmap (fun a => a.(emit) (length rs) (fun _ => fun i => [Close i])) (eliminate_all (seq O n) (activate rs)).

Definition search (natural : bool) (p : formula) : option certificate := do
  'bs <- prepare natural p;
  'c <- traverse (leaf_search (length (columns p))) bs;
  if check_branches (length (columns p)) bs c then ret c else None.

Theorem search_checked (natural : bool) (p : formula) (c : certificate)
  (FOUND : search natural p = Some c)
  : check natural p c = true.
Proof.
  unfold search, check in *. destruct (prepare natural p) as [bs | ]; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in FOUND. destruct (traverse _ bs) as [c' | ]; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in FOUND. destruct (check_branches _ _ _) eqn: CHECK; inv FOUND. exact CHECK.
Qed.

(** [extends rs rs'] records that old step indices keep their meaning. *)
Definition extends (rs : list row) (rs' : list row) : Prop :=
  forall i : nat, forall r : row, nth_error rs i = Some r -> nth_error rs' i = Some r.

Corollary extends_trans (rs : list row) (rs' : list row) (rs'' : list row)
  (FIRST : extends rs rs')
  (SECOND : extends rs' rs'')
  : extends rs rs''.
Proof.
  intros i r IN. apply SECOND. now apply FIRST.
Qed.

Lemma extends_snoc (rs : list row) (r : row)
  : extends rs (rs ++ [r]).
Proof.
  intros i r' IN. rewrite nth_error_app1; [exact IN | ].
  rewrite <- nth_error_Some. congruence.
Qed.

Corollary nth_error_snoc (rs : list row) (r : row)
  : nth_error (rs ++ [r]) (length rs) = Some r.
Proof.
  rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Definition justified (rs : list row) (a : derived) : Prop :=
  forall rs' : list row, extends rs rs' -> forall k : nat -> nat -> list step, (forall rs'' : list row, extends rs' rs'' -> forall i : nat, nth_error rs'' i = Some a.(inequality) -> check_steps rs'' (k (length rs'') i) = true) -> check_steps rs' (a.(emit) (length rs') k) = true.

Lemma normalize_justified (rs : list row) (a : derived)
  (VALID : justified rs a)
  : justified rs (normalize a).
Proof.
  unfold normalize. remember (coefficient_gcd a.(inequality)) as d.
  destruct (1 <? d) eqn: GT; [ | exact VALID]. destruct (round d a.(inequality)) as [r | ] eqn: DIV; [ | exact VALID].
  rewrite Z.ltb_lt in GT. intros rs' EXT k CONT. simpl. apply VALID; [exact EXT | ].
  intros rs'' EXT' i LOOKUP. cbn [check_steps]. rewrite LOOKUP. unfold maybe. cbn [B.maybe].
  rewrite Z2Pos.id by lia. rewrite DIV. replace (S (length rs'')) with (length (rs'' ++ [r])) by now rewrite length_app, Nat.add_1_r.
  apply CONT; [ | apply nth_error_snoc]. eapply extends_trans; [exact EXT' | apply extends_snoc].
Qed.

Lemma combine_justified (rs : list row) (m : N) (m' : N) (a : derived) (a' : derived) (a'' : derived)
  (FIRST : justified rs a)
  (SECOND : justified rs a')
  (RUN : combine_rows m m' a a' = Some a'')
  : justified rs a''.
Proof.
  unfold combine_rows in RUN. destruct (lin _ _ _ _) as [r | ] eqn: SUM; inv RUN.
  apply normalize_justified. intros rs' EXT k CONT. simpl. apply FIRST; [exact EXT | ].
  intros rs'' EXT' i LEFT. apply SECOND; [now apply extends_trans with (rs' := rs') | ].
  intros rs''' EXT'' j RIGHT. obtain LEFT' with LEFT by EXT''.
  cbn [check_steps]. rewrite LEFT', RIGHT, SUM.
  replace (S (length rs''')) with (length (rs''' ++ [r])) by now rewrite length_app, Nat.add_1_r.
  apply CONT; [ | apply nth_error_snoc].
  eapply extends_trans; [exact EXT' | ]. eapply extends_trans; [exact EXT'' | apply extends_snoc].
Qed.

Lemma activate_justified (rs : list row) (a : derived)
  (IN : In a (activate rs))
  : justified rs a.
Proof.
  unfold activate in IN. rewrite in_map_iff in IN. destruct IN as ([i r] & <- & IN).
  apply normalize_justified. rewrite in_combine_seq in IN.
  intros rs' EXT k CONT. apply CONT with (i := i); [ | now apply EXT].
  intros j r' LOOKUP. exact LOOKUP.
Qed.

Lemma eliminate_justified (rs : list row) (as_ : list derived) (i : nat)
  (VALID : forall a : derived, In a as_ -> justified rs a)
  : forall a : derived, In a (eliminate i as_) -> justified rs a.
Proof.
  intros a IN. unfold eliminate in IN. rewrite in_app_iff in IN. destruct IN as [OLD | NEW].
  - rewrite filter_In in OLD. now apply VALID.
  - rewrite in_flat_map in NEW. destruct NEW as (a' & LEFT & IN).
    rewrite L.in_mapMaybe_iff in IN. destruct IN as (a'' & RIGHT & RUN). rewrite filter_In in LEFT, RIGHT.
    unfold cancel in RUN. eapply combine_justified; [ | | exact RUN]; now apply VALID.
Qed.

Lemma eliminate_all_justified (rs : list row) (is : list nat) (as_ : list derived) (a : derived)
  (VALID : forall a : derived, In a as_ -> justified rs a)
  (FOUND : eliminate_all is as_ = Some a)
  : justified rs a /\ closing a = true.
Proof.
  revert as_ VALID FOUND. induction is as [ | i is IH]; intros as_ VALID FOUND; simpl in FOUND.
  - destruct (find closing as_) as [a' | ] eqn: HIT; inv FOUND.
    obtain (IN & CLOSE) with HIT by find_some. split; [now apply VALID | exact CLOSE].
  - destruct (find closing as_) as [a' | ] eqn: HIT.
    + inv FOUND. obtain (IN & CLOSE) with HIT by find_some. split; [now apply VALID | exact CLOSE].
    + eapply IH; [ | exact FOUND]. now apply eliminate_justified.
Qed.

Lemma leaf_search_checked (n : nat) (rs : list row) (steps : list step)
  (WIDTH : forall r : row, In r rs -> length r.(coeff) = n)
  (FOUND : leaf_search n rs = Some steps)
  : check_leaf n rs steps = true.
Proof.
  unfold leaf_search in FOUND. destruct (eliminate_all _ _) as [a | ] eqn: HIT; inv FOUND.
  unfold check_leaf. rewrite andb_true_iff. split.
  - rewrite forallb_forall. intros r IN. rewrite Nat.eqb_eq. now apply WIDTH.
  - pose proof (eliminate_all_justified rs _ _ a (activate_justified rs) HIT) as (VALID & CLOSE).
    apply VALID.
    + intros i r IN. exact IN.
    + intros rs' EXT i IN. cbn [check_steps L.null]. rewrite IN. exact CLOSE.
Qed.

(** A difference constraint has at most one unit of positive mass and one
    unit of negative mass. The criterion applies after gcd normalization. *)
Definition mass (k : Z) : list Z -> Z :=
  fold_right (fun m => Z.add (Z.max 0 (k * m))) 0.

Definition difference (r : row) : Prop :=
  forall k : Z, k = 1 \/ k = -1 -> mass k r.(coeff) <= 1.

Definition differences (rs : list row) : Prop :=
  forall a : derived, In a (activate rs) -> difference a.(inequality).

Corollary mass_nonneg (k : Z) (xs : list Z)
  : 0 <= mass k xs.
Proof.
  induction xs as [ | x xs IH]; cbn [mass fold_right] in *; lia.
Qed.

Lemma mass_nth (k : Z) (xs : list Z) (i : nat)
  : k * nth i xs 0 <= mass k xs.
Proof.
  revert i. induction xs as [ | x xs IH]; intros [ | i]; cbn [mass fold_right nth] in *; try lia.
  - pose proof (mass_nonneg k xs) as NONNEG. lia.
  - pose proof (IH i) as LE. lia.
Qed.

Lemma pivot_unit (i : nat) (a : derived)
  (DIFF : difference a.(inequality))
  : -1 <= pivot i a <= 1.
Proof.
  pose proof (mass_nth 1 a.(inequality).(coeff) i) as POS.
  pose proof (mass_nth (-1) a.(inequality).(coeff) i) as NEG.
  pose proof (DIFF 1 (or_introl eq_refl)) as UPPER.
  pose proof (DIFF (-1) (or_intror eq_refl)) as LOWER.
  unfold pivot. lia.
Qed.

Lemma gcd_unit (xs : list Z)
  (UNIT : forall i : nat, -1 <= nth i xs 0 <= 1)
  : fold_right Z.gcd 0 xs <= 1.
Proof.
  induction xs as [ | x xs IH]; [now simpl | ]. cbn [fold_right].
  pose proof (UNIT O) as HEAD. simpl in HEAD.
  assert (CASES : x = 0 \/ x = 1 \/ x = -1) by lia.
  destruct CASES as [-> | [-> | ->]].
  - rewrite Z.gcd_0_l.
    assert (NONNEG : 0 <= fold_right Z.gcd 0 xs).
    { destruct xs; [easy | apply Z.gcd_nonneg]. }
    rewrite Z.abs_eq by exact NONNEG. apply IH. intros i. exact (UNIT (S i)).
  - rewrite Z.gcd_1_l. lia.
  - rewrite Z.gcd_opp_l with (n := 1), Z.gcd_1_l. lia.
Qed.

Lemma normalize_difference (a : derived)
  (DIFF : difference a.(inequality))
  : normalize a = a.
Proof.
  assert (LE : coefficient_gcd a.(inequality) <= 1).
  { apply gcd_unit. intros i. now apply pivot_unit. }
  unfold normalize. destruct (1 <? _) eqn: GT; [ | reflexivity]. rewrite Z.ltb_lt in GT. lia.
Qed.

Lemma normalize_width (a : derived)
  : length (normalize a).(inequality).(coeff) = length a.(inequality).(coeff).
Proof.
  unfold normalize. destruct (1 <? _) eqn: GT; [ | reflexivity].
  unfold round. destruct (_ && _)%bool; [apply length_map | reflexivity].
Qed.

Lemma round_strengthens (vs : list Z) (d : Z) (r : row) (r' : row)
  (ROUND : round d r = Some r')
  (SAT : holds vs r')
  : holds vs r.
Proof.
  unfold round in ROUND. destruct (_ && _)%bool eqn: CHECK; inv ROUND.
  rewrite andb_true_iff, Z.ltb_lt in CHECK. destruct CHECK as (POS & DIVIDES).
  unfold holds in *. cbn [coeff bound] in SAT. rewrite <- dot_round with (d := d) by assumption.
  pose proof (Z.mul_div_le r.(bound) d POS) as LE. nia.
Qed.

Lemma normalize_strengthens (vs : list Z) (a : derived)
  (SAT : holds vs (normalize a).(inequality))
  : holds vs a.(inequality).
Proof.
  unfold normalize in SAT. destruct (1 <? _); [ | exact SAT].
  destruct (round _ _) as [r | ] eqn: ROUND; [ | exact SAT]. eapply round_strengthens; [exact ROUND | exact SAT].
Qed.

Lemma mass_sum (k : Z) (xs : list Z) (xs' : list Z)
  : mass k (weighted 1 1 xs xs') <= mass k xs + mass k xs'.
Proof.
  revert xs'. induction xs as [ | x xs IH]; intros [ | x' xs']; cbn [weighted mass fold_right] in *.
  - lia.
  - pose proof (mass_nonneg k xs') as LE. lia.
  - pose proof (mass_nonneg k xs) as LE. lia.
  - pose proof (IH xs') as LE. rewrite !Z.mul_1_l, Z.mul_add_distr_l. lia.
Qed.

Lemma mass_cancel (k : Z) (i : nat) (xs : list Z) (xs' : list Z)
  (SIGN : k = 1 \/ k = -1)
  (UPPER : nth i xs 0 = 1)
  (LOWER : nth i xs' 0 = -1)
  : mass k (weighted 1 1 xs xs') < mass k xs + mass k xs'.
Proof.
  revert i xs' UPPER LOWER. induction xs as [ | x xs IH]; intros [ | i] [ | x' xs'] UPPER LOWER; try discriminate.
  - pose proof (mass_sum k xs xs') as LE. simpl in UPPER, LOWER. subst x x'.
    cbn [weighted mass fold_right] in *. rewrite !Z.mul_1_l, Z.mul_add_distr_l. lia.
  - obtain LT with UPPER LOWER by IH. cbn [weighted mass fold_right] in *. rewrite !Z.mul_1_l, Z.mul_add_distr_l. lia.
Qed.

Lemma nth_sum (xs : list Z) (xs' : list Z) (i : nat)
  (LEN : length xs = length xs')
  : nth i (weighted 1 1 xs xs') 0 = nth i xs 0 + nth i xs' 0.
Proof.
  revert i xs' LEN. induction xs as [ | x xs IH]; intros [ | i] [ | x' xs'] LEN; try discriminate; try reflexivity.
  - cbn [weighted nth]. ring.
  - cbn [nth weighted]. apply IH. now injection LEN.
Qed.

Lemma cancel_unit (a : derived) (a' : derived) (i : nat)
  (LEN : length a.(inequality).(coeff) = length a'.(inequality).(coeff))
  (UPPER : pivot i a = 1)
  (LOWER : pivot i a' = -1)
  (DIFF : difference a.(inequality))
  (DIFF' : difference a'.(inequality))
  : exists a'', cancel i a a' = Some a'' /\ difference a''.(inequality) /\ length a''.(inequality).(coeff) = length a.(inequality).(coeff) /\ (forall j, pivot j a'' = pivot j a + pivot j a') /\ forall vs, value vs a''.(inequality) = value vs a.(inequality) + value vs a'.(inequality).
Proof.
  set (r := mkRow (weighted 1 1 a.(inequality).(coeff) a'.(inequality).(coeff)) (a.(inequality).(bound) + a'.(inequality).(bound))).
  assert (DIFF'' : difference r).
  { intros k SIGN. obtain LT with SIGN UPPER LOWER by mass_cancel.
    obtain POS with SIGN by DIFF. obtain NEG with SIGN by DIFF'.
    unfold r. cbn [coeff]. lia.
  }
  unfold cancel. rewrite UPPER, LOWER.
  unfold combine_rows, lin. rewrite <- LEN, Nat.eqb_refl.
  change (Z.of_N (Z.to_N (1 / Z.gcd 1 (- -1)))) with 1.
  change (Z.of_N (Z.to_N (- -1 / Z.gcd 1 (- -1)))) with 1.
  rewrite !Z.mul_1_l. cbn [bind B.option_isMonad B.maybe pure].
  rewrite normalize_difference by exact DIFF''. eexists. split; [reflexivity | ].
  splits.
  - exact DIFF''.
  - now apply weighted_length.
  - intros j. now apply nth_sum.
  - intros vs. unfold value. cbn [inequality coeff bound]. rewrite dot_weighted by exact LEN. ring.
Qed.

Section DIFFERENCE.

Context (n : nat).

Variant active (is : list nat) (rs : list derived) : Prop :=
  | active_intro
    (WIDTH : forall a, In a rs -> length a.(inequality).(coeff) = n)
    (DIFF : forall a, In a rs -> difference a.(inequality))
    (SUPPORT : forall a, In a rs -> forall i, ~ In i is -> pivot i a = 0).

Lemma activate_active (rs : list row)
  (WIDTH : forall r, In r rs -> length r.(coeff) = n)
  (DIFF : differences rs)
  : active (seq O n) (activate rs).
Proof.
  assert (WIDTH' : forall a, In a (activate rs) -> length a.(inequality).(coeff) = n).
  { intros a IN. unfold activate in IN. rewrite in_map_iff in IN. destruct IN as ([i r] & <- & IN).
    rewrite normalize_width, WIDTH; [reflexivity | ]. rewrite in_combine_seq in IN. now apply nth_error_In with (n := i).
  }
  econs; [exact WIDTH' | exact DIFF | ].
  intros a IN i OUT. rewrite in_seq in OUT. unfold pivot. apply nth_overflow. rewrite WIDTH' by exact IN. lia.
Qed.

Lemma eliminate_in (i : nat) (rs : list derived) (a : derived)
  : In a (eliminate i rs) <-> (In a rs /\ pivot i a = 0 \/ exists u, exists l, In u rs /\ 0 < pivot i u /\ In l rs /\ pivot i l < 0 /\ cancel i u l = Some a).
Proof.
  unfold eliminate. rewrite in_app_iff, filter_In, Z.eqb_eq, in_flat_map. split.
  - intros [IN | (u & UP & FOUND)]; [now left | ]. right.
    rewrite L.in_mapMaybe_iff in FOUND. destruct FOUND as (l & LO & HIT).
    rewrite filter_In, Z.ltb_lt in UP, LO. exists u, l. tauto.
  - intros [IN | (u & l & U & UP & L & LO & HIT)]; [now left | ]. right.
    exists u. rewrite filter_In, Z.ltb_lt, L.in_mapMaybe_iff. split; [now split | ].
    exists l. rewrite filter_In, Z.ltb_lt. tauto.
Qed.

Lemma active_cancel (is : list nat) (rs : list derived) (i : nat) (u : derived) (l : derived)
  (VALID : active is rs)
  (U : In u rs)
  (UP : 0 < pivot i u)
  (L : In l rs)
  (LO : pivot i l < 0)
  : exists a, cancel i u l = Some a /\ difference a.(inequality) /\ length a.(inequality).(coeff) = n /\ pivot i a = 0 /\ (forall j, pivot j a = pivot j u + pivot j l) /\ forall vs, value vs a.(inequality) = value vs u.(inequality) + value vs l.(inequality).
Proof.
  destruct VALID as [WIDTH DIFF SUPPORT].
  obtain DIFF_U with U by DIFF. obtain DIFF_L with L by DIFF.
  pose proof (pivot_unit i u DIFF_U) as BOUND_U. pose proof (pivot_unit i l DIFF_L) as BOUND_L.
  assert (UPPER : pivot i u = 1) by lia. assert (LOWER : pivot i l = -1) by lia.
  assert (LEN : length u.(inequality).(coeff) = length l.(inequality).(coeff)) by now rewrite WIDTH, WIDTH by assumption.
  obtain (a & HIT & DIFF_A & LEN_A & SUM & VALUE) with LEN UPPER LOWER DIFF_U DIFF_L by cancel_unit.
  exists a. rewrite LEN_A, WIDTH by exact U. rewrite SUM with (j := i), UPPER, LOWER.
  splits; auto.
Qed.

Lemma eliminate_active (i : nat) (is : list nat) (rs : list derived)
  (VALID : active (i :: is) rs)
  : active is (eliminate i rs).
Proof.
  assert (STEP : forall a, In a (eliminate i rs) -> length a.(inequality).(coeff) = n /\ difference a.(inequality) /\ forall j, ~ In j is -> pivot j a = 0).
  { intros a IN. rewrite eliminate_in in IN. destruct IN as [(IN & ZERO) | (u & l & U & UP & L & LO & HIT)].
    - destruct VALID as [WIDTH DIFF SUPPORT]. splits; [now apply WIDTH | now apply DIFF | ].
      intros j OUT. destruct (Nat.eq_dec j i) as [-> | NE]; [exact ZERO | ].
      apply SUPPORT; [exact IN | ]. simpl. intuition congruence.
    - obtain (a' & HIT' & DIFF_A & LEN & ZERO & SUM & VALUE) with VALID U UP L LO by active_cancel.
      rewrite HIT in HIT'. injection HIT' as <-. splits; [exact LEN | exact DIFF_A | ].
      intros j OUT. destruct (Nat.eq_dec j i) as [-> | NE]; [exact ZERO | ].
      destruct VALID as [WIDTH DIFF SUPPORT]. assert (MISS : ~ In j (i :: is)) by now simpl; intuition congruence.
      rewrite SUM, SUPPORT with (a := u), SUPPORT with (a := l) by assumption. reflexivity.
  }
  econs; intros a IN; obtain (WIDTH & DIFF & SUPPORT) with IN by STEP; assumption.
Qed.

End DIFFERENCE.

Definition pick (lo : list Z) (hi : list Z) : Z :=
  match lo, hi with
  | l :: ls, _ => fold_right Z.max l ls
  | [], u :: us => fold_right Z.min u us
  | [], [] => 0
  end.

Lemma pick_spec (lo : list Z) (hi : list Z)
  (ORDER : forall l, In l lo -> forall u, In u hi -> l <= u)
  : (forall l, In l lo -> l <= pick lo hi) /\ (forall u, In u hi -> pick lo hi <= u).
Proof.
  destruct lo as [ | l ls].
  - split.
    + intros z IN. contradiction.
    + destruct hi as [ | u us]; [now simpl | ]. unfold pick. clear ORDER.
      induction us as [ | u' us IH]; intros z IN.
      * destruct IN as [<- | IN]; [reflexivity | contradiction].
      * simpl in IN |- *. destruct IN as [<- | [<- | IN]].
        { eapply Z.le_trans; [apply Z.le_min_r | ]. apply IH. now left. }
        { apply Z.le_min_l. }
        { eapply Z.le_trans; [apply Z.le_min_r | ]. apply IH. now right. }
  - unfold pick. induction ls as [ | l' ls IH].
    + simpl. split.
      * intros z [<- | IN]; [reflexivity | contradiction].
      * apply ORDER. now left.
    + assert (ORDER' : forall z, In z (l :: ls) -> forall u, In u hi -> z <= u).
      { intros z IN. apply ORDER. simpl in *. tauto. }
      obtain (LOW & HIGH) with ORDER' by IH. simpl. split.
      * intros z IN. destruct IN as [<- | [<- | IN]].
        { eapply Z.le_trans; [ | apply Z.le_max_r]. apply LOW. now left. }
        { apply Z.le_max_l. }
        { eapply Z.le_trans; [ | apply Z.le_max_r]. apply LOW. now right. }
      * intros u IN. apply Z.max_lub; [ | now apply HIGH]. apply ORDER; [ | exact IN]. right. now left.
Qed.

Definition shift (z : Z) : nat -> list Z -> list Z :=
  fix go (i : nat) (vs : list Z) {struct vs} : list Z :=
    match vs, i with
    | [], _ => []
    | v :: vs', O => (v + z) :: vs'
    | v :: vs', S i' => v :: go i' vs'
    end.

Lemma shift_length (z : Z) (i : nat) (vs : list Z)
  : length (shift z i vs) = length vs.
Proof.
  revert i. induction vs as [ | v vs IH]; intros [ | i]; simpl; try reflexivity.
  now rewrite IH.
Qed.

Lemma dot_shift (z : Z) (i : nat) (vs : list Z) (xs : list Z)
  (LEN : length xs = length vs)
  : dot xs (shift z i vs) = dot xs vs + nth i xs 0 * z.
Proof.
  revert i xs LEN. induction vs as [ | v vs IH]; intros [ | i] [ | x xs] LEN; try discriminate; simpl; try ring.
  rewrite IH by now injection LEN. ring.
Qed.

Definition lower (i : nat) (rs : list derived) (vs : list Z) : list Z :=
  map (fun a => value vs a.(inequality)) (filter (fun a => pivot i a <? 0) rs).

Definition upper (i : nat) (rs : list derived) (vs : list Z) : list Z :=
  map (fun a => - value vs a.(inequality)) (filter (fun a => 0 <? pivot i a) rs).

Definition restore (i : nat) (rs : list derived) (vs : list Z) : list Z :=
  shift (pick (lower i rs vs) (upper i rs vs)) i vs.

Definition solves (vs : list Z) (rs : list derived) : Prop :=
  forall a, In a rs -> holds vs a.(inequality).

Lemma lower_spec (i : nat) (rs : list derived) (vs : list Z) (z : Z)
  : In z (lower i rs vs) <-> (exists a, In a rs /\ pivot i a < 0 /\ z = value vs a.(inequality)).
Proof.
  unfold lower. rewrite in_map_iff. split.
  - intros (a & <- & IN). rewrite filter_In, Z.ltb_lt in IN. exists a. tauto.
  - intros (a & IN & LT & ->). exists a. rewrite filter_In, Z.ltb_lt. tauto.
Qed.

Lemma upper_spec (i : nat) (rs : list derived) (vs : list Z) (z : Z)
  : In z (upper i rs vs) <-> (exists a, In a rs /\ 0 < pivot i a /\ z = - value vs a.(inequality)).
Proof.
  unfold upper. rewrite in_map_iff. split.
  - intros (a & <- & IN). rewrite filter_In, Z.ltb_lt in IN. exists a. tauto.
  - intros (a & IN & LT & ->). exists a. rewrite filter_In, Z.ltb_lt. tauto.
Qed.

Lemma restore_solves (i : nat) (is : list nat) (rs : list derived) (vs : list Z)
  (VALID : active (length vs) is rs)
  (SOL : solves vs (eliminate i rs))
  : solves (restore i rs vs) rs.
Proof.
  assert (ORDER : forall z, In z (lower i rs vs) -> forall z', In z' (upper i rs vs) -> z <= z').
  { intros z LO z' UP. rewrite lower_spec in LO. rewrite upper_spec in UP.
    destruct LO as (l & L & LO & ->). destruct UP as (u & U & UP & ->).
    obtain (a & HIT & _ & _ & _ & _ & SUM) with VALID U UP L LO by active_cancel.
    assert (IN : In a (eliminate i rs)).
    { rewrite eliminate_in. right. now exists u, l. }
    obtain SAT with IN by SOL. rewrite holds_iff, SUM in SAT. lia.
  }
  obtain (LOW & HIGH) with ORDER by pick_spec. destruct VALID as [WIDTH DIFF SUPPORT].
  intros a IN. obtain DIFFERENCE with IN by DIFF. pose proof (pivot_unit i a DIFFERENCE) as UNIT.
  unfold restore. rewrite holds_iff. unfold value at 1. rewrite dot_shift by now apply WIDTH.
  fold (pivot i a). destruct (Z.lt_trichotomy (pivot i a) 0) as [LT | [EQ | GT]].
  - assert (LO : In (value vs a.(inequality)) (lower i rs vs)).
    { rewrite lower_spec. now exists a. }
    obtain LE with LO by LOW. unfold value in LE. replace (pivot i a) with (-1) by lia. lia.
  - assert (IN' : In a (eliminate i rs)) by now rewrite eliminate_in; left.
    obtain SAT with IN' by SOL. unfold holds in SAT. rewrite EQ. lia.
  - assert (UP : In (- value vs a.(inequality)) (upper i rs vs)).
    { rewrite upper_spec. now exists a. }
    obtain LE with UP by HIGH. unfold value in LE. replace (pivot i a) with 1 by lia. lia.
Qed.

Definition reconstruct (n : nat) : list nat -> list derived -> list Z :=
  fix go (is : list nat) (rs : list derived) {struct is} : list Z :=
    match is with
    | [] => repeat 0 n
    | i :: is' => restore i rs (go is' (eliminate i rs))
    end.

Lemma reconstruct_length (n : nat) (is : list nat) (rs : list derived)
  : length (reconstruct n is rs) = n.
Proof.
  revert rs. induction is as [ | i is IH]; intros rs; simpl.
  - apply repeat_length.
  - unfold restore. rewrite shift_length. apply IH.
Qed.

Lemma zero_coeff (xs : list Z)
  (ZERO : forall i, nth i xs 0 = 0)
  : xs = repeat 0 (length xs).
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ]. simpl. f_equal.
  - exact (ZERO O).
  - apply IH. intros i. exact (ZERO (S i)).
Qed.

Lemma constant_holds (vs : list Z) (a : derived)
  (ZERO : forall i, pivot i a = 0)
  (OPEN : closing a = false)
  : holds vs a.(inequality).
Proof.
  unfold closing, closes in OPEN. unfold holds, pivot in *.
  rewrite zero_coeff with (ZERO := ZERO) in OPEN |- *. rewrite dot_zero.
  assert (ALL : forall n, forallb (Z.eqb 0) (repeat 0 n) = true).
  { intros n. induction n as [ | n IH]; simpl; [reflexivity | exact IH]. }
  rewrite ALL, andb_true_r, Z.ltb_ge in OPEN. exact OPEN.
Qed.

Theorem reconstruct_solves (n : nat) (is : list nat) (rs : list derived)
  (VALID : active n is rs)
  (OPEN : eliminate_all is rs = None)
  : solves (reconstruct n is rs) rs.
Proof.
  revert rs VALID OPEN. induction is as [ | i is IH]; intros rs VALID OPEN; simpl in OPEN; destruct (find closing rs) as [a | ] eqn: FIND; try discriminate.
  - destruct VALID as [WIDTH DIFF SUPPORT]. intros a IN. apply constant_holds.
    + intros i. apply SUPPORT; [exact IN | easy].
    + exact (find_none closing rs FIND a IN).
  - simpl. eapply restore_solves with (is := i :: is).
    + now rewrite reconstruct_length.
    + apply IH; [now apply eliminate_active | exact OPEN].
Qed.

Definition solution (n : nat) (rs : list row) : list Z :=
  reconstruct n (seq O n) (activate rs).

Theorem leaf_search_complete (n : nat) (rs : list row)
  (WIDTH : forall r, In r rs -> length r.(coeff) = n)
  (DIFF : differences rs)
  (OPEN : leaf_search n rs = None)
  : Forall (holds (solution n rs)) rs.
Proof.
  unfold leaf_search in OPEN. destruct (eliminate_all _ _) as [a | ] eqn: RESULT; [discriminate | ].
  obtain VALID with WIDTH DIFF by activate_active. obtain SOL with VALID RESULT by reconstruct_solves.
  rewrite Forall_forall. intros r IN. obtain (i & LOOKUP) with IN by In_nth_error.
  assert (IN' : In (normalize (initial (i, r))) (activate rs)).
  { unfold activate. apply in_map with (f := fun e => normalize (initial e)). now rewrite in_combine_seq. }
  exact (normalize_strengthens _ _ (SOL _ IN')).
Qed.

Corollary lin_width (m : Z) (m' : Z) (r : row) (r' : row) (r'' : row)
  (LIN : lin m m' r r' = Some r'')
  : length r''.(coeff) = length r.(coeff).
Proof.
  unfold lin in LIN. destruct (Nat.eqb _ _) eqn: LEN; inv LIN. rewrite Nat.eqb_eq in LEN. now apply weighted_length.
Qed.

Lemma linearize_width (xs : list ivar) (t : expr) (r : row)
  (READ : linearize xs t = Some r)
  : length r.(coeff) = length xs.
Proof.
  revert r READ. induction t as [m | x | t IH t' IH' | t IH t' IH' | t IH t' IH']; intros r READ; cbn [linearize] in *.
  - inv READ. apply repeat_length.
  - destruct (list_index x xs); inv READ. unfold variable, basis. simpl. now rewrite length_map, length_seq.
  - destruct (linearize xs t) as [r' | ], (linearize xs t') as [r'' | ]; try discriminate.
    change (lin 1 1 r' r'' = Some r) in READ. rewrite lin_width with (LIN := READ). now apply IH.
  - destruct (linearize xs t) as [r' | ], (linearize xs t') as [r'' | ]; try discriminate.
    change (lin 1 (-1) r' r'' = Some r) in READ. rewrite lin_width with (LIN := READ). now apply IH.
  - destruct (closed t) as [m | ].
    + destruct (linearize xs t'); inv READ. cbn [scale coeff]. rewrite length_map. now apply IH'.
    + destruct (closed t'); [ | discriminate]. destruct (linearize xs t); inv READ. cbn [scale coeff]. rewrite length_map. now apply IH.
Qed.

Lemma split_atom_width (sign : bool) (op : comparison) (r : row) (rs : list row) (r' : row)
  (IN : In rs (split_atom sign op r))
  (IN' : In r' rs)
  : length r'.(coeff) = length r.(coeff).
Proof.
  destruct sign, op; simpl in IN; repeat destruct IN as [<- | IN]; try contradiction;
    simpl in IN'; repeat destruct IN' as [<- | IN']; try contradiction; try reflexivity; apply length_map.
Qed.

Lemma decompose_width (xs : list ivar) (sign : bool) (p : formula) (bs : branches)
  (READ : decompose xs sign p = Some bs)
  : forall rs, In rs bs -> forall r, In r rs -> length r.(coeff) = length xs.
Proof.
  revert sign bs READ. induction p as [op t t' | | p IH | p IH p' IH']; intros sign bs READ rs IN a IN'; cbn [decompose] in *.
  - destruct (linearize xs t) as [r | ] eqn: LEFT; [ | discriminate].
    destruct (linearize xs t') as [r' | ]; [ | discriminate].
    change (fmap (split_atom sign op) (lin 1 (-1) r r') = Some bs) in READ.
    destruct (lin 1 (-1) r r') as [r'' | ] eqn: LIN; inv READ.
    rewrite split_atom_width with (IN := IN) (IN' := IN'), lin_width with (LIN := LIN). now apply linearize_width with (t := t).
  - destruct sign; inv READ; [contradiction | ]. destruct IN as [<- | IN]; contradiction.
  - eapply IH; [exact READ | exact IN | exact IN'].
  - destruct sign.
    + destruct (decompose xs false p) as [bs' | ] eqn: A; [ | discriminate].
      destruct (decompose xs true p') as [bs'' | ] eqn: B; inv READ.
      rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * eapply IH; [exact A | exact IN | exact IN'].
      * eapply IH'; [exact B | exact IN | exact IN'].
    + destruct (decompose xs true p) as [bs' | ] eqn: A; [ | discriminate].
      destruct (decompose xs false p') as [bs'' | ] eqn: B; inv READ.
      unfold product in IN. rewrite in_flat_map in IN. destruct IN as (rs' & LEFT & IN).
      rewrite in_map_iff in IN. destruct IN as (rs'' & <- & RIGHT). rewrite in_app_iff in IN'. destruct IN' as [IN | IN].
      * eapply IH; [exact A | exact LEFT | exact IN].
      * eapply IH'; [exact B | exact RIGHT | exact IN].
Qed.

Lemma prepare_width (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  : forall rs, In rs bs -> forall r, In r rs -> length r.(coeff) = length (columns p).
Proof.
  unfold prepare in READ. destruct (decompose (columns p) false p) as [bs' | ] eqn: DECOMP; inv READ.
  intros rs IN r IN'. rewrite in_map_iff in IN. destruct IN as (rs' & <- & IN).
  rewrite in_app_iff in IN'. destruct IN' as [LEFT | RIGHT].
  - eapply decompose_width; [exact DECOMP | exact IN | exact LEFT].
  - destruct natural; [ | contradiction]. unfold lower_bounds in RIGHT.
    rewrite in_map_iff in RIGHT. destruct RIGHT as (i & <- & _). cbn [coeff scale variable]. unfold basis.
    now rewrite !length_map, length_seq.
Qed.

Definition assignment (xs : list ivar) (vs : list Z) (x : ivar) : Z :=
  maybe 0 (fun i => nth i vs 0) (list_index x xs).

Lemma assignment_columns (p : formula) (vs : list Z)
  (WIDTH : length vs = length (columns p))
  : map (assignment (columns p) vs) (columns p) = vs.
Proof.
  apply nth_error_ext. intros i. rewrite nth_error_map. destruct (nth_error (columns p) i) as [x | ] eqn: INDEX.
  - assert (NODUP : NoDup (columns p)) by apply NoDup_nodup.
    obtain LOOKUP with NODUP INDEX by list_index_of_nth_error. obtain LT with LOOKUP by list_index_bound.
    change (Some (assignment (columns p) vs x) = nth_error vs i). unfold assignment. rewrite LOOKUP. symmetry. apply nth_error_nth'. now rewrite WIDTH.
  - symmetry. rewrite nth_error_None in INDEX. simpl. now rewrite nth_error_None, WIDTH.
Qed.

Lemma lower_bounds_spec (vs : list Z)
  : Forall (holds vs) (lower_bounds (length vs)) <-> Forall (Z.le 0) vs.
Proof.
  unfold lower_bounds. rewrite !Forall_forall. split.
  - intros SAT v IN. obtain (i & INDEX) with IN by In_nth_error.
    assert (IN' : In (scale (-1) (variable (length vs) i)) (map (fun i => scale (-1) (variable (length vs) i)) (seq O (length vs)))).
    { apply in_map with (f := fun i => scale (-1) (variable (length vs) i)).
      rewrite in_seq. split; [lia | ]. cbn [Nat.add]. rewrite <- nth_error_Some. congruence.
    }
    obtain NONNEG with IN' by SAT. rewrite holds_iff, scale_value in NONNEG.
    unfold value, variable in NONNEG. cbn [bound coeff] in NONNEG. rewrite dot_basis with (LOOKUP := INDEX) in NONNEG. lia.
  - intros SAT r IN. rewrite in_map_iff in IN. destruct IN as (i & <- & IN).
    rewrite in_seq in IN. destruct IN as (_ & LT). pose proof (nth_error_nth' vs (n := i) 0 LT) as INDEX.
    assert (IN : In (nth i vs 0) vs) by now apply nth_error_In with (n := i).
    obtain NONNEG with IN by SAT. rewrite holds_iff, scale_value. unfold value, variable. cbn [bound coeff].
    rewrite dot_basis with (LOOKUP := INDEX). lia.
Qed.

Definition admissible (natural : bool) (rho : ivar -> Z) : Prop :=
  natural = true -> forall x : ivar, 0 <= rho x.

Lemma assignment_admissible (natural : bool) (xs : list ivar) (vs : list Z)
  (NONNEG : natural = true -> Forall (Z.le 0) vs)
  : admissible natural (assignment xs vs).
Proof.
  intros NAT x. obtain ALL with NAT by NONNEG. rewrite Forall_forall in ALL.
  unfold assignment. destruct (list_index x xs) as [i | ]; [ | reflexivity]. simpl.
  destruct (Nat.lt_ge_cases i (length vs)) as [LT | GE].
  - apply ALL. now apply nth_In.
  - rewrite nth_overflow by exact GE. reflexivity.
Qed.

Lemma prepare_refutes (natural : bool) (p : formula) (bs : branches) (rs : list row) (vs : list Z)
  (READ : prepare natural p = Some bs)
  (WIDTH : length vs = length (columns p))
  (IN : In rs bs)
  (SAT : Forall (holds vs) rs)
  : (natural = true -> Forall (Z.le 0) vs) /\ ~ interpret (assignment (columns p) vs) p.
Proof.
  unfold prepare in READ. destruct (decompose (columns p) false p) as [bs' | ] eqn: DECOMP; inv READ.
  rewrite in_map_iff in IN. destruct IN as (rs' & <- & IN). rewrite Forall_app in SAT. destruct SAT as (SAT & EXTRA).
  split.
  - intros ->. rewrite <- lower_bounds_spec. now rewrite WIDTH.
  - change (signed false (interpret (assignment (columns p) vs) p)).
    rewrite <- decompose_spec with (READ := DECOMP), assignment_columns by exact WIDTH. now exists rs'.
Qed.

Definition compareb (op : comparison) : Z -> Z -> bool :=
  match op with Equal => Z.eqb | Less => Z.ltb | LessEqual => Z.leb end.

Definition evalb (rho : ivar -> Z) : formula -> bool :=
  fix go (p : formula) : bool :=
    match p with
    | Atom op t t' => compareb op (eval rho t) (eval rho t')
    | Bottom => false
    | Not p => negb (go p)
    | Imp p p' => negb (go p) || go p'
    end.

Lemma evalb_spec (rho : ivar -> Z) (p : formula)
  : evalb rho p = true <-> interpret rho p.
Proof.
  induction p as [op t t' | | p IH | p IH p' IH']; cbn [evalb interpret].
  - destruct op; simpl; [apply Z.eqb_eq | apply Z.ltb_lt | apply Z.leb_le].
  - easy.
  - rewrite negb_true_iff, <- not_true_iff_false, IH. reflexivity.
  - rewrite orb_true_iff, negb_true_iff, <- not_true_iff_false, IH, IH'. pose proof (interpret_decidable rho p) as DEC. tauto.
Qed.

(** Every candidate is checked against the original formula. For general
    linear constraints, the fast elimination may lose residue information. *)
Definition refutes (natural : bool) (p : formula) (vs : list Z) : bool :=
  (Nat.eqb (length vs) (length (columns p)) && (negb natural || forallb (Z.leb 0) vs) && negb (evalb (assignment (columns p) vs) p))%bool.

Lemma refutes_spec (natural : bool) (p : formula) (vs : list Z)
  : refutes natural p vs = true <-> (length vs = length (columns p) /\ (natural = true -> Forall (Z.le 0) vs) /\ ~ interpret (assignment (columns p) vs) p).
Proof.
  unfold refutes. rewrite !andb_true_iff, Nat.eqb_eq, negb_true_iff, <- not_true_iff_false, evalb_spec.
  assert (NONNEG : forallb (Z.leb 0) vs = true <-> Forall (Z.le 0) vs).
  { rewrite forallb_forall, Forall_forall. split.
    - intros ALL v IN. rewrite <- Z.leb_le. now apply ALL.
    - intros ALL v IN. rewrite Z.leb_le. now apply ALL.
  }
  rewrite orb_true_iff, NONNEG. destruct natural; simpl; intuition discriminate.
Qed.

Definition unsolved (n : nat) (rs : list row) : bool :=
  maybe true (fun _ => false) (leaf_search n rs).

Definition counterexample (natural : bool) (p : formula) : option (list Z) := do
  let n := length (columns p);
  'bs <- prepare natural p;
  'rs <- find (unsolved n) bs;
  let vs := solution n rs;
  if refutes natural p vs then ret vs else None.

Theorem counterexample_valid (natural : bool) (p : formula) (vs : list Z)
  (FOUND : counterexample natural p = Some vs)
  : admissible natural (assignment (columns p) vs) /\ ~ interpret (assignment (columns p) vs) p.
Proof.
  unfold counterexample in FOUND. destruct (prepare natural p) as [bs | ]; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in FOUND. destruct (find _ _) as [rs | ]; [ | discriminate].
  cbn [bind B.option_isMonad B.maybe] in FOUND. destruct (refutes _ _ _) eqn: REFUTE; inv FOUND.
  rewrite refutes_spec in REFUTE. destruct REFUTE as (_ & NONNEG & NEG).
  split; [now apply assignment_admissible | exact NEG].
Qed.

Lemma branches_checked (n : nat) (bs : branches)
  (WIDTH : forall rs, In rs bs -> forall r, In r rs -> length r.(coeff) = n)
  (CLOSED : find (unsolved n) bs = None)
  : exists c, traverse (leaf_search n) bs = Some c /\ check_branches n bs c = true.
Proof.
  induction bs as [ | rs bs IH]; [now exists [] | ]. cbn [find] in CLOSED.
  destruct (unsolved n rs) eqn: DONE; [discriminate | ].
  assert (WIDTH' : forall rs, In rs bs -> forall r, In r rs -> length r.(coeff) = n).
  { intros rs' IN. apply WIDTH. now right. }
  obtain (c & RUN & CHECK) with WIDTH' CLOSED by IH.
  unfold unsolved in DONE. destruct (leaf_search n rs) as [steps | ] eqn: FOUND; [ | discriminate].
  exists (steps :: c). split.
  - cbn [traverse]. rewrite FOUND, RUN. reflexivity.
  - cbn [check_branches]. rewrite CHECK, andb_true_r. apply leaf_search_checked; [ | exact FOUND].
    apply WIDTH. now left.
Qed.

Theorem search_or_counterexample (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  (DIFF : forall rs, In rs bs -> differences rs)
  : (exists c, search natural p = Some c) \/ exists vs, counterexample natural p = Some vs.
Proof.
  pose proof (prepare_width natural p bs READ) as WIDTH. set (n := length (columns p)) in *.
  destruct (find (unsolved n) bs) as [rs | ] eqn: OPEN.
  - right. obtain (IN & FAIL) with OPEN by find_some. unfold unsolved in FAIL.
    destruct (leaf_search n rs) as [steps | ] eqn: RUN; [discriminate | ].
    pose proof (leaf_search_complete n rs (WIDTH rs IN) (DIFF rs IN) RUN) as SAT.
    assert (LEN : length (solution n rs) = n) by apply reconstruct_length.
    obtain REFUTE with READ LEN IN SAT by prepare_refutes.
    assert (CHECK : refutes natural p (solution n rs) = true) by now rewrite refutes_spec.
    exists (solution n rs). unfold counterexample. rewrite READ. cbn [bind B.option_isMonad B.maybe].
    fold n. rewrite OPEN. cbn [bind B.option_isMonad B.maybe]. now rewrite CHECK.
  - left. obtain (c & RUN & CHECK) with WIDTH OPEN by branches_checked. exists c.
    unfold search. rewrite READ. cbn [bind B.option_isMonad B.maybe]. fold n. rewrite RUN.
    cbn [bind B.option_isMonad B.maybe]. now rewrite CHECK.
Qed.

Definition valid (natural : bool) (p : formula) : Prop :=
  forall rho : ivar -> Z, admissible natural rho -> interpret rho p.

Theorem search_complete (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  (DIFF : forall rs, In rs bs -> differences rs)
  (VALID : valid natural p)
  : exists c, search natural p = Some c.
Proof.
  obtain [FOUND | (vs & FOUND)] with READ DIFF by search_or_counterexample; [exact FOUND | ].
  obtain (DOMAIN & NEG) with FOUND by counterexample_valid. exfalso. apply NEG. now apply VALID.
Qed.

Definition inconsistent (n : nat) (rs : list row) : Prop :=
  forall vs, length vs = n -> Forall (holds vs) rs -> False.

Theorem prepare_valid (natural : bool) (p : formula) (bs : branches)
  (DEFINED : prepare natural p = Some bs)
  (UNSAT : forall rs, In rs bs -> inconsistent (length (columns p)) rs)
  : valid natural p.
Proof.
  intros rho DOMAIN. destruct (interpret_decidable rho p) as [SAT | NEG]; [exact SAT | exfalso].
  unfold prepare in DEFINED. destruct (decompose (columns p) false p) as [bs' | ] eqn: READ; inv DEFINED.
  change (signed false (interpret rho p)) in NEG. rewrite <- decompose_spec with (READ := READ) in NEG.
  destruct NEG as [rs IN SAT]. set (extra := if natural then lower_bounds (length (columns p)) else []) in *.
  assert (IN' : In (rs ++ extra) (map (fun rs => rs ++ extra) bs')) by now apply in_map with (f := fun rs => rs ++ extra).
  assert (INIT : Forall (holds (map rho (columns p))) (rs ++ extra)).
  { rewrite Forall_app. split; [exact SAT | ]. unfold extra. destruct natural; [ | econs].
    rewrite <- length_map with (f := rho), lower_bounds_spec, Forall_forall.
    intros v INDEX. rewrite in_map_iff in INDEX. destruct INDEX as (x & <- & _). now apply DOMAIN.
  }
  eapply UNSAT; [exact IN' | apply length_map | exact INIT].
Qed.

Theorem check_leaf_inconsistent (n : nat) (rs : list row) (steps : list step)
  (CHECK : check_leaf n rs steps = true)
  : inconsistent n rs.
Proof.
  intros vs LEN INIT. unfold check_leaf in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as (_ & RUN).
  eapply check_steps_ind; [ | | | exact INIT | exact RUN].
  - intros m m' r r' r'' FIRST SECOND LIN. eapply lin_holds; [ | | exact FIRST | exact SECOND | exact LIN]; lia.
  - intros d r r' FIRST ROUND. eapply round_holds; [exact FIRST | exact ROUND].
  - intros r FIRST CLOSE. eapply closes_false; [exact FIRST | exact CLOSE].
Qed.

Theorem check_sound (natural : bool) (p : formula) (c : certificate)
  (CHECK : check natural p c = true)
  : valid natural p.
Proof.
  unfold check in CHECK. destruct (prepare natural p) as [bs | ] eqn: READ; [ | discriminate].
  eapply prepare_valid; [exact READ | ]. intros rs IN. obtain (steps & ACCEPT) with CHECK IN by checked_leaf.
  now apply check_leaf_inconsistent with (steps := steps).
Qed.

Corollary check_valid (p : formula) (c : certificate)
  (CHECK : check false p c = true)
  : forall rho : ivar -> Z, interpret rho p.
Proof.
  intros rho. eapply check_sound; [exact CHECK | ]. intros FALSE. discriminate.
Qed.

Theorem search_iff_valid (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  (DIFF : forall rs, In rs bs -> differences rs)
  : (exists c, search natural p = Some c) <-> valid natural p.
Proof.
  split.
  - intros (c & FOUND). apply check_sound with (c := c). now apply search_checked.
  - now apply search_complete with (bs := bs).
Qed.

(** Complete elimination is an explicit fallback. A node eliminates the
    first column. Its children start with fresh stores of one fewer column,
    in lexicographic order of the residues of the remaining variables. *)
Module Residue.

Definition width (n : nat) (rs : list row) : Prop :=
  forall r, In r rs -> length r.(coeff) = n.

Definition normalized : list row -> list row :=
  map (fun r => (normalize (initial (O, r))).(inequality)).

Definition head (r : row) : Z :=
  hd 0 r.(coeff).

Definition factor (r : row) : Z :=
  Z.max 1 (Z.abs (head r)).

Definition modulus : list row -> Z :=
  fold_right (fun r => Z.lcm (factor r)) 1.

Definition period (a : Z) (b : Z) : Z :=
  a / Z.gcd a (Z.abs b).

Definition column_modulus (rs : list row) (j : nat) : Z :=
  fold_right (fun r => Z.lcm (period (factor r) (nth j (tl r.(coeff)) 0))) 1 rs.

Definition accumulate_periods (a : Z) : list Z -> list Z -> list Z :=
  fix go (bs : list Z) (ds : list Z) {struct ds} : list Z :=
    match ds, bs with
    | [], _ => []
    | d :: ds', [] => Z.lcm (period a 0) d :: go [] ds'
    | d :: ds', b :: bs' => Z.lcm (period a b) d :: go bs' ds'
    end.

Definition column_moduli (n : nat) : list row -> list Z :=
  fold_right (fun r => accumulate_periods (factor r) (tl r.(coeff))) (repeat 1 n).

Definition uniform_policy (n : nat) (rs : list row) : list Z :=
  repeat (modulus rs) n.

Variant valid_moduli (n : nat) (rs : list row) (ds : list Z) : Prop :=
  | valid_moduli_intro
      (LENGTH : length ds = n)
      (POS : Forall (Z.lt 0) ds)
      (DIVIDES : forall r : row, In r rs -> Forall2 (fun d => fun b => (factor r | b * d)) ds (tl r.(coeff)))
      : valid_moduli n rs ds.

Corollary _lcm_positive (a : Z) (b : Z)
  (POS : 0 < a)
  (POS' : 0 < b)
  : 0 < Z.lcm a b.
Proof.
  pose proof (Z.lcm_nonneg a b) as LE. pose proof (Z.lcm_eq_0 a b) as ZERO. lia.
Qed.

Lemma modulus_positive (rs : list row)
  : 0 < modulus rs.
Proof.
  induction rs as [ | r rs IH]; [reflexivity | ].
  change (0 < Z.lcm (factor r) (modulus rs)).
  apply _lcm_positive; [ | exact IH]. unfold factor. lia.
Qed.

Lemma modulus_divides (rs : list row) (r : row)
  (IN : In r rs)
  : (factor r | modulus rs).
Proof.
  induction rs as [ | r' rs IH]; [contradiction | ].
  change (factor r | Z.lcm (factor r') (modulus rs)).
  destruct IN as [<- | IN]; [apply Z.divide_lcm_l | ].
  apply Z.divide_trans with (m := modulus rs); [now apply IH | apply Z.divide_lcm_r].
Qed.

Lemma normalized_width (n : nat) (rs : list row)
  (WIDTH : width n rs)
  : width n (normalized rs).
Proof.
  intros a IN. unfold normalized in IN. rewrite in_map_iff in IN. destruct IN as (r & <- & IN).
  rewrite normalize_width. now apply WIDTH.
Qed.

Corollary tail_length (n : nat) (r : row)
  (WIDTH : length r.(coeff) = S n)
  : length (tl r.(coeff)) = n.
Proof.
  destruct r as [[ | a xs] b]; [discriminate | ]. simpl in *. now injection WIDTH.
Qed.

Lemma factor_spec (r : row)
  : 0 < factor r /\ (factor r | head r) /\ -1 <= head r / factor r <= 1.
Proof.
  unfold factor. destruct (Z.lt_trichotomy (head r) 0) as [NEG | [ZERO | POS]].
  - rewrite Z.abs_neq by lia. rewrite Z.max_r by lia.
    assert (EQ : head r / - head r = -1).
    { replace (head r) with (-1 * - head r) at 1 by ring. apply Z.div_mul. lia. }
    rewrite EQ.
    splits; try lia. exists (-1). ring.
  - rewrite ZERO. splits; try reflexivity; [apply Z.divide_0_r | | ]; now compute.
  - rewrite Z.abs_eq by lia. rewrite Z.max_r by lia. rewrite Z.div_same by lia.
    splits; [lia | apply Z.divide_refl | lia | lia].
Qed.

Lemma period_positive (a : Z) (b : Z)
  (POS : 0 < a)
  : 0 < period a b.
Proof.
  unfold period. rewrite Z.gcd_abs_r. apply Z.div_str_pos. split.
  - pose proof (Z.gcd_nonneg a b) as LE. pose proof (Z.gcd_eq_0_l a b) as ZERO. lia.
  - apply Z.divide_pos_le; [exact POS | apply Z.gcd_divide_l].
Qed.

(** A step of size t in a tail variable with coefficient b preserves
    divisibility by the leading factor a precisely at multiples of
    this period. No sign restriction on b or t is needed. *)
Theorem period_spec (a : Z) (b : Z) (t : Z)
  (POS : 0 < a)
  : (period a b | t) <-> (a | b * t).
Proof.
  unfold period. rewrite Z.gcd_abs_r. pose proof (Z.gcd_eq_0_l a b) as ZERO.
  set (g := Z.gcd a b) in *. assert (NZ : g ≠ 0) by lia.
  assert (FIRST : a = g * (a / g)).
  { rewrite Z.div_exact, Z.mod_divide by exact NZ. apply Z.gcd_divide_l. }
  assert (SECOND : b = g * (b / g)).
  { rewrite Z.div_exact, Z.mod_divide by exact NZ. apply Z.gcd_divide_r. }
  rewrite FIRST at 2. rewrite SECOND. rewrite <- Z.mul_assoc, Z.mul_divide_cancel_l by exact NZ.
  split; [apply Z.divide_mul_r | ]. intros DIV. apply Z.gauss with (m := b / g); [exact DIV | ].
  now apply Z.gcd_div_gcd.
Qed.

Corollary period_divides (a : Z) (b : Z)
  (POS : 0 < a)
  : (period a b | a).
Proof.
  now rewrite period_spec by exact POS; apply Z.divide_mul_r; apply Z.divide_refl.
Qed.

Lemma period_one (a : Z) (b : Z)
  (POS : 0 < a)
  (DIV : (a | b))
  : period a b = 1.
Proof.
  pose proof (period_positive a b POS) as LT. apply Z.divide_1_r_nonneg; [lia | ].
  now rewrite period_spec, Z.mul_1_r.
Qed.

Corollary period_zero (a : Z)
  (POS : 0 < a)
  : period a 0 = 1.
Proof.
  apply period_one; [exact POS | apply Z.divide_0_r].
Qed.

Corollary period_zero_head (r : row) (b : Z)
  (ZERO : head r = 0)
  : period (factor r) b = 1.
Proof.
  unfold factor. rewrite ZERO. apply period_one; [reflexivity | apply Z.divide_1_l].
Qed.

Lemma column_modulus_positive (rs : list row) (j : nat)
  : 0 < column_modulus rs j.
Proof.
  induction rs as [ | r rs IH]; [reflexivity | ].
  change (0 < Z.lcm (period (factor r) (nth j (tl r.(coeff)) 0)) (column_modulus rs j)).
  pose proof (factor_spec r) as (POS & _).
  apply _lcm_positive; [ | exact IH]. now apply period_positive.
Qed.

Theorem column_modulus_spec (rs : list row) (j : nat) (t : Z)
  : (column_modulus rs j | t) <-> (forall r, In r rs -> (factor r | nth j (tl r.(coeff)) 0 * t)).
Proof.
  induction rs as [ | r rs IH].
  - split.
    + intros _ r IN. contradiction.
    + intros _. apply Z.divide_1_l.
  - change ((Z.lcm (period (factor r) (nth j (tl r.(coeff)) 0)) (column_modulus rs j) | t) <-> (forall a, In a (r :: rs) -> (factor a | nth j (tl a.(coeff)) 0 * t))).
    pose proof (factor_spec r) as (POS & _).
    split.
    + intros DIV r' [<- | IN].
      * rewrite <- period_spec by exact POS. eapply Z.divide_trans; [apply Z.divide_lcm_l | exact DIV].
      * assert (REST : (column_modulus rs j | t)).
        { eapply Z.divide_trans; [apply Z.divide_lcm_r | exact DIV]. }
        rewrite IH in REST. now apply REST.
    + intros ALL. apply Z.lcm_least.
      * rewrite period_spec by exact POS. apply ALL. now left.
      * rewrite IH. intros r' IN. apply ALL. now right.
Qed.

Corollary column_modulus_divides (rs : list row) (j : nat)
  : (column_modulus rs j | modulus rs).
Proof.
  rewrite column_modulus_spec. intros r IN. apply Z.divide_mul_r. now apply modulus_divides.
Qed.

Corollary accumulate_periods_length (a : Z) (bs : list Z) (ds : list Z)
  : length (accumulate_periods a bs ds) = length ds.
Proof.
  revert bs. induction ds as [ | d ds IH]; intros [ | b bs]; simpl; auto.
Qed.

Lemma accumulate_periods_nth (a : Z) (bs : list Z) (ds : list Z) (j : nat)
  (INDEX : (j < length ds)%nat)
  : nth j (accumulate_periods a bs ds) 1 = Z.lcm (period a (nth j bs 0)) (nth j ds 1).
Proof.
  revert bs j INDEX. induction ds as [ | d ds IH]; intros [ | b bs] [ | j] INDEX; simpl in *; try lia; try reflexivity.
  - rewrite IH by lia. now destruct j.
  - apply IH. lia.
Qed.

Lemma column_moduli_length (n : nat) (rs : list row)
  : length (column_moduli n rs) = n.
Proof.
  induction rs as [ | r rs IH]; [apply repeat_length | ].
  cbn [column_moduli fold_right]. now rewrite accumulate_periods_length.
Qed.

Theorem column_moduli_nth (n : nat) (rs : list row) (j : nat)
  (INDEX : (j < n)%nat)
  : nth j (column_moduli n rs) 1 = column_modulus rs j.
Proof.
  induction rs as [ | r rs IH]; [apply nth_repeat | ].
  change (nth j (accumulate_periods (factor r) (tl r.(coeff)) (column_moduli n rs)) 1 = column_modulus (r :: rs) j).
  rewrite accumulate_periods_nth by now rewrite column_moduli_length. now rewrite IH.
Qed.

Lemma column_moduli_bound (n : nat) (rs : list row)
  : Forall (fun d => 0 < d <= modulus rs) (column_moduli n rs).
Proof.
  rewrite Forall_forall. intros d IN. pose proof (In_nth _ _ 1 IN) as INDEX.
  destruct INDEX as (j & INDEX & <-). rewrite column_moduli_length in INDEX. rewrite column_moduli_nth by exact INDEX.
  split; [apply column_modulus_positive | ]. apply Z.divide_pos_le; [apply modulus_positive | apply column_modulus_divides].
Qed.

Corollary column_moduli_positive (n : nat) (rs : list row)
  : Forall (Z.lt 0) (column_moduli n rs).
Proof.
  pose proof (column_moduli_bound n rs) as ALL. rewrite Forall_forall in ALL |- *.
  intros d IN. exact (proj1 (ALL d IN)).
Qed.

Lemma _scaled_divisibility (a : Z) (ds : list Z) (bs : list Z)
  (LEN : length ds = length bs)
  (DIV : forall j : nat, (j < length ds)%nat -> (a | nth j bs 0 * nth j ds 1))
  : Forall2 (fun d => fun b => (a | b * d)) ds bs.
Proof.
  revert bs LEN DIV. induction ds as [ | d ds IH]; intros [ | b bs] LEN DIV; try discriminate; econs.
  - exact (DIV O (Nat.lt_0_succ _)).
  - apply IH; [now injection LEN | ]. intros j LT. apply DIV with (j := S j). simpl. lia.
Qed.

Theorem column_moduli_valid (n : nat) (rs : list row)
  (WIDTH : width (S n) rs)
  : valid_moduli n rs (column_moduli n rs).
Proof.
  econs; [apply column_moduli_length | apply column_moduli_positive | ].
  intros r IN. apply _scaled_divisibility.
  - now rewrite column_moduli_length, tail_length with (WIDTH := WIDTH r IN).
  - intros j LT. rewrite column_moduli_length in LT. rewrite column_moduli_nth by exact LT.
    pose proof (Z.divide_refl (column_modulus rs j)) as DIV. rewrite column_modulus_spec in DIV. now apply DIV.
Qed.

Corollary _repeat_divides (a : Z) (d : Z) (bs : list Z)
  (DIV : (a | d))
  : Forall2 (fun d' => fun b => (a | b * d')) (repeat d (length bs)) bs.
Proof.
  induction bs as [ | b bs IH]; econs; [now apply Z.divide_mul_r | exact IH].
Qed.

Theorem uniform_policy_valid (n : nat) (rs : list row)
  (WIDTH : width (S n) rs)
  : valid_moduli n rs (uniform_policy n rs).
Proof.
  unfold uniform_policy. econs; [apply repeat_length | | ].
  - apply L.Forall_repeat. apply modulus_positive.
  - intros r IN. obtain LEN with IN by WIDTH. rewrite <- tail_length with (WIDTH := LEN).
    obtain DIV with IN by modulus_divides. now apply _repeat_divides.
Qed.

Definition scale_by (ds : list Z) (bs : list Z) : list Z :=
  map (fun '(d, b) => d * b) (combine ds bs).

Fixpoint residues_by (ds : list Z) {struct ds} : list (list Z) :=
  match ds with
  | [] => [[]]
  | d :: ds' =>
    let rems := residues_by ds' in
    flat_map (fun i => map (cons (Z.of_nat i)) rems) (seq O (Z.to_nat d))
  end.

Definition inflate_by (ds : list Z) (rem : list Z) (qs : list Z) : list Z :=
  weighted 1 1 rem (scale_by ds qs).

Definition residues (d : Z) : nat -> list (list Z) :=
  fix go (n : nat) : list (list Z) :=
    match n with
    | O => [[]]
    | S n' => flat_map (fun i => map (cons (Z.of_nat i)) (go n')) (seq O (Z.to_nat d))
    end.

Definition instantiate (d : Z) (rem : list Z) (r : row) : row :=
  mkRow (head r :: map (Z.mul d) (tl r.(coeff))) (r.(bound) - dot (tl r.(coeff)) rem).

Definition reduce (d : Z) (rem : list Z) (r : row) : row :=
  let r' := instantiate d rem r in maybe r' id (round (factor r) r').

Definition drop (r : row) : row :=
  mkRow (tl r.(coeff)) r.(bound).

Definition pair (r : row) (r' : row) : row :=
  mkRow (weighted 1 1 (tl r.(coeff)) (tl r'.(coeff))) (r.(bound) + r'.(bound)).

Definition project (rs : list row) : list row :=
  let pos := filter (fun r => head r =? 1) rs in
  let neg := filter (fun r => head r =? -1) rs in
  map drop (filter (fun r => head r =? 0) rs) ++ flat_map (fun r => map (pair r) neg) pos.

Definition child (d : Z) (rem : list Z) (rs : list row) : list row :=
  project (map (reduce d rem) rs).

Inductive tree : Set :=
  | Trace (steps : list step)
  | Residues (children : list tree).

Definition check_all {A : Type} {A' : Type} (f : A -> A' -> bool) : list A -> list A' -> bool :=
  fix go (xs : list A) (xs' : list A') {struct xs} : bool :=
    match xs, xs' with
    | [], [] => true
    | x :: ys, x' :: ys' => f x x' && go ys ys'
    | _, _ => false
    end.

Definition instantiate_by (ds : list Z) (rem : list Z) (r : row) : row :=
  mkRow (head r :: scale_by ds (tl r.(coeff))) (r.(bound) - dot (tl r.(coeff)) rem).

Definition reduce_by (ds : list Z) (rem : list Z) (r : row) : row :=
  let r' := instantiate_by ds rem r in maybe r' id (round (factor r) r').

Definition child_by (ds : list Z) (rem : list Z) (rs : list row) : list row :=
  project (map (reduce_by ds rem) rs).

Lemma project_in (rs : list row) (a : row)
  : In a (project rs) <-> ((exists r, In r rs /\ head r = 0 /\ a = drop r) \/ (exists r, exists r', In r rs /\ head r = 1 /\ In r' rs /\ head r' = -1 /\ a = pair r r')).
Proof.
  unfold project. rewrite in_app_iff, in_map_iff, in_flat_map. split.
  - intros [(r & <- & IN) | (r & IN & SUM)].
    + rewrite filter_In, Z.eqb_eq in IN. left. exists r. tauto.
    + rewrite in_map_iff in SUM. destruct SUM as (r' & <- & IN').
      rewrite filter_In, Z.eqb_eq in IN, IN'. right. exists r, r'. tauto.
  - intros [(r & IN & EQ & ->) | (r & r' & IN & EQ & IN' & EQ' & ->)].
    + left. exists r. rewrite filter_In, Z.eqb_eq. tauto.
    + right. exists r. rewrite filter_In, Z.eqb_eq, in_map_iff. split; [now split | ].
      exists r'. rewrite filter_In, Z.eqb_eq. tauto.
Qed.

Lemma residues_by_spec (ds : list Z) (rem : list Z)
  : In rem (residues_by ds) <-> Forall2 (fun d => fun z => 0 <= z < d) ds rem.
Proof.
  revert rem. induction ds as [ | d ds IH]; intros rem.
  - simpl. split.
    + intros [<- | IN]; [apply Forall2_nil | contradiction].
    + intros ALL. inv ALL. now left.
  - cbn [residues_by]. rewrite in_flat_map. split.
    + intros (i & RANGE & IN). rewrite in_seq in RANGE. rewrite in_map_iff in IN.
      destruct IN as (rem' & <- & IN). rewrite IH in IN. econs; [lia | exact IN].
    + intros ALL. destruct rem as [ | z rem']; inv ALL. exists (Z.to_nat z). rewrite in_seq, in_map_iff. split; [lia | ].
      exists rem'. rewrite IH, Z2Nat.id by lia. now split.
Qed.

Corollary residues_by_size (ds : list Z) (rem : list Z)
  (IN : In rem (residues_by ds))
  : length rem = length ds.
Proof.
  rewrite residues_by_spec in IN. symmetry. eapply Forall2_length. exact IN.
Qed.

Definition residue_count : list Z -> nat :=
  fold_right (fun d => Nat.mul (Z.to_nat d)) 1%nat.

Lemma residues_by_length (ds : list Z)
  : length (residues_by ds) = residue_count ds.
Proof.
  induction ds as [ | d ds IH]; [reflexivity | ].
  unfold residue_count in *. cbn [fold_right residues_by]. rewrite <- IH.
  rewrite <- length_seq with (start := O) (len := Z.to_nat d) at 2.
  induction (seq O (Z.to_nat d)) as [ | i is REST]; [reflexivity | ].
  cbn [flat_map length Nat.mul]. now rewrite length_app, length_map, REST.
Qed.

Lemma residues_by_nodup (ds : list Z)
  : NoDup (residues_by ds).
Proof.
  induction ds as [ | d ds IH].
  - econs; [now simpl | econs].
  - cbn [residues_by]. pose proof (seq_NoDup (Z.to_nat d) O) as NODUP.
    induction NODUP as [ | i is FRESH NODUP REST]; [econs | ]. simpl. apply NoDup_app.
    + apply L.NoDup_map_injective_on; [ | exact IH]. intros rem rem' _ _ EQ. congruence.
    + exact REST.
    + intros rem IN IN'. rewrite in_map_iff in IN. destruct IN as (rem' & <- & _).
      rewrite in_flat_map in IN'. destruct IN' as (j & MEM & IN').
      rewrite in_map_iff in IN'. destruct IN' as (rem'' & EQ & _). injection EQ as EQ _.
      assert (j = i) by lia. congruence.
Qed.

Theorem column_count_bound (n : nat) (rs : list row)
  : (residue_count (column_moduli n rs) <= Nat.pow (Z.to_nat (modulus rs)) n)%nat.
Proof.
  pose proof (column_moduli_bound n rs) as ALL. pose proof (column_moduli_length n rs) as LEN.
  generalize dependent (column_moduli n rs). induction n as [ | n IH]; intros [ | d ds] ALL LEN; try discriminate; [reflexivity | ].
  rewrite Forall_cons_iff in ALL. destruct ALL as (LE & ALL).
  apply Nat.mul_le_mono; [lia | ]. apply IH; [exact ALL | now injection LEN].
Qed.

Corollary scale_by_length (ds : list Z) (bs : list Z)
  (LEN : length ds = length bs)
  : length (scale_by ds bs) = length bs.
Proof.
  unfold scale_by. now rewrite length_map, length_combine, LEN, Nat.min_id.
Qed.

Corollary inflate_by_length (ds : list Z) (rem : list Z) (qs : list Z)
  (SIZE : length ds = length qs)
  (LEN : length rem = length qs)
  : length (inflate_by ds rem qs) = length qs.
Proof.
  unfold inflate_by. rewrite weighted_length; [exact LEN | ]. now rewrite scale_by_length.
Qed.

Lemma dot_inflate_by (ds : list Z) (rem : list Z) (qs : list Z) (xs : list Z)
  (SIZE : length ds = length qs)
  (LEN : length rem = length qs)
  : dot xs (inflate_by ds rem qs) = dot xs rem + dot (scale_by ds xs) qs.
Proof.
  unfold inflate_by, scale_by. revert rem qs xs SIZE LEN.
  induction ds as [ | d ds IH]; intros [ | r rem] [ | q qs] [ | x xs] SIZE LEN; try discriminate; try reflexivity.
  cbn [dot weighted map combine]. simpl in SIZE, LEN. rewrite IH by congruence. ring.
Qed.

Lemma inflate_by_decompose (ds : list Z) (vs : list Z)
  (SIZE : length ds = length vs)
  (POS : Forall (Z.lt 0) ds)
  : exists rem, exists qs, In rem (residues_by ds) /\ length qs = length vs /\ vs = inflate_by ds rem qs.
Proof.
  revert vs SIZE. induction POS as [ | d ds LT POS IH]; intros [ | v vs] SIZE; try discriminate.
  - exists [], []. splits; [now left | reflexivity | reflexivity].
  - injection SIZE as SIZE. obtain (rem & qs & IN & LEN & EQ) with SIZE by IH.
    exists ((v mod d) :: rem), ((v / d) :: qs). rewrite residues_by_spec in IN |- *.
    splits.
    + econs; [now apply Z.mod_pos_bound | exact IN].
    + exact (f_equal S LEN).
    + cbn [inflate_by weighted scale_by combine map]. f_equal; [ | exact EQ].
      rewrite !Z.mul_1_l, Z.add_comm. apply Z.div_mod. lia.
Qed.

Lemma inflate_by_nonnegative (ds : list Z) (rem : list Z) (qs : list Z)
  (IN : In rem (residues_by ds))
  (LEN : length rem = length qs)
  : Forall (Z.le 0) (inflate_by ds rem qs) <-> Forall (Z.le 0) qs.
Proof.
  rewrite residues_by_spec in IN. revert qs LEN. unfold inflate_by, scale_by.
  induction IN as [ | d r ds rem RANGE IN IH]; intros [ | q qs] LEN; try discriminate; [reflexivity | ].
  cbn [weighted map combine]. injection LEN as LEN. rewrite !Forall_cons_iff, IH by exact LEN. split.
  - intros (LE & ALL). split; [nia | exact ALL].
  - intros (LE & ALL). split; [nia | exact ALL].
Qed.

Lemma instantiate_by_spec (n : nat) (ds : list Z) (rem : list Z) (qs : list Z) (v : Z) (r : row)
  (SIZE : length ds = length qs)
  (LEN : length rem = length qs)
  (WIDTH : length r.(coeff) = S n)
  : holds (v :: qs) (instantiate_by ds rem r) <-> holds (v :: inflate_by ds rem qs) r.
Proof.
  destruct r as [[ | a xs] b]; [discriminate | ]. unfold holds, instantiate_by, head. cbn [coeff bound dot hd tl].
  rewrite dot_inflate_by by assumption. lia.
Qed.

Corollary instantiate_by_width (n : nat) (ds : list Z) (rem : list Z) (r : row)
  (SIZE : length ds = n)
  (WIDTH : length r.(coeff) = S n)
  : length (instantiate_by ds rem r).(coeff) = S n.
Proof.
  obtain LEN with WIDTH by tail_length. cbn [instantiate_by coeff length]. now rewrite scale_by_length by congruence; rewrite LEN.
Qed.

Lemma reduce_by_width (n : nat) (ds : list Z) (rem : list Z) (r : row)
  (SIZE : length ds = n)
  (WIDTH : length r.(coeff) = S n)
  : length (reduce_by ds rem r).(coeff) = S n.
Proof.
  pose proof (instantiate_by_width n ds rem r SIZE WIDTH) as LEN.
  unfold reduce_by, round. destruct (_ && _)%bool; [ | exact LEN]. cbn [maybe B.maybe id coeff]. now rewrite length_map.
Qed.

Lemma child_by_width (n : nat) (ds : list Z) (rem : list Z) (rs : list row)
  (SIZE : length ds = n)
  (WIDTH : width (S n) rs)
  : width n (child_by ds rem rs).
Proof.
  assert (LEN : forall a, In a (map (reduce_by ds rem) rs) -> length (tl a.(coeff)) = n).
  { intros a IN. rewrite in_map_iff in IN. destruct IN as (r & <- & IN).
    apply tail_length. apply reduce_by_width; [exact SIZE | ]. now apply WIDTH.
  }
  intros a IN. unfold child_by in IN. rewrite project_in in IN.
  destruct IN as [(r & IN & ZERO & ->) | (r & r' & IN & EQ & IN' & EQ' & ->)].
  - now apply LEN.
  - cbn [pair coeff]. obtain FIRST with IN by LEN. obtain SECOND with IN' by LEN.
    rewrite weighted_length by congruence. exact FIRST.
Qed.

Corollary head_cons (n : nat) (r : row)
  (WIDTH : length r.(coeff) = S n)
  : r = mkRow (head r :: tl r.(coeff)) r.(bound).
Proof.
  destruct r as [[ | a xs] b]; [discriminate | reflexivity].
Qed.

Lemma pair_sum (n : nat) (r : row) (r' : row)
  (WIDTH : length r.(coeff) = S n)
  (WIDTH' : length r'.(coeff) = S n)
  (POS : head r = 1)
  (NEG : head r' = -1)
  : lin 1 1 r r' = Some (mkRow (0 :: (pair r r').(coeff)) (pair r r').(bound)).
Proof.
  unfold lin. rewrite WIDTH, WIDTH', Nat.eqb_refl.
  destruct r as [[ | a xs] b], r' as [[ | a' xs'] b']; try discriminate.
  cbn [head coeff hd] in POS, NEG. subst a a'. rewrite !Z.mul_1_l. reflexivity.
Qed.

Lemma child_preserves_by (P : row -> Prop) (P' : row -> Prop) (P'' : row -> Prop) (n : nat) (rs : list row) (ds : list Z) (rem : list Z)
  (SIZE : length ds = n)
  (WIDTH : width (S n) rs)
  (INIT : Forall P rs)
  (ROUND : forall d, forall r, forall r', P r -> round d r = Some r' -> P r')
  (SUBST : forall r, length r.(coeff) = S n -> P r -> P' (instantiate_by ds rem r))
  (ROUND' : forall d, forall r, forall r', P' r -> round d r = Some r' -> P' r')
  (ADD : forall r, forall r', forall r'', P' r -> P' r' -> lin 1 1 r r' = Some r'' -> P' r'')
  (DROP : forall xs, forall b, P' (mkRow (0 :: xs) b) -> P'' (mkRow xs b))
  : Forall P'' (child_by ds rem (normalized rs)).
Proof.
  rewrite Forall_forall in INIT |- *.
  assert (NORMAL : forall a, In a (normalized rs) -> P a).
  { intros a IN. unfold normalized in IN. rewrite in_map_iff in IN. destruct IN as (r & <- & IN).
    obtain VALID with IN by INIT. unfold normalize. destruct (1 <? _); [ | exact VALID].
    destruct (round _ _) as [r' | ] eqn: DIV; [ | exact VALID]. eapply ROUND; [exact VALID | exact DIV].
  }
  assert (REDUCED : forall a, In a (map (reduce_by ds rem) (normalized rs)) -> length a.(coeff) = S n /\ P' a).
  { intros a IN. rewrite in_map_iff in IN. destruct IN as (r & <- & IN).
    obtain VALID with IN by NORMAL. obtain LEN with WIDTH IN by normalized_width.
    split; [now apply reduce_by_width | ]. obtain VALID' with LEN VALID by SUBST.
    unfold reduce_by. destruct (round _ _) as [r' | ] eqn: DIV; [ | exact VALID']. eapply ROUND'; [exact VALID' | exact DIV].
  }
  intros a IN. unfold child_by in IN. rewrite project_in in IN.
  destruct IN as [(r & IN & ZERO & ->) | (r & r' & IN & EQ & IN' & EQ' & ->)].
  - obtain (LEN & VALID) with IN by REDUCED. apply DROP.
    rewrite <- ZERO, <- head_cons with (WIDTH := LEN). exact VALID.
  - obtain (LEN & VALID) with IN by REDUCED. obtain (LEN' & VALID') with IN' by REDUCED.
    apply DROP. eapply ADD; [exact VALID | exact VALID' | ]. now apply pair_sum with (n := n).
Qed.

Section CHECK_ALL.

Context {A : Type} {A' : Type}.

Lemma check_all_in (f : A -> A' -> bool) (xs : list A) (xs' : list A') (x : A)
  (CHECK : check_all f xs xs' = true)
  (IN : In x xs)
  : exists x', f x x' = true.
Proof.
  revert xs' CHECK. induction xs as [ | y xs IH]; intros [ | y' xs'] CHECK; try contradiction; try discriminate.
  simpl in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as (FIRST & REST).
  destruct IN as [<- | IN]; [now exists y' | ]. eapply IH; [exact IN | exact REST].
Qed.

End CHECK_ALL.

Lemma child_by_holds (n : nat) (rs : list row) (ds : list Z) (rem : list Z) (qs : list Z) (v : Z)
  (WIDTH : width (S n) rs)
  (SIZE : length ds = n)
  (LEN : length rem = n)
  (LEN' : length qs = n)
  (SAT : Forall (holds (v :: inflate_by ds rem qs)) rs)
  : Forall (holds qs) (child_by ds rem (normalized rs)).
Proof.
  eapply child_preserves_by with (P' := holds (v :: qs)); [exact SIZE | exact WIDTH | exact SAT | | | | | ].
  - intros d r r' FIRST ROUND. eapply round_holds; [exact FIRST | exact ROUND].
  - intros r WIDTH' FIRST. now rewrite instantiate_by_spec with (WIDTH := WIDTH') by congruence.
  - intros d r r' FIRST ROUND. eapply round_holds; [exact FIRST | exact ROUND].
  - intros r r' r'' FIRST SECOND LIN. eapply lin_holds; [ | | exact FIRST | exact SECOND | exact LIN]; lia.
  - intros xs b FIRST. exact FIRST.
Qed.

Lemma reduce_by_unit (ds : list Z) (rem : list Z) (r : row)
  (DIVIDES : Forall2 (fun d => fun b => (factor r | b * d)) ds (tl r.(coeff)))
  : -1 <= head (reduce_by ds rem r) <= 1.
Proof.
  pose proof (factor_spec r) as (POS & DIV & UNIT).
  assert (OK : (0 <? factor r) && forallb (fun x => (x mod factor r =? 0)) (instantiate_by ds rem r).(coeff) = true).
  { rewrite andb_true_iff, Z.ltb_lt, forallb_forall. split; [exact POS | ].
    intros x IN. rewrite Z.eqb_eq, Z.mod_divide by lia. cbn [instantiate_by coeff In] in IN.
    destruct IN as [<- | IN]; [exact DIV | ]. unfold scale_by in IN. rewrite in_map_iff in IN.
    destruct IN as ([d b] & <- & IN). rewrite Z.mul_comm.
    induction DIVIDES as [ | d' b' ds bs FIRST REST IH]; [contradiction | ].
    destruct IN as [EQ | IN]; [now inv EQ | now apply IH].
  }
  unfold reduce_by, round. rewrite OK. exact UNIT.
Qed.

Lemma pair_value (n : nat) (qs : list Z) (r : row) (r' : row)
  (WIDTH : length r.(coeff) = S n)
  (WIDTH' : length r'.(coeff) = S n)
  : value qs (pair r r') = value qs (drop r) + value qs (drop r').
Proof.
  unfold value, pair, drop. cbn [coeff bound]. rewrite dot_weighted.
  - ring.
  - now rewrite tail_length with (WIDTH := WIDTH), tail_length with (WIDTH := WIDTH').
Qed.

Corollary cons_value (n : nat) (v : Z) (qs : list Z) (r : row)
  (WIDTH : length r.(coeff) = S n)
  : value (v :: qs) r = head r * v + value qs (drop r).
Proof.
  destruct r as [[ | a xs] b]; [discriminate | ]. unfold value, head, drop. cbn [coeff bound hd tl dot]. ring.
Qed.

Definition lowers (rs : list row) (qs : list Z) : list Z :=
  map (fun r => value qs (drop r)) (filter (fun r => head r =? -1) rs).

Definition uppers (rs : list row) (qs : list Z) : list Z :=
  map (fun r => - value qs (drop r)) (filter (fun r => head r =? 1) rs).

Definition choose (rs : list row) (qs : list Z) : Z :=
  pick (lowers rs qs) (uppers rs qs).

Lemma choose_solves (n : nat) (rs : list row) (qs : list Z)
  (WIDTH : width (S n) rs)
  (UNIT : forall r, In r rs -> -1 <= head r <= 1)
  (SOL : Forall (holds qs) (project rs))
  : Forall (holds (choose rs qs :: qs)) rs.
Proof.
  rewrite Forall_forall in SOL |- *.
  assert (ORDER : forall l, In l (lowers rs qs) -> forall u, In u (uppers rs qs) -> l <= u).
  { intros l LO u HI. unfold lowers in LO. unfold uppers in HI. rewrite in_map_iff in LO, HI.
    destruct LO as (r & <- & IN). destruct HI as (r' & <- & IN').
    rewrite filter_In, Z.eqb_eq in IN, IN'. destruct IN as (IN & NEG). destruct IN' as (IN' & POS).
    assert (SUM : In (pair r' r) (project rs)) by now rewrite project_in; right; exists r', r.
    obtain SAT with SUM by SOL. rewrite holds_iff, pair_value with (n := n) in SAT by now apply WIDTH. lia.
  }
  obtain (LOW & HIGH) with ORDER by pick_spec. intros r IN. obtain LE with IN by UNIT.
  unfold choose. rewrite holds_iff, cons_value with (n := n) by now apply WIDTH.
  assert (CASES : head r = -1 \/ head r = 0 \/ head r = 1) by lia.
  destruct CASES as [NEG | [ZERO | POS]].
  - assert (LO : In (value qs (drop r)) (lowers rs qs)).
    { unfold lowers. rewrite in_map_iff. exists r. now rewrite filter_In, Z.eqb_eq. }
    obtain BOUND with LO by LOW. rewrite NEG. lia.
  - assert (KEEP : In (drop r) (project rs)) by now rewrite project_in; left; exists r.
    obtain SAT with KEEP by SOL. rewrite holds_iff in SAT. rewrite ZERO. lia.
  - assert (HI : In (- value qs (drop r)) (uppers rs qs)).
    { unfold uppers. rewrite in_map_iff. exists r. now rewrite filter_In, Z.eqb_eq. }
    obtain BOUND with HI by HIGH. rewrite POS. lia.
Qed.

Definition recover_by (ds : list Z) (rem : list Z) (rs : list row) (qs : list Z) : list Z :=
  choose (map (reduce_by ds rem) rs) qs :: inflate_by ds rem qs.

Definition lift_child_by (ds : list Z) (rs : list row) (rem : list Z) : list Z + tree -> list Z + tree :=
  either (fun qs => inl (recover_by ds rem rs qs)) inr.

Lemma recover_by_solves (n : nat) (rs : list row) (ds : list Z) (rem : list Z) (qs : list Z)
  (WIDTH : width (S n) rs)
  (MODULI : valid_moduli n (normalized rs) ds)
  (LEN : length rem = n)
  (SIZE : length qs = n)
  (SOL : Forall (holds qs) (child_by ds rem (normalized rs)))
  : length (recover_by ds rem (normalized rs) qs) = S n /\ Forall (holds (recover_by ds rem (normalized rs) qs)) rs.
Proof.
  destruct MODULI as [LENGTH POS DIVIDES].
  set (rs' := map (reduce_by ds rem) (normalized rs)) in *.
  assert (WIDTH' : width (S n) rs').
  { intros a IN. unfold rs' in IN. rewrite in_map_iff in IN. destruct IN as (r & <- & IN).
    apply reduce_by_width; [exact LENGTH | ]. eapply normalized_width; [exact WIDTH | exact IN].
  }
  assert (UNIT : forall a, In a rs' -> -1 <= head a <= 1).
  { intros a IN. unfold rs' in IN. rewrite in_map_iff in IN. destruct IN as (r & <- & IN).
    apply reduce_by_unit. now apply DIVIDES.
  }
  obtain SAT with WIDTH' UNIT SOL by choose_solves. unfold recover_by. fold rs'. split.
  - cbn [length]. rewrite inflate_by_length by congruence. now rewrite SIZE.
  - rewrite Forall_forall in SAT |- *. intros r IN.
    set (a := (normalize (initial (O, r))).(inequality)).
    assert (MEM : In a (normalized rs)) by now apply in_map with (f := fun r => (normalize (initial (O, r))).(inequality)).
    assert (MEM' : In (reduce_by ds rem a) rs') by now apply in_map.
    obtain HOLDS with MEM' by SAT. obtain W with WIDTH MEM by normalized_width.
    assert (ORIG : holds (choose rs' qs :: qs) (instantiate_by ds rem a)).
    { unfold reduce_by in HOLDS. destruct (round _ _) as [r' | ] eqn: ROUND; [ | exact HOLDS].
      eapply round_strengthens; [exact ROUND | exact HOLDS].
    }
    rewrite instantiate_by_spec with (WIDTH := W) in ORIG by congruence. exact (normalize_strengthens _ _ ORIG).
Qed.

Theorem child_by_solves_iff (n : nat) (rs : list row) (ds : list Z) (rem : list Z) (qs : list Z)
  (WIDTH : width (S n) rs)
  (MODULI : valid_moduli n (normalized rs) ds)
  (LEN : length rem = n)
  (SIZE : length qs = n)
  : Forall (holds qs) (child_by ds rem (normalized rs)) <-> (exists v, Forall (holds (v :: inflate_by ds rem qs)) rs).
Proof.
  split.
  - intros SOL. obtain (_ & SAT) with WIDTH MODULI LEN SIZE SOL by recover_by_solves.
    exists (choose (map (reduce_by ds rem) (normalized rs)) qs). exact SAT.
  - intros (v & SAT). destruct MODULI as [LENGTH POS DIVIDES].
    eapply child_by_holds; [exact WIDTH | exact LENGTH | exact LEN | exact SIZE | exact SAT].
Qed.

Corollary child_columns_solves_iff (n : nat) (rs : list row) (rem : list Z) (qs : list Z)
  (WIDTH : width (S n) rs)
  (LEN : length rem = n)
  (SIZE : length qs = n)
  : Forall (holds qs) (child_by (column_moduli n (normalized rs)) rem (normalized rs)) <-> (exists v, Forall (holds (v :: inflate_by (column_moduli n (normalized rs)) rem qs)) rs).
Proof.
  apply child_by_solves_iff with (n := n); [exact WIDTH | | exact LEN | exact SIZE].
  apply column_moduli_valid. now apply normalized_width.
Qed.

(** Replay only requires enough residues to cover all assignments.
    Reconstruction additionally requires divisibility in each row. *)
Variant covering_moduli (n : nat) (ds : list Z) : Prop :=
  | covering_moduli_intro
      (LENGTH : length ds = n)
      (POS : Forall (Z.lt 0) ds)
      : covering_moduli n ds.

Definition covers (policy : nat -> list row -> list Z) : Prop :=
  forall n, forall rs, width (S n) rs -> covering_moduli n (policy n rs).

Definition valid_policy (policy : nat -> list row -> list Z) : Prop :=
  forall n, forall rs, width (S n) rs -> valid_moduli n rs (policy n rs).

Corollary valid_policy_covers (policy : nat -> list row -> list Z)
  (VALID : valid_policy policy)
  : covers policy.
Proof.
  intros n rs WIDTH. obtain [LEN POS _] with WIDTH by VALID. now econs.
Qed.

Corollary uniform_covers
  : covers uniform_policy.
Proof.
  exact (valid_policy_covers uniform_policy uniform_policy_valid).
Qed.

Corollary columns_cover
  : covers column_moduli.
Proof.
  exact (valid_policy_covers column_moduli column_moduli_valid).
Qed.

Definition check_tree_using (policy : nat -> list row -> list Z) : nat -> list row -> tree -> bool :=
  fix go (n : nat) (rs : list row) (c : tree) {struct n} : bool :=
    match c with
    | Trace steps => check_leaf n rs steps
    | Residues cs =>
      match n with
      | O => false
      | S n' =>
        let rs' := normalized rs in
        let ds := policy n' rs' in
        check_all (fun rem => go n' (child_by ds rem rs')) (residues_by ds) cs
      end
    end.

Definition search_tree_using (policy : nat -> list row -> list Z) : nat -> list row -> list Z + tree :=
  fix go (n : nat) (rs : list row) {struct n} : list Z + tree :=
    match leaf_search n rs with
    | Some steps => inr (Trace steps)
    | None =>
      match n with
      | O => inl []
      | S n' =>
        let rs' := normalized rs in
        let ds := policy n' rs' in
        fmap Residues (traverse (fun rem => lift_child_by ds rs' rem (go n' (child_by ds rem rs'))) (residues_by ds))
      end
    end.

Definition check_full_using (policy : nat -> list row -> list Z) (natural : bool) (p : formula) (cs : list tree) : bool :=
  maybe false (fun bs => check_all (check_tree_using policy (length (columns p))) bs cs) (prepare natural p).

Definition search_full_using (policy : nat -> list row -> list Z) (natural : bool) (p : formula) : option (list Z + list tree) :=
  fmap (traverse (search_tree_using policy (length (columns p)))) (prepare natural p).

Section TRAVERSE.

Context {A : Type}.

Lemma traverse_checked (f : A -> list Z + tree) (check : A -> tree -> bool) (xs : list A) (cs : list tree)
  (VALID : forall x, In x xs -> forall c, f x = inr c -> check x c = true)
  (RESULT : traverse f xs = inr cs)
  : check_all check xs cs = true.
Proof.
  revert cs RESULT. induction xs as [ | x xs IH]; intros cs RESULT; simpl in RESULT.
  - now injection RESULT as <-.
  - destruct (f x) as [vs | c] eqn: FIRST; [discriminate | ].
    destruct (traverse f xs) as [vs | cs'] eqn: REST; inv RESULT.
    simpl. rewrite andb_true_iff. split.
    + apply VALID; [now left | exact FIRST].
    + apply IH; [ | reflexivity]. intros y IN. apply VALID. now right.
Qed.

End TRAVERSE.

Lemma width_zero_differences (rs : list row)
  (WIDTH : width O rs)
  : differences rs.
Proof.
  intros a IN k SIGN. unfold activate in IN. rewrite in_map_iff in IN.
  destruct IN as ([i r] & <- & IN). rewrite in_combine_seq in IN.
  assert (MEM : In r rs) by now apply nth_error_In with (n := i).
  assert (LEN : length (normalize (initial (i, r))).(inequality).(coeff) = O) by now rewrite normalize_width; apply WIDTH.
  rewrite length_zero_iff_nil in LEN. rewrite LEN. now compute.
Qed.

Section REPLAY.

Context (policy : nat -> list row -> list Z).
Hypothesis COVER : covers policy.

Theorem check_tree_using_ind (P : nat -> list row -> Prop)
  (TRACE : forall n, forall rs, forall steps, check_leaf n rs steps = true -> P n rs)
  (STEP : forall n, forall rs, width (S n) rs -> (forall rem, In rem (residues_by (policy n (normalized rs))) -> P n (child_by (policy n (normalized rs)) rem (normalized rs))) -> P (S n) rs)
  : forall n, forall rs, forall c, width n rs -> check_tree_using policy n rs c = true -> P n rs.
Proof.
  induction n as [ | n IH]; intros rs [steps | cs] WIDTH CHECK.
  - eapply TRACE. exact CHECK.
  - discriminate.
  - eapply TRACE. exact CHECK.
  - apply STEP; [exact WIDTH | ]. intros rem IN. cbn [check_tree_using] in CHECK.
    obtain (c & CHILD) with CHECK IN by check_all_in. eapply IH; [ | exact CHILD].
    obtain W with WIDTH by normalized_width. obtain [LEN _] with W by COVER. now apply child_by_width.
Qed.

Theorem check_full_using_ind (P : nat -> list row -> Prop) (natural : bool) (p : formula) (cs : list tree)
  (TRACE : forall n, forall rs, forall steps, check_leaf n rs steps = true -> P n rs)
  (STEP : forall n, forall rs, width (S n) rs -> (forall rem, In rem (residues_by (policy n (normalized rs))) -> P n (child_by (policy n (normalized rs)) rem (normalized rs))) -> P (S n) rs)
  (CHECK : check_full_using policy natural p cs = true)
  : exists bs, prepare natural p = Some bs /\ forall rs, In rs bs -> P (length (columns p)) rs.
Proof.
  unfold check_full_using in CHECK. destruct (prepare natural p) as [bs | ] eqn: READ; [ | discriminate].
  exists bs. split; [reflexivity | ]. intros rs IN. obtain (c & ACCEPT) with CHECK IN by check_all_in.
  eapply check_tree_using_ind; [exact TRACE | exact STEP | | exact ACCEPT]. exact (prepare_width _ _ _ READ _ IN).
Qed.

Lemma children_inconsistent_using (n : nat) (rs : list row)
  (WIDTH : width (S n) rs)
  (UNSAT : forall rem, In rem (residues_by (policy n (normalized rs))) -> inconsistent n (child_by (policy n (normalized rs)) rem (normalized rs)))
  : inconsistent (S n) rs.
Proof.
  intros [ | v vs] LEN SAT; [discriminate | ]. injection LEN as <-.
  obtain W with WIDTH by normalized_width. obtain [LEN POS] with W by COVER.
  obtain (rem & qs & IN & SIZE & EQ) with LEN POS by inflate_by_decompose.
  eapply UNSAT; [exact IN | exact SIZE | ]. obtain LENGTH with IN by residues_by_size.
  eapply child_by_holds with (v := v); [exact WIDTH | exact LEN | congruence | exact SIZE | ]. now rewrite <- EQ.
Qed.

Theorem check_full_using_sound (natural : bool) (p : formula) (cs : list tree)
  (CHECK : check_full_using policy natural p cs = true)
  : valid natural p.
Proof.
  pose proof (check_full_using_ind inconsistent natural p cs check_leaf_inconsistent children_inconsistent_using CHECK) as (bs & READ & UNSAT).
  eapply prepare_valid; [exact READ | exact UNSAT].
Qed.

End REPLAY.

Section SEARCH.

Context (policy : nat -> list row -> list Z).
Hypothesis VALID : valid_policy policy.

Theorem search_tree_using_correct (n : nat) (rs : list row)
  (WIDTH : width n rs)
  : match search_tree_using policy n rs with inl vs => length vs = n /\ Forall (holds vs) rs | inr c => check_tree_using policy n rs c = true end.
Proof.
  revert rs WIDTH. induction n as [ | n IH]; intros rs WIDTH; cbn [search_tree_using].
  - destruct (leaf_search O rs) as [steps | ] eqn: FOUND.
    + now apply leaf_search_checked.
    + obtain DIFF with WIDTH by width_zero_differences. obtain SOL with WIDTH DIFF FOUND by leaf_search_complete.
      split; [reflexivity | exact SOL].
  - destruct (leaf_search (S n) rs) as [steps | ] eqn: FOUND.
    + now apply leaf_search_checked.
    + set (rs' := normalized rs). set (ds := policy n rs').
      assert (W : width (S n) rs') by now apply normalized_width.
      obtain MOD with W by VALID. assert (LEN : length ds = n) by now destruct MOD.
      set (f := fun rem => lift_child_by ds rs' rem (search_tree_using policy n (child_by ds rem rs'))).
      assert (SMALL : forall rem, width n (child_by ds rem rs')).
      { intros rem. now apply child_by_width. }
      destruct (traverse f (residues_by ds)) as [vs | cs] eqn: RUN.
      * obtain (rem & IN & RESULT) with RUN by traverse_inl.
        pose proof (IH _ (SMALL rem)) as CORRECT. unfold f in RESULT.
        destruct (search_tree_using policy n (child_by ds rem rs')) as [qs | c]; [ | discriminate]. injection RESULT as <-.
        obtain LENGTH with IN by residues_by_size. destruct CORRECT as (SIZE & SOL).
        apply recover_by_solves; [exact WIDTH | exact MOD | congruence | exact SIZE | exact SOL].
      * change (check_all (fun rem => check_tree_using policy n (child_by ds rem rs')) (residues_by ds) cs = true).
        eapply traverse_checked; [ | exact RUN]. intros rem IN c RESULT. unfold f in RESULT.
        pose proof (IH _ (SMALL rem)) as CORRECT.
        destruct (search_tree_using policy n (child_by ds rem rs')) as [qs | c']; [discriminate | ]. injection RESULT as <-. exact CORRECT.
Qed.

Theorem search_full_using_checked (natural : bool) (p : formula) (cs : list tree)
  (FOUND : search_full_using policy natural p = Some (inr cs))
  : check_full_using policy natural p cs = true.
Proof.
  unfold search_full_using, check_full_using in *. destruct (prepare natural p) as [bs | ] eqn: READ; [ | discriminate].
  injection FOUND as RUN. eapply traverse_checked; [ | exact RUN]. intros rs IN c RESULT.
  pose proof (search_tree_using_correct _ _ (prepare_width _ _ _ READ _ IN)) as CORRECT. now rewrite RESULT in CORRECT.
Qed.

Theorem search_full_using_refutes (natural : bool) (p : formula) (vs : list Z)
  (FOUND : search_full_using policy natural p = Some (inl vs))
  : refutes natural p vs = true.
Proof.
  unfold search_full_using in FOUND. destruct (prepare natural p) as [bs | ] eqn: READ; [ | discriminate].
  injection FOUND as RUN. obtain (rs & IN & RESULT) with RUN by traverse_inl.
  pose proof (search_tree_using_correct _ _ (prepare_width _ _ _ READ _ IN)) as CORRECT.
  rewrite RESULT in CORRECT. destruct CORRECT as (LEN & SAT). rewrite refutes_spec. split; [exact LEN | ].
  eapply prepare_refutes; [exact READ | exact LEN | exact IN | exact SAT].
Qed.

Theorem search_full_using_decides (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  : (exists cs, search_full_using policy natural p = Some (inr cs) /\ check_full_using policy natural p cs = true) \/ exists vs, search_full_using policy natural p = Some (inl vs) /\ refutes natural p vs = true.
Proof.
  destruct (search_full_using policy natural p) as [[vs | cs] | ] eqn: RUN.
  - right. exists vs. split; [reflexivity | now apply search_full_using_refutes].
  - left. exists cs. split; [reflexivity | now apply search_full_using_checked].
  - unfold search_full_using in RUN. rewrite READ in RUN. discriminate.
Qed.

Theorem search_full_using_iff_valid (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  : (exists cs, search_full_using policy natural p = Some (inr cs)) <-> valid natural p.
Proof.
  split.
  - intros (cs & FOUND). apply check_full_using_sound with (policy := policy) (cs := cs); [now apply valid_policy_covers | ]. now apply search_full_using_checked.
  - intros TRUE. obtain [(cs & FOUND & CHECK) | (vs & FOUND & REFUTE)] with READ by search_full_using_decides; [now exists cs | ].
    rewrite refutes_spec in REFUTE. destruct REFUTE as (_ & NONNEG & NEG). exfalso. apply NEG.
    apply TRUE. now apply assignment_admissible.
Qed.

End SEARCH.

(** Uniform certificates use the original scalar interpretation, including
    the order of the children. Width is needed to rule out truncation in
    the vector implementation of substitution. *)
Corollary residues_uniform (d : Z) (n : nat)
  : residues_by (repeat d n) = residues d n.
Proof.
  induction n as [ | n IH]; [reflexivity | ]. cbn [repeat residues_by residues]. now rewrite IH.
Qed.

Corollary scale_uniform (d : Z) (n : nat) (xs : list Z)
  (LEN : length xs = n)
  : scale_by (repeat d n) xs = map (Z.mul d) xs.
Proof.
  subst n. unfold scale_by. induction xs as [ | x xs IH]; [reflexivity | ]. simpl. now rewrite IH.
Qed.

Corollary instantiate_uniform (d : Z) (n : nat) (rem : list Z) (r : row)
  (WIDTH : length r.(coeff) = S n)
  : instantiate_by (repeat d n) rem r = instantiate d rem r.
Proof.
  unfold instantiate_by. rewrite scale_uniform by now apply tail_length. reflexivity.
Qed.

Corollary reduce_uniform (d : Z) (n : nat) (rem : list Z) (r : row)
  (WIDTH : length r.(coeff) = S n)
  : reduce_by (repeat d n) rem r = reduce d rem r.
Proof.
  unfold reduce_by. rewrite instantiate_uniform by exact WIDTH. reflexivity.
Qed.

Corollary reductions_uniform (d : Z) (n : nat) (rem : list Z) (rs : list row)
  (WIDTH : width (S n) rs)
  : map (reduce_by (repeat d n) rem) rs = map (reduce d rem) rs.
Proof.
  apply map_ext_in. intros r IN. apply reduce_uniform. now apply WIDTH.
Qed.

Corollary child_uniform (d : Z) (n : nat) (rem : list Z) (rs : list row)
  (WIDTH : width (S n) rs)
  : child_by (repeat d n) rem rs = child d rem rs.
Proof.
  now unfold child_by; rewrite reductions_uniform by exact WIDTH.
Qed.

Definition check_tree : nat -> list row -> tree -> bool :=
  check_tree_using uniform_policy.

Definition check_full : bool -> formula -> list tree -> bool :=
  check_full_using uniform_policy.

Definition search_tree : nat -> list row -> list Z + tree :=
  search_tree_using uniform_policy.

Definition search_full : bool -> formula -> option (list Z + list tree) :=
  search_full_using uniform_policy.

Corollary check_full_sound (natural : bool) (p : formula) (cs : list tree)
  (CHECK : check_full natural p cs = true)
  : valid natural p.
Proof.
  exact (check_full_using_sound uniform_policy uniform_covers natural p cs CHECK).
Qed.

Definition check_tree_columns : nat -> list row -> tree -> bool :=
  check_tree_using column_moduli.

Definition check_full_columns : bool -> formula -> list tree -> bool :=
  check_full_using column_moduli.

Definition search_tree_columns : nat -> list row -> list Z + tree :=
  search_tree_using column_moduli.

Definition search_full_columns : bool -> formula -> option (list Z + list tree) :=
  search_full_using column_moduli.

Corollary check_full_columns_sound (natural : bool) (p : formula) (cs : list tree)
  (CHECK : check_full_columns natural p cs = true)
  : valid natural p.
Proof.
  exact (check_full_using_sound column_moduli columns_cover natural p cs CHECK).
Qed.

Corollary search_tree_columns_correct (n : nat) (rs : list row)
  (WIDTH : width n rs)
  : match search_tree_columns n rs with inl vs => length vs = n /\ Forall (holds vs) rs | inr c => check_tree_columns n rs c = true end.
Proof.
  exact (search_tree_using_correct column_moduli column_moduli_valid n rs WIDTH).
Qed.

Corollary search_full_columns_checked (natural : bool) (p : formula) (cs : list tree)
  (FOUND : search_full_columns natural p = Some (inr cs))
  : check_full_columns natural p cs = true.
Proof.
  exact (search_full_using_checked column_moduli column_moduli_valid natural p cs FOUND).
Qed.

Corollary search_full_columns_refutes (natural : bool) (p : formula) (vs : list Z)
  (FOUND : search_full_columns natural p = Some (inl vs))
  : refutes natural p vs = true.
Proof.
  exact (search_full_using_refutes column_moduli column_moduli_valid natural p vs FOUND).
Qed.

Corollary search_full_columns_decides (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  : (exists cs, search_full_columns natural p = Some (inr cs) /\ check_full_columns natural p cs = true) \/ exists vs, search_full_columns natural p = Some (inl vs) /\ refutes natural p vs = true.
Proof.
  exact (search_full_using_decides column_moduli column_moduli_valid natural p bs READ).
Qed.

Corollary search_full_columns_iff_valid (natural : bool) (p : formula) (bs : branches)
  (READ : prepare natural p = Some bs)
  : (exists cs, search_full_columns natural p = Some (inr cs)) <-> valid natural p.
Proof.
  exact (search_full_using_iff_valid column_moduli column_moduli_valid natural p bs READ).
Qed.

Lemma children_inconsistent (n : nat) (rs : list row)
  (WIDTH : width (S n) rs)
  (UNSAT : forall rem, In rem (residues (modulus (normalized rs)) n) -> inconsistent n (child (modulus (normalized rs)) rem (normalized rs)))
  : inconsistent (S n) rs.
Proof.
  apply children_inconsistent_using with (policy := uniform_policy); [exact uniform_covers | exact WIDTH | ].
  intros rem IN. unfold uniform_policy in *. rewrite residues_uniform in IN.
  rewrite child_uniform by now apply normalized_width. now apply UNSAT.
Qed.

Theorem check_tree_ind (P : nat -> list row -> Prop)
  (TRACE : forall n, forall rs, forall steps, check_leaf n rs steps = true -> P n rs)
  (STEP : forall n, forall rs, width (S n) rs -> (forall rem, In rem (residues (modulus (normalized rs)) n) -> P n (child (modulus (normalized rs)) rem (normalized rs))) -> P (S n) rs)
  : forall n, forall rs, forall c, width n rs -> check_tree n rs c = true -> P n rs.
Proof.
  apply check_tree_using_ind with (policy := uniform_policy); [exact uniform_covers | exact TRACE | ].
  intros n rs WIDTH NEXT. apply STEP; [exact WIDTH | ]. intros rem IN.
  obtain W with WIDTH by normalized_width. rewrite <- child_uniform with (WIDTH := W).
  apply NEXT. unfold uniform_policy. now rewrite residues_uniform.
Qed.

Theorem check_full_ind (P : nat -> list row -> Prop) (natural : bool) (p : formula) (cs : list tree)
  (TRACE : forall n, forall rs, forall steps, check_leaf n rs steps = true -> P n rs)
  (STEP : forall n, forall rs, width (S n) rs -> (forall rem, In rem (residues (modulus (normalized rs)) n) -> P n (child (modulus (normalized rs)) rem (normalized rs))) -> P (S n) rs)
  (CHECK : check_full natural p cs = true)
  : exists bs, prepare natural p = Some bs /\ forall rs, In rs bs -> P (length (columns p)) rs.
Proof.
  eapply check_full_using_ind; [exact uniform_covers | exact TRACE | | exact CHECK].
  intros n rs WIDTH NEXT. apply STEP; [exact WIDTH | ]. intros rem IN.
  obtain W with WIDTH by normalized_width. rewrite <- child_uniform with (WIDTH := W).
  apply NEXT. unfold uniform_policy. now rewrite residues_uniform.
Qed.

End Residue.

(** The selected front end supplies the two replay theorems. Search runs
    before building the proof, which contains only the certificate and its
    verification on the original implication. *)
Ltac report_counterexample natural p vs :=
  let ok := eval vm_compute in (refutes natural p vs) in
  lazymatch ok with
  | true =>
    let values := eval vm_compute in (List.combine (columns p) vs) in
    fail "counterexample to the selected implication (variable, value)" values
  | false => fail "counterexample failed replay"
  end.

Ltac solve_linear_using full natural read full_search fast complete phi :=
  tryif fol_computable phi then
    let input := eval vm_compute in (read phi) in
    lazymatch input with
    | Some ?p =>
      lazymatch full with
      | false =>
        let answer := eval vm_compute in (search natural p) in
        lazymatch answer with
        | Some ?cert => solve [apply fast with (c := cert); vm_compute; reflexivity]
        | None =>
          let ok := eval vm_compute in (B.isSome (prepare natural p)) in
          lazymatch ok with
          | false => fail "nonlinear product" phi
          | true =>
            let example := eval vm_compute in (counterexample natural p) in
            lazymatch example with
            | Some ?vs => report_counterexample natural p vs
            | None => fail "no certificate found, try complete"
            end
          end
        end
      | true =>
        let answer := eval vm_compute in (full_search natural p) in
        lazymatch answer with
        | Some (inr ?cert) => solve [apply complete with (cs := cert); vm_compute; reflexivity]
        | Some (inl ?vs) => report_counterexample natural p vs
        | None => fail "nonlinear product" phi
        end
      end
    | _ => fail "expected a quantifier-free arithmetic formula" phi
    end
  else fail "unresolved formula or coefficient" phi.

End LinearArithmetic.
