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
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoRecursion.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** ** Programs *)

Lemma unique_frm_fresh (k : nat) (p : MuRec k) (z : ivar)
  (OUTSIDE : S k < z)
  : is_free_in_frm z (unique_frm p) = false.
Proof.
  unfold unique_frm. eapply bounded_All_fresh. intros NE. split.
  - rewrite is_free_in_trm_Succ, is_free_in_trm_Var, Nat.eqb_neq. lia.
  - eapply bounded_All_fresh. intros NE'. split.
    + rewrite is_free_in_trm_Succ, is_free_in_trm_Var, Nat.eqb_neq. lia.
    + change (is_free_in_frm z (reloc_frm (cert_frm p) (vars 0 k) (Var_trm (k + 3)) (Var_trm (k + 2))) || (is_free_in_trm z (@Var_trm L_arith (k + 3)) || is_free_in_trm z (@Var_trm L_arith k)) = false).
      rewrite !orb_false_iff. splits.
      * eapply reloc_frm_fresh with (k := k).
        { eapply cert_frm_fresh. }
        { eapply length_vars. }
        { intros t IN. rewrite in_app_iff in IN. destruct IN as [IN | IN].
          - eapply vars_fresh with (a := 0) (k := k); [lia | exact IN].
          - simpl in IN. destruct IN as [EQ | [EQ | IN]]; [subst t | subst t | contradiction IN]; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
        }
      * rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
      * rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
Qed.

Lemma repr_frm_fresh (k : nat) (p : MuRec k) (z : ivar)
  (OUTSIDE : k < z)
  : is_free_in_frm z (repr_frm p) = false.
Proof.
  destruct (Nat.eq_dec z (S k)) as [EQ | NE].
  - subst z. unfold repr_frm. eapply Exs_bound_closed.
  - unfold repr_frm, Exs_frm. change ((is_free_in_frm z (cert_frm p) || is_free_in_frm z (unique_frm p)) && negb (z =? S k) = false).
    rewrite cert_frm_fresh by lia. rewrite unique_frm_fresh by lia. reflexivity.
Qed.

Lemma repr_frm_free (k : nat) (p : MuRec k) (z : ivar)
  (FREE : is_free_in_frm z (repr_frm p) = true)
  : z <= k.
Proof.
  destruct (le_dec z k) as [LE | GT]; [exact LE | ].
  rewrite repr_frm_fresh in FREE by lia. discriminate FREE.
Qed.

(** The graph is always the original representation formula. The list of
    arguments supplies its free input slots and its final output slot. *)
Definition program_at (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith) : frm L_arith :=
  subst_frm (list_subst (ins ++ [out])) (repr_frm p).

#[global] Arguments program_at {k} (p) (ins) (out).

Lemma program_at_subst (k : nat) (p : MuRec k) (s : subst L_arith) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  : subst_frm s (program_at p ins out) = program_at p (map (subst_trm s) ins) (subst_trm s out).
Proof.
  unfold program_at. rewrite subst_list_template.
  - rewrite map_app. reflexivity.
  - intros z FREE. obtain LE with FREE by repr_frm_free. rewrite length_app, LEN. simpl. lia.
Qed.

Lemma program_at_fresh (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith) (z : ivar)
  (LEN : length ins = k)
  (FRESH : Forall (fun t : trm L_arith => is_free_in_trm z t = false) ins)
  (FRESH' : is_free_in_trm z out = false)
  : is_free_in_frm z (program_at p ins out) = false.
Proof.
  unfold program_at. eapply list_template_fresh.
  - intros x FREE. obtain LE with FREE by repr_frm_free. rewrite length_app, LEN. simpl. lia.
  - rewrite Forall_app. split; [exact FRESH | ]. econs; [exact FRESH' | econs].
Qed.

Lemma program_at_cong (k : nat) (p : MuRec k) (Gamma : ensemble (frm L_arith)) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (out : trm L_arith) (out' : trm L_arith)
  (LEN : length ins = k)
  (LEN' : length ins' = k)
  (EQUAL : forall z : ivar, z < k -> Gamma ⊢ Eqn_frm (nth z ins Zero) (nth z ins' Zero))
  (EQUAL' : Gamma ⊢ Eqn_frm out out')
  : Gamma ⊢ Imp_frm (program_at p ins out) (program_at p ins' out').
Proof.
  unfold program_at. eapply proves_scoped_subst_eqn with (n := S k).
  - intros z FREE. obtain LE with FREE by repr_frm_free. lia.
  - intros z LT. unfold list_subst. destruct (lt_dec z k) as [LT' | GE].
    + rewrite !app_nth1 by lia.
      rewrite nth_indep with (l := ins) (d' := Zero) by lia.
      rewrite nth_indep with (l := ins') (d' := Zero) by lia.
      eapply EQUAL. exact LT'.
    + assert (EQ : z = k) by lia. subst z.
      rewrite !app_nth2 by lia. rewrite LEN, LEN', Nat.sub_diag. exact EQUAL'.
Qed.

Theorem PA_program_functional (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith) (out' : trm L_arith)
  (LEN : length ins = k)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (program_at p ins out) (Imp_frm (program_at p ins out') (Eqn_frm out out')).
Proof.
  assert (SAME : forall z : ivar, z < k -> list_subst (ins ++ [out]) z = list_subst (ins ++ [out']) z).
  { intros z LT. unfold list_subst. rewrite !app_nth1 by lia. reflexivity. }
  pose proof (repr_frm_functional k p (list_subst (ins ++ [out])) (list_subst (ins ++ [out'])) SAME) as FUNCTIONAL.
  assert (OUT : list_subst (ins ++ [out]) k = out).
  { unfold list_subst. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity. }
  assert (OUT' : list_subst (ins ++ [out']) k = out').
  { unfold list_subst. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity. }
  rewrite OUT, OUT' in FUNCTIONAL. eapply PA_from_Q. exact FUNCTIONAL.
Qed.

Lemma PA_program_intro (ps : list (frm L_arith)) (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith)
  (LEN : length ins = k)
  (CERT : PA_context ps ⊢ reloc_frm (cert_frm p) ins out bnd)
  : PA_context ps ⊢ program_at p ins out.
Proof.
  unfold program_at. eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_repr_cert].
  - eapply for_Exs_subst_I with (t := bnd).
    rewrite cert_list_bound by exact LEN. exact CERT.
Qed.

Lemma PA_program_case (ps : list (frm L_arith)) (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith) (C : frm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at p ins out)
  (CASE : forall bnd : trm L_arith, PA_context (reloc_frm (cert_frm p) ins out bnd :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := list_subst (ins ++ [out])) (x := S k) (p := cert_frm p).
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_repr_cert].
    + exact PROVE.
  - intros bnd. rewrite cert_list_bound by exact LEN. eapply CASE.
Qed.

Theorem PA_program_succ (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Iff_frm (program_at MR_succ [t] t') (Eqn_frm t' (Succ t)).
Proof.
  eapply BiconditionalI.
  - change (PA_context [program_at MR_succ [t] t'] ⊢ Eqn_frm t' (Succ t)).
    eapply PA_program_case with (p := MR_succ) (ins := [t]) (out := t'); [reflexivity | eapply proves_insert_hyp | ].
    intros bnd. eapply ConjunctionE2. eapply proves_insert_hyp.
  - change (PA_context [Eqn_frm t' (Succ t)] ⊢ program_at MR_succ [t] t').
    eapply PA_program_intro with (bnd := t'); [reflexivity | ]. eapply ConjunctionI.
    + eapply proves_insert. eapply PA_le_refl with (t := t').
    + eapply proves_insert_hyp.
Qed.

Theorem PA_program_zero (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Iff_frm (program_at MR_zero [] t) (Eqn_frm t Zero).
Proof.
  eapply BiconditionalI.
  - change (PA_context [program_at MR_zero [] t] ⊢ Eqn_frm t Zero).
    eapply PA_program_case with (p := MR_zero) (ins := []) (out := t); [reflexivity | eapply proves_insert_hyp | ].
    intros bnd. eapply ConjunctionE2. eapply proves_insert_hyp.
  - change (PA_context [Eqn_frm t Zero] ⊢ program_at MR_zero [] t).
    eapply PA_program_intro with (bnd := t); [reflexivity | ]. eapply ConjunctionI.
    + eapply proves_insert. eapply PA_le_refl with (t := t).
    + eapply proves_insert_hyp.
Qed.

Lemma cert_proj_at (k : nat) (i : Fin.t k) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith)
  (LEN : length ins = k)
  : reloc_frm (cert_frm (MR_proj i)) ins out bnd = Con_frm (Le out bnd) (Eqn_frm out (nth (Fin.evalFin i) ins Zero)).
Proof.
  pose proof (Fin.Fin_evalFin_lt i) as LT.
  unfold reloc_frm. change (Con_frm (Le (list_subst (ins ++ [out; bnd]) k) (list_subst (ins ++ [out; bnd]) (S k))) (Eqn_frm (list_subst (ins ++ [out; bnd]) k) (list_subst (ins ++ [out; bnd]) (Fin.evalFin i))) = Con_frm (Le out bnd) (Eqn_frm out (nth (Fin.evalFin i) ins Zero))).
  unfold list_subst. rewrite app_nth2 with (n := k) by lia.
  rewrite app_nth2 with (n := S k) by lia. rewrite app_nth1 by lia.
  rewrite LEN, Nat.sub_diag. replace (S k - k) with 1 by lia.
  rewrite nth_indep with (l := ins) (d' := Zero) by lia. reflexivity.
Qed.

Theorem PA_program_proj (k : nat) (i : Fin.t k) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  : FolTheory.ofTheory PA_rec ⊢ Iff_frm (program_at (MR_proj i) ins out) (Eqn_frm out (nth (Fin.evalFin i) ins Zero)).
Proof.
  eapply BiconditionalI.
  - change (PA_context [program_at (MR_proj i) ins out] ⊢ Eqn_frm out (nth (Fin.evalFin i) ins Zero)).
    eapply PA_program_case with (p := MR_proj i) (ins := ins) (out := out); [exact LEN | eapply proves_insert_hyp | ].
    intros bnd. rewrite cert_proj_at by exact LEN. eapply ConjunctionE2. eapply proves_insert_hyp.
  - change (PA_context [Eqn_frm out (nth (Fin.evalFin i) ins Zero)] ⊢ program_at (MR_proj i) ins out).
    eapply PA_program_intro with (bnd := out); [exact LEN | ].
    rewrite cert_proj_at by exact LEN. eapply ConjunctionI.
    + eapply proves_insert. eapply PA_le_refl.
    + eapply proves_insert_hyp.
Qed.

Lemma repr_list_output (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  : subst_frm (cons_subst k out (list_subst ins)) (repr_frm p) = program_at p ins out.
Proof.
  unfold program_at. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  obtain LE with FREE by repr_frm_free. destruct (Nat.eq_dec z k) as [EQ | NE].
  - subst z. rewrite cons_subst_same. unfold list_subst. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity.
  - rewrite cons_subst_other by exact NE. unfold list_subst. rewrite app_nth1 by lia. reflexivity.
Qed.

Theorem PA_program_total_case (ps : list (frm L_arith)) (k : nat) (p : PrimRec k) (ins : list (trm L_arith)) (C : frm L_arith)
  (LEN : length ins = k)
  (CASE : forall out : trm L_arith, PA_context (program_at (fromPrimRec p) ins out :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := list_subst ins) (x := k) (p := repr_frm (fromPrimRec p)).
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_fromPrimRec_total].
  - intros out. rewrite repr_list_output by exact LEN. eapply CASE.
Qed.

Theorem PA_program_primRec_zero (ps : list (frm L_arith)) (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at g ins out)
  : PA_context ps ⊢ program_at (MR_primRec g h) (Zero :: ins) out.
Proof.
  eapply PA_program_case with (p := g) (ins := ins) (out := out); [exact LEN | exact PROVE | ].
  intros bnd. assert (LEN' : length (Zero :: ins) = S k).
  { simpl. lia. }
  eapply PA_program_intro with (bnd := bnd); [exact LEN' | ].
  unfold reloc_frm. eapply PA_cert_primRec_zero with (s := list_subst (ins ++ [out; bnd])).
  - intros z LT. unfold list_subst. simpl. eapply nth_indep. rewrite length_app, LEN. simpl. lia.
  - unfold list_subst. simpl. eapply nth_indep. rewrite length_app, LEN. simpl. lia.
  - unfold list_subst. simpl. eapply nth_indep. rewrite length_app, LEN. simpl. lia.
  - reflexivity.
  - eapply proves_insert_hyp.
Qed.

Theorem PA_program_primRec_succ (ps : list (frm L_arith)) (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (ins : list (trm L_arith)) (n : trm L_arith) (out : trm L_arith) (out' : trm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (MR_primRec g h) (n :: ins) out)
  (PROVE' : PA_context ps ⊢ program_at h (n :: out :: ins) out')
  : PA_context ps ⊢ program_at (MR_primRec g h) (Succ n :: ins) out'.
Proof.
  assert (LEN' : length (n :: ins) = S k).
  { simpl. lia. }
  eapply PA_program_case with (p := MR_primRec g h) (ins := n :: ins) (out := out); [exact LEN' | exact PROVE | ].
  intros bnd. eapply PA_program_case with (p := h) (ins := n :: out :: ins) (out := out').
  - simpl. lia.
  - eapply proves_insert. exact PROVE'.
  - intros bnd'. unfold program_at. eapply BiconditionalE2.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_repr_cert].
    + eapply PA_cert_primRec_succ with (s := list_subst ((n :: ins) ++ [out; bnd])) (r := list_subst ((n :: out :: ins) ++ [out'; bnd'])).
      * reflexivity.
      * unfold list_subst. simpl. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity.
      * intros z LT. unfold list_subst. simpl. rewrite !app_nth1 by lia. eapply nth_indep. lia.
      * reflexivity.
      * intros z LT. unfold list_subst. simpl. rewrite !app_nth1 by lia. reflexivity.
      * unfold list_subst. simpl. rewrite !app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert_hyp.
Qed.

Lemma program_at_output (Gamma : ensemble (frm L_arith)) (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith) (out' : trm L_arith)
  (LEN : length ins = k)
  (EQ : Gamma ⊢ Eqn_frm out out')
  (PROVE : Gamma ⊢ program_at p ins out)
  : Gamma ⊢ program_at p ins out'.
Proof.
  eapply ImplicationE; [ | exact PROVE]. eapply program_at_cong; [exact LEN | exact LEN | | exact EQ].
  intros z LT. eapply EquationI.
Qed.

(** ** Composition *)

(** The existing list of programs supplies one graph conjunct for each
    intermediate value of a composition. *)
Fixpoint programs_at (k : nat) (m : nat) (gs : MuRecs k m) (ins : list (trm L_arith)) (outs : list (trm L_arith)) {struct gs} : frm L_arith :=
  match gs with
  | MRs_nil => Eqn_frm Zero Zero
  | MRs_cons g gs' => Con_frm (program_at g ins (hd Zero outs)) (programs_at _ _ gs' ins (tl outs))
  end.

#[global] Arguments programs_at {k} {m} (gs) (ins) (outs).

Lemma subst_vars_map (s : subst L_arith) (a : nat) (k : nat)
  : map (subst_trm s) (vars a k) = map s (seq a k).
Proof.
  unfold vars. rewrite map_map. eapply map_ext. intros z. eapply subst_trm_Var.
Qed.

Lemma subst_vars_eq (s : subst L_arith) (a : nat) (k : nat) (ts : list (trm L_arith))
  (LEN : length ts = k)
  (VALUES : forall z : nat, z < k -> s (a + z) = nth z ts Zero)
  : map (subst_trm s) (vars a k) = ts.
Proof.
  rewrite subst_vars_map. eapply nth_ext with (d := s a) (d' := Zero).
  - rewrite length_map, length_seq. symmetry. exact LEN.
  - intros z LT. rewrite length_map, length_seq in LT. rewrite map_nth, seq_nth by exact LT. eapply VALUES. exact LT.
Qed.

Lemma certs_programs (k : nat) (m : nat) (gs : MuRecs k m) (ps : list (frm L_arith)) (s : subst L_arith) (ins : list (trm L_arith)) (off : nat) (bnd : nat)
  (LEN : length ins = k)
  (INPUTS : forall z : nat, z < k -> s z = nth z ins Zero)
  (CERT : PA_context ps ⊢ subst_frm s (certs_frm gs off bnd))
  : PA_context ps ⊢ programs_at gs ins (map s (seq off m)).
Proof.
  revert off bnd CERT. induction gs as [k | k m g gs IH]; intros off bnd CERT.
  - eapply EquationI.
  - simpl programs_at. eapply ConjunctionI.
    + eapply PA_program_intro with (bnd := s bnd); [exact LEN | ].
      assert (EQ : map (subst_trm s) (vars 0 k) = ins).
      { eapply subst_vars_eq; [exact LEN | ]. intros z LT. simpl. eapply INPUTS. exact LT. }
      replace (reloc_frm (cert_frm g) ins (s off) (s bnd)) with (subst_frm s (reloc_frm (cert_frm g) (vars 0 k) (Var_trm off) (Var_trm bnd))).
      * eapply ConjunctionE1. exact CERT.
      * rewrite cert_reloc_subst by eapply length_vars. rewrite EQ. repeat rewrite subst_trm_Var. reflexivity.
    + eapply IH; [exact LEN | exact INPUTS | ]. eapply ConjunctionE2. exact CERT.
Qed.

Lemma PA_programs_case (k : nat) (m : nat) (gs : MuRecs k m) (ps : list (frm L_arith)) (s : subst L_arith) (ins : list (trm L_arith)) (outs : list (trm L_arith)) (off : nat) (bnd : nat) (C : frm L_arith)
  (LEN : length ins = k)
  (LEN' : length outs = m)
  (INPUTS : forall z : nat, z < k -> s z = nth z ins Zero)
  (OUTPUTS : forall z : nat, z < m -> s (off + z) = nth z outs Zero)
  (BEFORE : k <= bnd)
  (SEPARATE : off + m <= bnd)
  (PROVE : PA_context ps ⊢ programs_at gs ins outs)
  (CASE : PA_subst_case ps (seq bnd m) s (certs_frm gs off bnd) C)
  : PA_context ps ⊢ C.
Proof.
  revert ps s outs off bnd LEN' INPUTS OUTPUTS BEFORE SEPARATE PROVE CASE.
  induction gs as [k | k m g gs IH]; intros ps s outs off bnd LEN' INPUTS OUTPUTS BEFORE SEPARATE PROVE CASE.
  - eapply CASE with (ps' := ps) (r := s).
    + intros q IN. exact IN.
    + intros z _. reflexivity.
    + eapply EquationI.
  - destruct outs as [ | out outs]; simpl in LEN'; [lia | ].
    eapply PA_program_case with (p := g) (ins := ins) (out := out); [exact LEN | | ].
    + eapply ConjunctionE1. exact PROVE.
    + intros b. set (s' := cons_subst bnd b s).
      eapply IH with (s := s') (outs := outs) (off := S off) (bnd := S bnd).
      * exact LEN.
      * lia.
      * intros z LT. unfold s'. rewrite cons_subst_other by lia. eapply INPUTS. exact LT.
      * intros z LT. unfold s'. rewrite cons_subst_other by lia. replace (S off + z) with (off + S z) by lia. eapply OUTPUTS. lia.
      * lia.
      * lia.
      * eapply proves_insert. eapply ConjunctionE2. exact PROVE.
      * intros ps' EXTENDS r OUTSIDE CERTS.
        assert (INPUTS' : forall z : nat, z < k -> r z = nth z ins Zero).
        { intros z LT. assert (OUT : ~ In z (seq (S bnd) m)).
          { rewrite in_seq. lia. }
          rewrite OUTSIDE by exact OUT. unfold s'. rewrite cons_subst_other by lia. eapply INPUTS. exact LT.
        }
        assert (OUTPUT : r off = out).
        { assert (OUT : ~ In off (seq (S bnd) m)).
          { rewrite in_seq. lia. }
          rewrite OUTSIDE by exact OUT. unfold s'. rewrite cons_subst_other by lia.
          assert (LT : 0 < S m) by lia. pose proof (OUTPUTS 0 LT) as EQ. rewrite Nat.add_0_r in EQ. exact EQ.
        }
        assert (BOUND : r bnd = b).
        { assert (OUT : ~ In bnd (seq (S bnd) m)).
          { rewrite in_seq. lia. }
          rewrite OUTSIDE by exact OUT. unfold s'. eapply cons_subst_same.
        }
        assert (HEAD : PA_context ps' ⊢ subst_frm r (reloc_frm (cert_frm g) (vars 0 k) (Var_trm off) (Var_trm bnd))).
        { rewrite cert_reloc_subst by eapply length_vars. repeat rewrite subst_trm_Var. rewrite OUTPUT, BOUND.
          assert (EQ : map (subst_trm r) (vars 0 k) = ins).
          { eapply subst_vars_eq; [exact LEN | ]. intros z LT. simpl. eapply INPUTS'. exact LT. }
          rewrite EQ. eapply extend_proves; [exact EXTENDS | eapply proves_insert_hyp].
        }
        eapply CASE with (r := r).
        { intros q IN. eapply EXTENDS. simpl. rewrite E.in_insert_iff. right. exact IN. }
        { intros z OUTSIDE'. rewrite OUTSIDE.
          - unfold s'. rewrite cons_subst_other; [reflexivity | ]. rewrite in_seq in OUTSIDE'. lia.
          - rewrite in_seq in OUTSIDE' |- *. lia.
        }
        { eapply ConjunctionI; [exact HEAD | exact CERTS]. }
Qed.

Lemma program_at_matches (k : nat) (p : MuRec k) (s : subst L_arith) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  (INPUTS : forall z : nat, z < k -> s z = nth z ins Zero)
  (OUTPUT : s k = out)
  : subst_frm s (repr_frm p) = program_at p ins out.
Proof.
  unfold program_at. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  obtain LE with FREE by repr_frm_free. unfold list_subst. destruct (lt_dec z k) as [LT | GE].
  - rewrite app_nth1 by lia. rewrite nth_indep with (d' := Zero) by lia. eapply INPUTS. exact LT.
  - assert (EQ : z = k) by lia. subst z. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. exact OUTPUT.
Qed.

Theorem PA_program_compose_intro (k : nat) (m : nat) (gs : MuRecs k m) (h : MuRec m) (ps : list (frm L_arith)) (ins : list (trm L_arith)) (mids : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  (LEN' : length mids = m)
  (PROVES : PA_context ps ⊢ programs_at gs ins mids)
  (PROVE : PA_context ps ⊢ program_at h mids out)
  : PA_context ps ⊢ program_at (MR_compose gs h) ins out.
Proof.
  set (s := list_subst (ins ++ [out; Zero] ++ mids)).
  assert (INPUTS : forall z : nat, z < k -> s z = nth z ins Zero).
  { intros z LT. unfold s, list_subst. rewrite app_nth1 by lia. eapply nth_indep. lia. }
  assert (OUTPUT : s k = out).
  { unfold s, list_subst. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity. }
  assert (OUTPUTS : forall z : nat, z < m -> s (k + 2 + z) = nth z mids Zero).
  { intros z LT. unfold s, list_subst. rewrite app_nth2 by lia. rewrite LEN.
    replace (k + 2 + z - k) with (S (S z)) by lia. simpl nth. eapply nth_indep. lia.
  }
  eapply PA_programs_case with (s := s) (ins := ins) (outs := mids) (off := k + 2) (bnd := k + 2 + m) (gs := gs); try exact LEN; try exact LEN'; try exact INPUTS; try exact OUTPUTS; try exact PROVES; try lia.
  intros ps' EXTENDS r OUTSIDE CERTS.
  eapply PA_program_case with (p := h) (ins := mids) (out := out); [exact LEN' | | ].
  - eapply extend_proves; [exact EXTENDS | exact PROVE].
  - intros b. set (r' := cons_subst (k + 2 + 2 * m) b r).
    assert (CERTS' : PA_context (reloc_frm (cert_frm h) mids out b :: ps') ⊢ subst_frm r' (certs_frm gs (k + 2) (k + 2 + m))).
    { assert (EQ : subst_frm r' (certs_frm gs (k + 2) (k + 2 + m)) = subst_frm r (certs_frm gs (k + 2) (k + 2 + m))).
      { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. unfold r'. eapply cons_subst_other.
        intros EQ. subst z. rewrite certs_frm_fresh in FREE by lia. discriminate FREE.
      }
      rewrite EQ. eapply proves_insert. exact CERTS.
    }
    assert (MIDS : map (subst_trm r') (vars (k + 2) m) = mids).
    { eapply subst_vars_eq; [exact LEN' | ]. intros z LT. unfold r'. rewrite cons_subst_other by lia.
      assert (OUT : ~ In (k + 2 + z) (seq (k + 2 + m) m)).
      { rewrite in_seq. lia. }
      rewrite OUTSIDE by exact OUT. eapply OUTPUTS. exact LT.
    }
    assert (OUT : r' k = out).
    { unfold r'. rewrite cons_subst_other by lia.
      assert (OUT : ~ In k (seq (k + 2 + m) m)).
      { rewrite in_seq. lia. }
      rewrite OUTSIDE by exact OUT. exact OUTPUT.
    }
    assert (CERT : PA_context (reloc_frm (cert_frm h) mids out b :: ps') ⊢ subst_frm r' (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
    { rewrite cert_reloc_subst by eapply length_vars. repeat rewrite subst_trm_Var. rewrite MIDS, OUT. unfold r'. rewrite cons_subst_same. eapply proves_insert_hyp. }
    rewrite <- program_at_matches with (s := s); [ | exact LEN | exact INPUTS | exact OUTPUT].
    eapply BiconditionalE2.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_repr_cert].
    + eapply PA_cert_compose_intro with (r := r'); [eapply PA_context_extends | | exact CERTS' | exact CERT].
      intros z OUTSIDE'. unfold r'. rewrite cons_subst_other.
      * eapply OUTSIDE. rewrite in_seq in OUTSIDE' |- *. lia.
      * rewrite in_seq in OUTSIDE'. lia.
Qed.

Theorem PA_program_compose_case (k : nat) (m : nat) (gs : MuRecs k m) (h : MuRec m) (ps : list (frm L_arith)) (ins : list (trm L_arith)) (out : trm L_arith) (C : frm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (MR_compose gs h) ins out)
  (CASE : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall mids : list (trm L_arith), length mids = m -> PA_context ps' ⊢ programs_at gs ins mids -> PA_context ps' ⊢ program_at h mids out -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_case with (p := MR_compose gs h) (ins := ins) (out := out); [exact LEN | exact PROVE | ]. intros b.
  set (s := list_subst (ins ++ [out; b])).
  eapply PA_bounded_Exs_many_subst_case with (ys := seq (k + 2) (2 * m + 1)) (s := s) (t := Succ (Var_trm (S k))) (p := Con_frm (certs_frm gs (k + 2) (k + 2 + m)) (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
  - eapply ConjunctionE2. eapply proves_insert_hyp.
  - intros ps' EXTENDS r OUTSIDE BODY. set (mids := map r (seq (k + 2) m)).
    assert (LEN' : length mids = m).
    { unfold mids. rewrite length_map, length_seq. reflexivity. }
    assert (INPUTS : forall z : nat, z < k -> r z = nth z ins Zero).
    { intros z LT. rewrite OUTSIDE.
      - unfold s, list_subst. rewrite app_nth1 by lia. eapply nth_indep. lia.
      - rewrite in_seq. lia.
    }
    assert (OUTPUT : r k = out).
    { rewrite OUTSIDE.
      - unfold s, list_subst. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity.
      - rewrite in_seq. lia.
    }
    eapply CASE with (mids := mids).
    + intros q IN. eapply EXTENDS. simpl. rewrite E.in_insert_iff. right. exact IN.
    + exact LEN'.
    + eapply certs_programs with (s := r) (off := k + 2) (bnd := k + 2 + m); [exact LEN | exact INPUTS | ]. eapply ConjunctionE1. exact BODY.
    + eapply PA_program_intro with (bnd := r (k + 2 + 2 * m)); [exact LEN' | ].
      replace (reloc_frm (cert_frm h) mids out (r (k + 2 + 2 * m))) with (subst_frm r (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
      * eapply ConjunctionE2. exact BODY.
      * rewrite cert_reloc_subst by eapply length_vars. rewrite subst_vars_map. repeat rewrite subst_trm_Var. rewrite OUTPUT. reflexivity.
Qed.

(** ** Program arithmetic *)

Lemma PA_program_succ_value (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ program_at MR_succ [t] (Succ t).
Proof.
  eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_succ].
  - eapply EquationI.
Qed.

Lemma PA_program_zero_value (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at MR_zero [] Zero.
Proof.
  eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_zero].
  - eapply EquationI.
Qed.

Lemma PA_program_proj_value (ps : list (frm L_arith)) (k : nat) (i : Fin.t k) (ins : list (trm L_arith))
  (LEN : length ins = k)
  : PA_context ps ⊢ program_at (MR_proj i) ins (nth (Fin.evalFin i) ins Zero).
Proof.
  eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj. exact LEN.
  - eapply EquationI.
Qed.

(** These aliases retain the actual programs built by PrimRec2. Their
    constructor equations follow their syntax without using external function specifications. *)
Definition const_program (n : nat) (c : nat) : MuRec n :=
  fromPrimRec (isPR_program (isPR_const n c)).

Corollary const_program_zero (n : nat)
  : const_program n 0 = MR_compose (@MRs_nil n) MR_zero.
Proof.
  reflexivity.
Qed.

Corollary const_program_succ (n : nat) (c : nat)
  : const_program n (S c) = MR_compose (MRs_cons (const_program n c) (@MRs_nil n)) MR_succ.
Proof.
  unfold const_program. simpl isPR_const. destruct (isPR_const n c). reflexivity.
Qed.

Lemma PA_program_const_value (ps : list (frm L_arith)) (k : nat) (c : nat) (ins : list (trm L_arith))
  (LEN : length ins = k)
  : PA_context ps ⊢ program_at (const_program k c) ins (numeral c).
Proof.
  induction c as [ | c IH].
  - rewrite const_program_zero. eapply PA_program_compose_intro with (mids := []); [exact LEN | reflexivity | | ].
    + eapply EquationI.
    + eapply PA_program_zero_value.
  - rewrite const_program_succ. eapply PA_program_compose_intro with (mids := [numeral c]); [exact LEN | reflexivity | | ].
    + eapply ConjunctionI; [exact IH | eapply EquationI].
    + eapply PA_program_succ_value.
Qed.

Definition add_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_add).

Corollary add_program_equation
  : add_program = MR_primRec (MR_proj FZ) (MR_compose (MRs_cons (MR_proj (FS FZ)) (@MRs_nil 3)) MR_succ).
Proof.
  reflexivity.
Qed.

Lemma PA_program_add
  : FolTheory.ofTheory PA_rec ⊢ program_at add_program [Var_trm 0; Var_trm 1] (Plus (Var_trm 0) (Var_trm 1)).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite program_at_subst by reflexivity.
    change (PA_context [] ⊢ program_at add_program [Zero; Var_trm 1] (Plus Zero (Var_trm 1))).
    eapply program_at_output with (out := Var_trm 1); [reflexivity | | ].
    + eapply proves_symmetry. eapply PA_zero_add.
    + rewrite add_program_equation. eapply PA_program_primRec_zero; [reflexivity | ].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
  - rewrite program_at_subst by reflexivity.
    set (ps := [program_at add_program [Var_trm 0; Var_trm 1] (Plus (Var_trm 0) (Var_trm 1))]).
    change (PA_context ps ⊢ program_at add_program [Succ (Var_trm 0); Var_trm 1] (Plus (Succ (Var_trm 0)) (Var_trm 1))).
    eapply program_at_output with (out := Succ (Plus (Var_trm 0) (Var_trm 1))); [reflexivity | | ].
    + eapply proves_symmetry. eapply proves_insert. eapply PA_add_succ_l.
    + rewrite add_program_equation. eapply PA_program_primRec_succ with (out := Plus (Var_trm 0) (Var_trm 1)); [reflexivity | | ].
      * rewrite <- add_program_equation. unfold ps. eapply proves_insert_hyp.
      * eapply PA_program_compose_intro with (mids := [Plus (Var_trm 0) (Var_trm 1)]); [reflexivity | reflexivity | | ].
        { eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
        { eapply PA_program_succ_value. }
Qed.

Lemma PA_program_add_value (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_add)) [t; t'] (Plus t t').
Proof.
  eapply extend_proves; [eapply PA_context_extends | ].
  pose proof PA_program_add as ADD.
  pose proof (PA_substitutivity (cons_subst 0 t (one_subst 1 t')) _ ADD) as INST.
  rewrite program_at_subst in INST by reflexivity. exact INST.
Qed.

Definition mul_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_mul).

Corollary mul_program_equation
  : mul_program = MR_primRec (const_program 1 0) (MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj (FS (FS FZ))) (@MRs_nil 3))) add_program).
Proof.
  reflexivity.
Qed.

Lemma PA_program_mul
  : FolTheory.ofTheory PA_rec ⊢ program_at mul_program [Var_trm 0; Var_trm 1] (Mult (Var_trm 0) (Var_trm 1)).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite program_at_subst by reflexivity.
    change (PA_context [] ⊢ program_at mul_program [Zero; Var_trm 1] (Mult Zero (Var_trm 1))).
    eapply program_at_output with (out := Zero); [reflexivity | | ].
    + eapply proves_symmetry. eapply PA_zero_mul.
    + rewrite mul_program_equation. eapply PA_program_primRec_zero; [reflexivity | ].
      eapply PA_program_const_value with (c := 0). reflexivity.
  - rewrite program_at_subst by reflexivity.
    set (ps := [program_at mul_program [Var_trm 0; Var_trm 1] (Mult (Var_trm 0) (Var_trm 1))]).
    change (PA_context ps ⊢ program_at mul_program [Succ (Var_trm 0); Var_trm 1] (Mult (Succ (Var_trm 0)) (Var_trm 1))).
    eapply program_at_output with (out := Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 1)); [reflexivity | | ].
    + eapply proves_symmetry. eapply proves_insert. eapply PA_mul_succ_l.
    + rewrite mul_program_equation. eapply PA_program_primRec_succ with (out := Mult (Var_trm 0) (Var_trm 1)); [reflexivity | | ].
      * rewrite <- mul_program_equation. unfold ps. eapply proves_insert_hyp.
      * eapply PA_program_compose_intro with (mids := [Mult (Var_trm 0) (Var_trm 1); Var_trm 1]); [reflexivity | reflexivity | | ].
        { eapply ConjunctionI.
          - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
          - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
        }
        { eapply PA_program_add_value. }
Qed.

Lemma PA_program_mul_value (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_mul)) [t; t'] (Mult t t').
Proof.
  eapply extend_proves; [eapply PA_context_extends | ].
  pose proof PA_program_mul as MUL.
  pose proof (PA_substitutivity (cons_subst 0 t (one_subst 1 t')) _ MUL) as INST.
  rewrite program_at_subst in INST by reflexivity. exact INST.
Qed.

Definition pred_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_pred).

Corollary pred_program_equation
  : pred_program = MR_primRec (const_program 0 0) (MR_proj FZ).
Proof.
  reflexivity.
Qed.

Lemma PA_program_pred_zero (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at pred_program [Zero] Zero.
Proof.
  rewrite pred_program_equation. eapply PA_program_primRec_zero with (ins := []); [reflexivity | ].
  eapply PA_program_const_value with (c := 0). reflexivity.
Qed.

Lemma PA_program_pred_succ (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ program_at pred_program [Succ t] t.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_pred) (ins := [t]); [reflexivity | ].
  intros out. rewrite pred_program_equation.
  eapply PA_program_primRec_succ with (ins := []) (out := out); [reflexivity | | ].
  - rewrite <- pred_program_equation. eapply proves_insert_hyp.
  - eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Definition if0_program : MuRec 3 :=
  fromPrimRec (isPR_program isPR3_if0).

Corollary if0_program_equation
  : if0_program = MR_primRec (MR_proj FZ) (MR_proj (FS (FS (FS FZ)))).
Proof.
  reflexivity.
Qed.

Lemma PA_program_if0_zero (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ program_at if0_program [Zero; t; t'] t.
Proof.
  rewrite if0_program_equation. eapply PA_program_primRec_zero with (ins := [t; t']); [reflexivity | ].
  eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_program_if0_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : PA_context ps ⊢ program_at if0_program [Succ t; t'; t''] t''.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR3_if0) (ins := [t; t'; t'']); [reflexivity | ].
  intros out. rewrite if0_program_equation.
  eapply PA_program_primRec_succ with (ins := [t'; t'']) (out := out); [reflexivity | | ].
  - rewrite <- if0_program_equation. eapply proves_insert_hyp.
  - eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
Qed.

Definition ltb_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_ltb).

Lemma program_binary_transport (Gamma : ensemble (frm L_arith)) (p : MuRec 2) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (out : trm L_arith)
  (EQ : Gamma ⊢ Eqn_frm t t')
  (EQ' : Gamma ⊢ Eqn_frm u u')
  (PROVE : Gamma ⊢ program_at p [t; u] out)
  : Gamma ⊢ program_at p [t'; u'] out.
Proof.
  eapply ImplicationE; [ | exact PROVE]. eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
  intros z LT. destruct z as [ | [ | z]]; [exact EQ | exact EQ' | lia].
Qed.

Definition sub_loop_program : MuRec 2 :=
  MR_primRec (MR_proj FZ) (MR_compose (MRs_cons (MR_proj (FS FZ)) (@MRs_nil 3)) pred_program).

Definition sub_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_sub).

Corollary sub_program_equation
  : sub_program = MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) (@MRs_nil 2))) sub_loop_program.
Proof.
  reflexivity.
Qed.

Lemma PA_sub_loop_zero (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ program_at sub_loop_program [Zero; t] t.
Proof.
  unfold sub_loop_program. eapply PA_program_primRec_zero; [reflexivity | ].
  eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_sub_loop_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (out : trm L_arith) (out' : trm L_arith)
  (PROVE : PA_context ps ⊢ program_at sub_loop_program [t; t'] out)
  (PROVE' : PA_context ps ⊢ program_at pred_program [out] out')
  : PA_context ps ⊢ program_at sub_loop_program [Succ t; t'] out'.
Proof.
  unfold sub_loop_program. eapply PA_program_primRec_succ with (out := out); [reflexivity | exact PROVE | ].
  eapply PA_program_compose_intro with (mids := [out]); [reflexivity | reflexivity | | exact PROVE'].
  eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS FZ). reflexivity.
Qed.

Lemma PA_sub_loop_cancel
  : FolTheory.ofTheory PA_rec ⊢ All_frm 1 (program_at sub_loop_program [Var_trm 0; Plus (Var_trm 0) (Var_trm 1)] (Var_trm 1)).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite subst_All_fresh_alpha with (x := 0) (y := 1) by easy.
    rewrite program_at_subst by reflexivity. eapply for_All_I.
    + intros p IN. eapply GodelRosser.ofTheory_closed. exact IN.
    + change (PA_context [] ⊢ program_at sub_loop_program [Zero; Plus Zero (Var_trm 1)] (Var_trm 1)).
      eapply program_at_output with (out := Plus Zero (Var_trm 1)); [reflexivity | eapply PA_zero_add | eapply PA_sub_loop_zero].
  - rewrite subst_All_fresh_alpha with (x := 0) (y := 1) by easy.
    rewrite program_at_subst by reflexivity. eapply for_All_I.
    + intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst p. rewrite is_free_in_frm_unfold, Nat.eqb_refl, andb_false_r. reflexivity.
      * eapply GodelRosser.ofTheory_closed. exact IN.
    + set (ps := [All_frm 1 (program_at sub_loop_program [Var_trm 0; Plus (Var_trm 0) (Var_trm 1)] (Var_trm 1))]).
      change (PA_context ps ⊢ program_at sub_loop_program [Succ (Var_trm 0); Plus (Succ (Var_trm 0)) (Var_trm 1)] (Var_trm 1)).
      eapply PA_sub_loop_succ with (out := Succ (Var_trm 1)); [ | eapply PA_program_pred_succ].
      eapply program_binary_transport with (t := Var_trm 0) (u := Plus (Var_trm 0) (Succ (Var_trm 1))).
      * eapply EquationI.
      * eapply proves_transitivity with (t2 := Succ (Plus (Var_trm 0) (Var_trm 1))).
        { eapply proves_insert. eapply PA_from_Q. eapply Q4_inst. }
        { eapply proves_symmetry. eapply proves_insert. eapply PA_add_succ_l. }
      * assert (INST : PA_context ps ⊢ subst_frm (one_subst 1 (Succ (Var_trm 1))) (program_at sub_loop_program [Var_trm 0; Plus (Var_trm 0) (Var_trm 1)] (Var_trm 1))).
        { eapply UniversalE. unfold ps. eapply proves_insert_hyp. }
        rewrite program_at_subst in INST by reflexivity. exact INST.
Qed.

Lemma PA_sub_loop_cancel_value (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ program_at sub_loop_program [t; Plus t t'] t'.
Proof.
  assert (BASE : FolTheory.ofTheory PA_rec ⊢ program_at sub_loop_program [Var_trm 0; Plus (Var_trm 0) (Var_trm 1)] (Var_trm 1)).
  { eapply UniversalE_self. eapply PA_sub_loop_cancel. }
  pose proof (PA_substitutivity (cons_subst 0 t (one_subst 1 t')) _ BASE) as INST.
  rewrite program_at_subst in INST by reflexivity.
  eapply extend_proves; [eapply PA_context_extends | exact INST].
Qed.

Lemma PA_sub_loop_saturated
  : FolTheory.ofTheory PA_rec ⊢ program_at sub_loop_program [Plus (Var_trm 0) (Var_trm 1); Var_trm 0] Zero.
Proof.
  eapply PA_induction_self with (x := 1).
  - rewrite program_at_subst by reflexivity.
    change (PA_context [] ⊢ program_at sub_loop_program [Plus (Var_trm 0) Zero; Var_trm 0] Zero).
    eapply program_binary_transport with (t := Var_trm 0) (u := Plus (Var_trm 0) Zero).
    + eapply proves_symmetry. eapply PA_from_Q. eapply Q3_inst.
    + eapply PA_from_Q. eapply Q3_inst.
    + eapply PA_sub_loop_cancel_value.
  - rewrite program_at_subst by reflexivity.
    set (ps := [program_at sub_loop_program [Plus (Var_trm 0) (Var_trm 1); Var_trm 0] Zero]).
    change (PA_context ps ⊢ program_at sub_loop_program [Plus (Var_trm 0) (Succ (Var_trm 1)); Var_trm 0] Zero).
    eapply program_binary_transport with (t := Succ (Plus (Var_trm 0) (Var_trm 1))) (u := Var_trm 0).
    + eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
    + eapply EquationI.
    + eapply PA_sub_loop_succ with (out := Zero).
      * unfold ps. eapply proves_insert_hyp.
      * eapply PA_program_pred_zero.
Qed.

Lemma PA_sub_loop_saturated_value (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ program_at sub_loop_program [Plus t t'; t] Zero.
Proof.
  pose proof PA_sub_loop_saturated as BASE.
  pose proof (PA_substitutivity (cons_subst 0 t (one_subst 1 t')) _ BASE) as INST.
  rewrite program_at_subst in INST by reflexivity.
  eapply extend_proves; [eapply PA_context_extends | exact INST].
Qed.

Lemma PA_program_sub_cancel (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ program_at sub_program [Plus t t'; t] t'.
Proof.
  rewrite sub_program_equation. eapply PA_program_compose_intro with (mids := [t; Plus t t']); [reflexivity | reflexivity | | eapply PA_sub_loop_cancel_value].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_program_sub_saturated (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ program_at sub_program [t; Plus t t'] Zero.
Proof.
  rewrite sub_program_equation. eapply PA_program_compose_intro with (mids := [Plus t t'; t]); [reflexivity | reflexivity | | eapply PA_sub_loop_saturated_value].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_program_sub_le (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (BOUND : PA_context ps ⊢ Le t t')
  : PA_context ps ⊢ program_at sub_program [t; t'] Zero.
Proof.
  eapply DisjunctionE with (A := Lt t t') (B := Eqn_frm t t').
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q8_inst.
    + exact BOUND.
  - change (PA_context (Lt t t' :: ps) ⊢ program_at sub_program [t; t'] Zero).
    eapply PA_lt_gap_case with (t := t) (t' := t'); [eapply proves_insert_hyp | ].
    intros d. eapply program_binary_transport with (t := t) (u := Plus t (Succ d)).
    + eapply EquationI.
    + eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply PA_program_sub_saturated.
  - change (PA_context (Eqn_frm t t' :: ps) ⊢ program_at sub_program [t; t'] Zero).
    eapply program_binary_transport with (t := Plus t Zero) (u := t).
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q3_inst.
    + eapply proves_insert_hyp.
    + eapply PA_program_sub_cancel.
Qed.

Corollary ltb_program_equation
  : ltb_program = MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) (@MRs_nil 2))) sub_program) (MRs_cons (const_program 2 0) (MRs_cons (const_program 2 1) (@MRs_nil 2)))) if0_program.
Proof.
  reflexivity.
Qed.

Lemma PA_ltb_compose (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (d : trm L_arith) (out : trm L_arith)
  (SUB : PA_context ps ⊢ program_at sub_program [t'; t] d)
  (IF : PA_context ps ⊢ program_at if0_program [d; Zero; Succ Zero] out)
  : PA_context ps ⊢ program_at ltb_program [t; t'] out.
Proof.
  rewrite ltb_program_equation. eapply PA_program_compose_intro with (mids := [d; Zero; Succ Zero]); [reflexivity | reflexivity | | exact IF].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [t'; t]); [reflexivity | reflexivity | | exact SUB].
    eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply ConjunctionI.
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_const_value with (c := 1). reflexivity.
Qed.

Theorem PA_program_ltb_true (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (BOUND : PA_context ps ⊢ Lt t t')
  : PA_context ps ⊢ program_at ltb_program [t; t'] (Succ Zero).
Proof.
  eapply PA_lt_gap_case with (t := t) (t' := t'); [exact BOUND | ]. intros d.
  eapply PA_ltb_compose with (d := Succ d); [ | eapply PA_program_if0_succ].
  eapply program_binary_transport with (t := Plus t (Succ d)) (u := t).
  - eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply EquationI.
  - eapply PA_program_sub_cancel.
Qed.

Lemma PA_program_ltb_le (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (BOUND : PA_context ps ⊢ Le t' t)
  : PA_context ps ⊢ program_at ltb_program [t; t'] Zero.
Proof.
  eapply PA_ltb_compose with (d := Zero); [ | eapply PA_program_if0_zero].
  eapply PA_program_sub_le. exact BOUND.
Qed.

Lemma PA_not_lt_le (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Neg_frm (Lt t t')) (Le t' t).
Proof.
  eapply ImplicationI. eapply DisjunctionE with (A := Lt t t') (B := Dis_frm (Eqn_frm t t') (Lt t' t)).
  - eapply proves_insert. eapply PA_from_Q. eapply Q9_inst.
  - eapply ContradictionE. eapply ContradictionI with (A := Lt t t').
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply DisjunctionE with (A := Eqn_frm t t') (B := Lt t' t); [eapply proves_insert_hyp | | ].
    + eapply ImplicationE with (A := Le t' t').
      * eapply Le_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply PA_le_refl.
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. do 3 eapply proves_insert. eapply PA_lt_le.
Qed.

Theorem PA_program_ltb_false (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (BOUND : PA_context ps ⊢ Neg_frm (Lt t t'))
  : PA_context ps ⊢ program_at ltb_program [t; t'] Zero.
Proof.
  eapply PA_program_ltb_le. eapply ImplicationE; [ | exact BOUND].
  eapply extend_proves; [eapply PA_context_extends | eapply PA_not_lt_le].
Qed.

Definition eqb_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_eqb).

Corollary eqb_program_equation
  : eqb_program = MR_compose (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj FZ) (MRs_cons (MR_proj (FS FZ)) (@MRs_nil 2))) sub_program) (MRs_cons (MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) (@MRs_nil 2))) sub_program) (@MRs_nil 2))) add_program) (MRs_cons (const_program 2 1) (MRs_cons (const_program 2 0) (@MRs_nil 2)))) if0_program.
Proof.
  reflexivity.
Qed.

Lemma PA_eqb_compose (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (d : trm L_arith) (d' : trm L_arith) (sum : trm L_arith) (out : trm L_arith)
  (SUB : PA_context ps ⊢ program_at sub_program [t; t'] d)
  (SUB' : PA_context ps ⊢ program_at sub_program [t'; t] d')
  (SUM : PA_context ps ⊢ program_at add_program [d; d'] sum)
  (IF : PA_context ps ⊢ program_at if0_program [sum; Succ Zero; Zero] out)
  : PA_context ps ⊢ program_at eqb_program [t; t'] out.
Proof.
  rewrite eqb_program_equation. eapply PA_program_compose_intro with (mids := [sum; Succ Zero; Zero]); [reflexivity | reflexivity | | exact IF].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [d; d']); [reflexivity | reflexivity | | exact SUM].
    eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := [t; t']); [reflexivity | reflexivity | | exact SUB].
      eapply ConjunctionI.
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI].
      eapply PA_program_compose_intro with (mids := [t'; t]); [reflexivity | reflexivity | | exact SUB'].
      eapply ConjunctionI.
      * eapply PA_program_proj_value with (i := FS FZ). reflexivity.
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply ConjunctionI.
    + eapply PA_program_const_value with (c := 1). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_const_value with (c := 0). reflexivity.
Qed.

Theorem PA_program_eqb_true (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (EQ : PA_context ps ⊢ Eqn_frm t t')
  : PA_context ps ⊢ program_at eqb_program [t; t'] (Succ Zero).
Proof.
  eapply PA_eqb_compose with (d := Zero) (d' := Zero) (sum := Zero); [ | | | eapply PA_program_if0_zero].
  - eapply PA_program_sub_le. eapply ImplicationE with (A := Le t t).
    + eapply Le_cong; [eapply EquationI | exact EQ].
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
  - eapply PA_program_sub_le. eapply ImplicationE with (A := Le t' t').
    + eapply Le_cong; [eapply EquationI | ]. eapply proves_symmetry. exact EQ.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
  - eapply program_at_output with (out := Plus Zero Zero); [reflexivity | | eapply PA_program_add_value].
    eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_add].
Qed.

Lemma PA_program_eqb_lt (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (BOUND : PA_context ps ⊢ Lt t t')
  : PA_context ps ⊢ program_at eqb_program [t; t'] Zero.
Proof.
  eapply PA_lt_gap_case with (t := t) (t' := t'); [exact BOUND | ]. intros d.
  eapply PA_eqb_compose with (d := Zero) (d' := Succ d) (sum := Succ d); [ | | | eapply PA_program_if0_succ].
  - eapply program_binary_transport with (t := t) (u := Plus t (Succ d)).
    + eapply EquationI.
    + eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply PA_program_sub_saturated.
  - eapply program_binary_transport with (t := Plus t (Succ d)) (u := t).
    + eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply EquationI.
    + eapply PA_program_sub_cancel.
  - eapply program_at_output with (out := Plus Zero (Succ d)); [reflexivity | | eapply PA_program_add_value].
    eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_add].
Qed.

Lemma PA_program_eqb_gt (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (BOUND : PA_context ps ⊢ Lt t' t)
  : PA_context ps ⊢ program_at eqb_program [t; t'] Zero.
Proof.
  eapply PA_lt_gap_case with (t := t') (t' := t); [exact BOUND | ]. intros d.
  eapply PA_eqb_compose with (d := Succ d) (d' := Zero) (sum := Succ d); [ | | | eapply PA_program_if0_succ].
  - eapply program_binary_transport with (t := Plus t' (Succ d)) (u := t').
    + eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply EquationI.
    + eapply PA_program_sub_cancel.
  - eapply program_binary_transport with (t := t') (u := Plus t' (Succ d)).
    + eapply EquationI.
    + eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply PA_program_sub_saturated.
  - eapply program_at_output with (out := Plus (Succ d) Zero); [reflexivity | | eapply PA_program_add_value].
    eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q3_inst.
Qed.

Theorem PA_program_eqb_false (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (NE : PA_context ps ⊢ Neg_frm (Eqn_frm t t'))
  : PA_context ps ⊢ program_at eqb_program [t; t'] Zero.
Proof.
  eapply DisjunctionE with (A := Lt t t') (B := Dis_frm (Eqn_frm t t') (Lt t' t)).
  - eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q9_inst.
  - change (PA_context (Lt t t' :: ps) ⊢ program_at eqb_program [t; t'] Zero).
    eapply PA_program_eqb_lt. eapply proves_insert_hyp.
  - eapply DisjunctionE with (A := Eqn_frm t t') (B := Lt t' t); [eapply proves_insert_hyp | | ].
    + eapply ContradictionE. eapply ContradictionI with (A := Eqn_frm t t').
      * eapply proves_insert_hyp.
      * do 2 eapply proves_insert. exact NE.
    + change (PA_context (Lt t' t :: Dis_frm (Eqn_frm t t') (Lt t' t) :: ps) ⊢ program_at eqb_program [t; t'] Zero).
      eapply PA_program_eqb_gt. eapply proves_insert_hyp.
Qed.

Corollary andb_program_equation (k : nat) (b : Vector.t nat k -> bool) (b' : Vector.t nat k -> bool) (PR : isPR k (fun xs => Nat.b2n (b xs))) (PR' : isPR k (fun xs => Nat.b2n (b' xs)))
  : fromPrimRec (isPR_program (isPR_andb k b b' PR PR')) = MR_compose (MRs_cons (fromPrimRec (isPR_program PR)) (MRs_cons (fromPrimRec (isPR_program PR')) (@MRs_nil k))) mul_program.
Proof.
  destruct PR, PR'. reflexivity.
Qed.

Theorem PA_program_andb (ps : list (frm L_arith)) (k : nat) (b : Vector.t nat k -> bool) (b' : Vector.t nat k -> bool) (PR : isPR k (fun xs => Nat.b2n (b xs))) (PR' : isPR k (fun xs => Nat.b2n (b' xs))) (ins : list (trm L_arith)) (out : trm L_arith) (out' : trm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins out)
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins out')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_andb k b b' PR PR'))) ins (Mult out out').
Proof.
  rewrite andb_program_equation. eapply PA_program_compose_intro with (mids := [out; out']); [exact LEN | reflexivity | | eapply PA_program_mul_value].
  eapply ConjunctionI; [exact PROVE | ]. eapply ConjunctionI; [exact PROVE' | eapply EquationI].
Qed.

Corollary if_program_equation (k : nat) (b : Vector.t nat k -> bool) (f : Vector.t nat k -> nat) (f' : Vector.t nat k -> nat) (PR_b : isPR k (fun xs => Nat.b2n (b xs))) (PR_f : isPR k f) (PR_f' : isPR k f')
  : fromPrimRec (isPR_program (isPR_if k b f f' PR_b PR_f PR_f')) = MR_compose (MRs_cons (fromPrimRec (isPR_program PR_b)) (MRs_cons (fromPrimRec (isPR_program PR_f')) (MRs_cons (fromPrimRec (isPR_program PR_f)) (@MRs_nil k)))) if0_program.
Proof.
  destruct PR_b, PR_f, PR_f'. reflexivity.
Qed.

Theorem PA_program_if_false (ps : list (frm L_arith)) (k : nat) (b : Vector.t nat k -> bool) (f : Vector.t nat k -> nat) (f' : Vector.t nat k -> nat) (PR_b : isPR k (fun xs => Nat.b2n (b xs))) (PR_f : isPR k f) (PR_f' : isPR k f') (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  (GUARD : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_b)) ins Zero)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f')) ins out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_if k b f f' PR_b PR_f PR_f'))) ins out.
Proof.
  rewrite if_program_equation. eapply PA_program_total_case with (p := isPR_program PR_f) (ins := ins); [exact LEN | ].
  intros out'. eapply PA_program_compose_intro with (mids := [Zero; out; out']); [exact LEN | reflexivity | | eapply PA_program_if0_zero].
  eapply ConjunctionI.
  - eapply proves_insert. exact GUARD.
  - eapply ConjunctionI.
    + eapply proves_insert. exact PROVE.
    + eapply ConjunctionI; [eapply proves_insert_hyp | eapply EquationI].
Qed.

Theorem PA_program_if_true (ps : list (frm L_arith)) (k : nat) (b : Vector.t nat k -> bool) (f : Vector.t nat k -> nat) (f' : Vector.t nat k -> nat) (PR_b : isPR k (fun xs => Nat.b2n (b xs))) (PR_f : isPR k f) (PR_f' : isPR k f') (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = k)
  (GUARD : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_b)) ins (Succ Zero))
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) ins out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_if k b f f' PR_b PR_f PR_f'))) ins out.
Proof.
  rewrite if_program_equation. eapply PA_program_total_case with (p := isPR_program PR_f') (ins := ins); [exact LEN | ].
  intros out'. eapply PA_program_compose_intro with (mids := [Succ Zero; out'; out]); [exact LEN | reflexivity | | eapply PA_program_if0_succ].
  eapply ConjunctionI.
  - eapply proves_insert. exact GUARD.
  - eapply ConjunctionI; [eapply proves_insert_hyp | ].
    eapply ConjunctionI; [ | eapply EquationI]. eapply proves_insert. exact PROVE.
Qed.

Theorem PA_program_andb_true (ps : list (frm L_arith)) (k : nat) (b : Vector.t nat k -> bool) (b' : Vector.t nat k -> bool) (PR : isPR k (fun xs => Nat.b2n (b xs))) (PR' : isPR k (fun xs => Nat.b2n (b' xs))) (ins : list (trm L_arith))
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins (Succ Zero))
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins (Succ Zero))
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_andb k b b' PR PR'))) ins (Succ Zero).
Proof.
  eapply program_at_output with (out := Mult (Succ Zero) (Succ Zero)); [exact LEN | | ].
  - eapply extend_proves; [eapply PA_context_extends | ]. pa_ring.
  - eapply PA_program_andb; [exact LEN | exact PROVE | exact PROVE'].
Qed.

Theorem PA_program_andb_false_l (ps : list (frm L_arith)) (k : nat) (b : Vector.t nat k -> bool) (b' : Vector.t nat k -> bool) (PR : isPR k (fun xs => Nat.b2n (b xs))) (PR' : isPR k (fun xs => Nat.b2n (b' xs))) (ins : list (trm L_arith))
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins Zero)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_andb k b b' PR PR'))) ins Zero.
Proof.
  eapply PA_program_total_case with (p := isPR_program PR') (ins := ins); [exact LEN | ]. intros out.
  eapply program_at_output with (out := Mult Zero out); [exact LEN | | ].
  - eapply extend_proves; [eapply PA_context_extends | ]. pa_ring.
  - eapply PA_program_andb; [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. exact PROVE.
Qed.

Theorem PA_program_andb_false_r (ps : list (frm L_arith)) (k : nat) (b : Vector.t nat k -> bool) (b' : Vector.t nat k -> bool) (PR : isPR k (fun xs => Nat.b2n (b xs))) (PR' : isPR k (fun xs => Nat.b2n (b' xs))) (ins : list (trm L_arith))
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins Zero)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_andb k b b' PR PR'))) ins Zero.
Proof.
  eapply PA_program_total_case with (p := isPR_program PR) (ins := ins); [exact LEN | ]. intros out.
  eapply program_at_output with (out := Mult out Zero); [exact LEN | | ].
  - eapply extend_proves; [eapply PA_context_extends | ]. pa_ring.
  - eapply PA_program_andb; [exact LEN | eapply proves_insert_hyp | ]. eapply proves_insert. exact PROVE.
Qed.

Lemma PA_program_boolean_contradiction (ps : list (frm L_arith)) (k : nat) (p : MuRec k) (ins : list (trm L_arith))
  (LEN : length ins = k)
  (TRUE : PA_context ps ⊢ program_at p ins (Succ Zero))
  (FALSE : PA_context ps ⊢ program_at p ins Zero)
  : PA_context ps ⊢ Bot_frm.
Proof.
  eapply ContradictionI with (A := Eqn_frm (Succ Zero) Zero).
  - eapply ImplicationE; [ | exact FALSE]. eapply ImplicationE; [ | exact TRUE].
    eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
  - eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q1_inst.
Qed.

(** ** Minimization *)

Corollary nth_map_program_nil (n : nat) (idx : Fin.t 0 -> Fin.t n)
  : fromPrimRecs (isPRs_program (isPRs_nth_map n 0 idx)) = @MRs_nil n.
Proof.
  reflexivity.
Qed.

Lemma nth_map_program_cons (n : nat) (m : nat) (idx : Fin.t (S m) -> Fin.t n)
  : fromPrimRecs (isPRs_program (isPRs_nth_map n (S m) idx)) = MRs_cons (MR_proj (idx Fin.FZ)) (fromPrimRecs (isPRs_program (isPRs_nth_map n m (fun i : Fin.t m => idx (Fin.FS i))))).
Proof.
  unfold isPRs_nth_map at 1. simpl isPRs_fromMap. rewrite isPRs_program_ext. unfold isPRs_nth_map.
  destruct (isPRs_fromMap n m (fun i : Fin.t m => fun xs : Vector.t nat n => xs !! idx (Fin.FS i)) (fun i : Fin.t m => isPR_proj n (idx (Fin.FS i)))) as [ps SPEC]. reflexivity.
Qed.

Lemma PA_programs_nth_map (ps : list (frm L_arith)) (n : nat) (m : nat) (idx : Fin.t m -> Fin.t n) (ins : list (trm L_arith)) (outs : list (trm L_arith))
  (LEN : length ins = n)
  (LEN' : length outs = m)
  (VALUES : forall i : Fin.t m, nth (Fin.evalFin (idx i)) ins Zero = nth (Fin.evalFin i) outs Zero)
  : PA_context ps ⊢ programs_at (fromPrimRecs (isPRs_program (isPRs_nth_map n m idx))) ins outs.
Proof.
  revert idx outs LEN' VALUES. induction m as [ | m IH]; intros idx outs LEN' VALUES.
  - rewrite nth_map_program_nil. eapply EquationI.
  - destruct outs as [ | out outs]; simpl in LEN'; [lia | ]. rewrite nth_map_program_cons.
    eapply ConjunctionI.
    + pose proof (VALUES Fin.FZ) as VALUE. simpl in VALUE. rewrite <- VALUE.
      eapply BiconditionalE2.
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj. exact LEN.
      * eapply EquationI.
    + eapply IH with (idx := fun i : Fin.t m => idx (Fin.FS i)) (outs := outs); [lia | ]. intros i. pose proof (VALUES (Fin.FS i)) as VALUE. exact VALUE.
Qed.

Lemma PA_programs_tail2 (ps : list (frm L_arith)) (n : nat) (t : trm L_arith) (t' : trm L_arith) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ programs_at (fromPrimRecs (isPRs_program (isPRs_tail2 n))) (t :: t' :: ins) ins.
Proof.
  unfold isPRs_tail2. rewrite isPRs_program_ext. eapply PA_programs_nth_map.
  - simpl. lia.
  - exact LEN.
  - intros i. reflexivity.
Qed.

Definition bmin_test_program (n : nat) : PrimRec (S n) -> PrimRec (S (S n)) :=
  PR_compose (S (S n)) (S n) (PRs_cons (S (S n)) n (PR_proj (S (S n)) Fin.FZ) (isPRs_program (isPRs_tail2 n))).

Definition bmin_inner_program (n : nat) (p : PrimRec (S n)) : PrimRec (S (S n)) :=
  PR_compose (S (S n)) 3 (PRs_cons (S (S n)) 2 (bmin_test_program n p) (PRs_cons (S (S n)) 1 (PR_compose (S (S n)) 1 (PRs_cons (S (S n)) 0 (PR_proj (S (S n)) Fin.FZ) (PRs_nil (S (S n)))) PR_succ) (PRs_cons (S (S n)) 0 (PR_proj (S (S n)) Fin.FZ) (PRs_nil (S (S n)))))) (isPR_program isPR3_if0).

Definition bmin_step_program (n : nat) (p : PrimRec (S n)) : PrimRec (S (S n)) :=
  PR_compose (S (S n)) 3 (PRs_cons (S (S n)) 2 (PR_compose (S (S n)) 2 (PRs_cons (S (S n)) 1 (PR_proj (S (S n)) (Fin.FS Fin.FZ)) (PRs_cons (S (S n)) 0 (PR_proj (S (S n)) Fin.FZ) (PRs_nil (S (S n))))) (isPR_program isPR2_ltb)) (PRs_cons (S (S n)) 1 (bmin_inner_program n p) (PRs_cons (S (S n)) 0 (PR_proj (S (S n)) (Fin.FS Fin.FZ)) (PRs_nil (S (S n)))))) (isPR_program isPR3_if0).

Definition bmin_program (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v)))) : MuRec (S n) :=
  fromPrimRec (isPR_program (isPR_bmin P PR_P)).

Lemma bmin_program_equation (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v))))
  : bmin_program n P PR_P = MR_primRec (MR_compose MRs_nil MR_zero) (fromPrimRec (bmin_step_program n (isPR_program PR_P))).
Proof.
  destruct PR_P as [p SPEC]. unfold bmin_program, isPR_bmin, bmin_step_program, bmin_inner_program, bmin_test_program.
  destruct (isPRs_tail2 n) as [ps SPECS]. reflexivity.
Qed.

Lemma PA_bmin_test (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) (t :: ins) out)
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_test_program n p)) (t :: t' :: ins) out.
Proof.
  unfold bmin_test_program. eapply PA_program_compose_intro with (mids := t :: ins).
  - simpl. lia.
  - simpl. lia.
  - eapply ConjunctionI.
    + eapply BiconditionalE2.
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj. simpl. lia.
      * eapply EquationI.
    + eapply PA_programs_tail2. exact LEN.
  - exact PROVE.
Qed.

Lemma PA_bmin_inner (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (b : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (TEST : PA_context ps ⊢ program_at (fromPrimRec p) (t :: ins) b)
  (BRANCH : PA_context ps ⊢ program_at if0_program [b; Succ t; t] out)
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_inner_program n p)) (t :: t' :: ins) out.
Proof.
  assert (LEN' : length (t :: t' :: ins) = S (S n)).
  { simpl. lia. }
  unfold bmin_inner_program. eapply PA_program_compose_intro with (mids := [b; Succ t; t]); [exact LEN' | reflexivity | | exact BRANCH].
  eapply ConjunctionI.
  - eapply PA_bmin_test; [exact LEN | exact TEST].
  - eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := [t]); [exact LEN' | reflexivity | | eapply PA_program_succ_value].
      eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). simpl. lia.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). simpl. lia.
Qed.

Corollary PA_bmin_inner_zero (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (LEN : length ins = n)
  (TEST : PA_context ps ⊢ program_at (fromPrimRec p) (t :: ins) Zero)
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_inner_program n p)) (t :: t' :: ins) (Succ t).
Proof.
  eapply PA_bmin_inner; [exact LEN | exact TEST | eapply PA_program_if0_zero].
Qed.

Corollary PA_bmin_inner_one (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (LEN : length ins = n)
  (TEST : PA_context ps ⊢ program_at (fromPrimRec p) (t :: ins) (numeral 1))
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_inner_program n p)) (t :: t' :: ins) t.
Proof.
  eapply PA_bmin_inner; [exact LEN | exact TEST | eapply PA_program_if0_succ].
Qed.

Lemma PA_bmin_step (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (b : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (TEST : PA_context ps ⊢ program_at ltb_program [t'; t] b)
  (INNER : PA_context ps ⊢ program_at (fromPrimRec (bmin_inner_program n p)) (t :: t' :: ins) v)
  (BRANCH : PA_context ps ⊢ program_at if0_program [b; v; t'] out)
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_step_program n p)) (t :: t' :: ins) out.
Proof.
  assert (LEN' : length (t :: t' :: ins) = S (S n)).
  { simpl. lia. }
  unfold bmin_step_program. eapply PA_program_compose_intro with (mids := [b; v; t']); [exact LEN' | reflexivity | | exact BRANCH].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [t'; t]); [exact LEN' | reflexivity | | exact TEST].
    eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). exact LEN'.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). exact LEN'.
  - eapply ConjunctionI; [exact INNER | ]. eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). exact LEN'.
Qed.

Lemma PA_bmin_step_no_hit (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (TEST : PA_context ps ⊢ program_at (fromPrimRec p) (t :: ins) Zero)
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_step_program n p)) (t :: t :: ins) (Succ t).
Proof.
  eapply PA_bmin_step with (b := Zero) (v := Succ t); [exact LEN | | | eapply PA_program_if0_zero].
  - eapply PA_program_ltb_le. eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
  - eapply PA_bmin_inner_zero; [exact LEN | exact TEST].
Qed.

Lemma PA_bmin_step_hit (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (TEST : PA_context ps ⊢ program_at (fromPrimRec p) (t :: ins) (numeral 1))
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_step_program n p)) (t :: t :: ins) t.
Proof.
  eapply PA_bmin_step with (b := Zero) (v := t); [exact LEN | | | eapply PA_program_if0_zero].
  - eapply PA_program_ltb_le. eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
  - eapply PA_bmin_inner_one; [exact LEN | exact TEST].
Qed.

Lemma PA_bmin_step_frozen (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (LEN : length ins = n)
  (BOUND : PA_context ps ⊢ Lt t' t)
  : PA_context ps ⊢ program_at (fromPrimRec (bmin_step_program n p)) (t :: t' :: ins) t'.
Proof.
  assert (LEN' : length (t :: t' :: ins) = S (S n)).
  { simpl. lia. }
  eapply PA_program_total_case with (p := bmin_inner_program n p) (ins := t :: t' :: ins); [exact LEN' | ]. intros v.
  eapply PA_bmin_step with (b := Succ Zero) (v := v); [exact LEN | | eapply proves_insert_hyp | eapply PA_program_if0_succ].
  eapply PA_program_ltb_true. eapply proves_insert. exact BOUND.
Qed.

Lemma PA_bmin_zero (ps : list (frm L_arith)) (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v)))) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ program_at (bmin_program n P PR_P) (Zero :: ins) Zero.
Proof.
  rewrite bmin_program_equation. eapply PA_program_primRec_zero; [exact LEN | ].
  eapply PA_program_const_value with (c := 0). exact LEN.
Qed.

Lemma PA_bmin_no_hit_step (ps : list (frm L_arith)) (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v)))) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (bmin_program n P PR_P) (t :: ins) t)
  (TEST : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_P)) (t :: ins) Zero)
  : PA_context ps ⊢ program_at (bmin_program n P PR_P) (Succ t :: ins) (Succ t).
Proof.
  rewrite bmin_program_equation. eapply PA_program_primRec_succ with (out := t); [exact LEN | | ].
  - rewrite <- bmin_program_equation. exact PROVE.
  - eapply PA_bmin_step_no_hit; [exact LEN | exact TEST].
Qed.

Lemma PA_bmin_hit_step (ps : list (frm L_arith)) (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v)))) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (bmin_program n P PR_P) (t :: ins) t)
  (TEST : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_P)) (t :: ins) (numeral 1))
  : PA_context ps ⊢ program_at (bmin_program n P PR_P) (Succ t :: ins) t.
Proof.
  rewrite bmin_program_equation. eapply PA_program_primRec_succ with (out := t); [exact LEN | | ].
  - rewrite <- bmin_program_equation. exact PROVE.
  - eapply PA_bmin_step_hit; [exact LEN | exact TEST].
Qed.

Lemma PA_bmin_frozen_step (ps : list (frm L_arith)) (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v)))) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (bmin_program n P PR_P) (t :: ins) t')
  (BOUND : PA_context ps ⊢ Lt t' t)
  : PA_context ps ⊢ program_at (bmin_program n P PR_P) (Succ t :: ins) t'.
Proof.
  rewrite bmin_program_equation. eapply PA_program_primRec_succ with (out := t'); [exact LEN | | ].
  - rewrite <- bmin_program_equation. exact PROVE.
  - eapply PA_bmin_step_frozen; [exact LEN | exact BOUND].
Qed.

Lemma program_terms_fresh (x : ivar) (ins : list (trm L_arith))
  (BOUND : maxs (map last_ivar_trm ins) < x)
  : forall t : trm L_arith, In t ins -> is_free_in_trm x t = false.
Proof.
  intros t IN. assert (IN' : In (last_ivar_trm t) (map last_ivar_trm ins)) by now eapply in_map.
  obtain LE with IN' by in_maxs_ge. eapply last_ivar_trm_gt. lia.
Qed.

Lemma map_one_subst_fresh (x : ivar) (t : trm L_arith) (ins : list (trm L_arith))
  (FRESH : forall u : trm L_arith, In u ins -> is_free_in_trm x u = false)
  : map (subst_trm (one_subst x t)) ins = ins.
Proof.
  induction ins as [ | u ins IH]; simpl; [reflexivity | ]. f_equal.
  - unfold one_subst. rewrite subst_trm_cons_fresh.
    + eapply subst_nil_trm. intros z _. reflexivity.
    + eapply FRESH. now left.
  - eapply IH. intros u' IN. eapply FRESH. now right.
Qed.

Lemma PA_program_bounded_induction (ps : list (frm L_arith)) (n : nat) (p : MuRec (S n)) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (BASE : PA_context ps ⊢ program_at p (Zero :: ins) Zero)
  (STEP : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall u : trm L_arith, PA_context ps' ⊢ Lt u t -> PA_context ps' ⊢ program_at p (u :: ins) u -> PA_context ps' ⊢ program_at p (Succ u :: ins) (Succ u))
  : PA_context ps ⊢ program_at p (t :: ins) t.
Proof.
  set (x := S (max (PA_context_last ps) (max (last_ivar_trm t) (maxs (map last_ivar_trm ins))))).
  assert (FRESH : forall u : trm L_arith, In u ins -> is_free_in_trm x u = false).
  { eapply program_terms_fresh. unfold x. lia. }
  assert (LEN' : length (Var_trm x :: ins) = S n).
  { simpl. lia. }
  assert (SUBST : forall u : trm L_arith, subst_frm (one_subst x u) (program_at p (Var_trm x :: ins) (Var_trm x)) = program_at p (u :: ins) u).
  { intros u. rewrite program_at_subst by exact LEN'. simpl map. repeat rewrite subst_trm_Var. repeat rewrite one_subst_same.
    rewrite map_one_subst_fresh by exact FRESH. reflexivity.
  }
  assert (IND : PA_context ps ⊢ subst_frm (one_subst x t) (program_at p (Var_trm x :: ins) (Var_trm x))).
  { eapply PA_bounded_induction_at.
    - eapply PA_context_fresh. unfold x. lia.
    - eapply last_ivar_trm_gt. unfold x. lia.
    - rewrite SUBST. exact BASE.
    - rewrite SUBST. do 2 eapply ImplicationI.
      change (PA_context (Lt (Var_trm x) t :: program_at p (Var_trm x :: ins) (Var_trm x) :: ps) ⊢ program_at p (Succ (Var_trm x) :: ins) (Succ (Var_trm x))).
      eapply STEP.
      + intros q IN. simpl. rewrite E.in_insert_iff. right. rewrite E.in_insert_iff. right. exact IN.
      + eapply proves_insert_hyp.
      + eapply proves_insert. eapply proves_insert_hyp.
  }
  rewrite SUBST in IND. exact IND.
Qed.

Lemma PA_bmin_no_hits (ps : list (frm L_arith)) (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v)))) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (NO_HITS : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall u : trm L_arith, PA_context ps' ⊢ Lt u t -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_P)) (u :: ins) Zero)
  : PA_context ps ⊢ program_at (bmin_program n P PR_P) (t :: ins) t.
Proof.
  eapply PA_program_bounded_induction; [exact LEN | | ].
  - eapply PA_bmin_zero. exact LEN.
  - intros ps' EXTENDS u BOUND PROVE. eapply PA_bmin_no_hit_step; [exact LEN | exact PROVE | ].
    eapply NO_HITS; [exact EXTENDS | exact BOUND].
Qed.

Lemma PA_program_persist (ps : list (frm L_arith)) (n : nat) (p : MuRec (S n)) (ins : list (trm L_arith)) (i : trm L_arith) (t : trm L_arith)
  (LEN : length ins = n)
  (BASE : PA_context ps ⊢ program_at p (Succ i :: ins) i)
  (STEP : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall u : trm L_arith, PA_context ps' ⊢ Lt i u -> PA_context ps' ⊢ program_at p (u :: ins) i -> PA_context ps' ⊢ program_at p (Succ u :: ins) i)
  (BOUND : PA_context ps ⊢ Lt i t)
  : PA_context ps ⊢ program_at p (t :: ins) i.
Proof.
  set (x := S (max (PA_context_last ps) (max (last_ivar_trm i) (maxs (map last_ivar_trm ins))))).
  assert (FRESH : forall u : trm L_arith, In u ins -> is_free_in_trm x u = false).
  { eapply program_terms_fresh. unfold x. lia. }
  assert (FRESH_i : is_free_in_trm x i = false).
  { eapply last_ivar_trm_gt. unfold x. lia. }
  assert (SAME_i : forall u : trm L_arith, subst_trm (one_subst x u) i = i).
  { intros u. unfold one_subst. rewrite subst_trm_cons_fresh by exact FRESH_i. eapply subst_nil_trm. intros z _. reflexivity. }
  set (A := Imp_frm (Lt i (Var_trm x)) (program_at p (Var_trm x :: ins) i)).
  assert (LEN' : length (Var_trm x :: ins) = S n).
  { simpl. lia. }
  assert (SUBST : forall u : trm L_arith, subst_frm (one_subst x u) A = Imp_frm (Lt i u) (program_at p (u :: ins) i)).
  { intros u. unfold A. rewrite subst_frm_Imp, subst_frm_Lt, program_at_subst by exact LEN'. simpl map.
    repeat rewrite subst_trm_Var. repeat rewrite one_subst_same. repeat rewrite SAME_i. rewrite map_one_subst_fresh by exact FRESH. reflexivity.
  }
  assert (IND : PA_context ps ⊢ subst_frm (one_subst x t) A).
  { eapply PA_induction_at.
    - eapply PA_context_extends.
    - eapply PA_context_fresh. unfold x. lia.
    - rewrite SUBST. eapply ImplicationI. eapply ContradictionE. eapply ContradictionI with (A := Lt i Zero).
      + eapply proves_insert_hyp.
      + eapply proves_insert. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q7_inst.
    - rewrite SUBST. eapply ImplicationI.
      eapply DisjunctionE with (A := Lt i (Var_trm x)) (B := Eqn_frm i (Var_trm x)).
      + eapply BiconditionalE1; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q8_inst.
      + change (PA_context (Lt i (Var_trm x) :: Lt i (Succ (Var_trm x)) :: A :: ps) ⊢ program_at p (Succ (Var_trm x) :: ins) i).
        eapply STEP.
        * intros q IN. simpl. do 3 (rewrite E.in_insert_iff; right). exact IN.
        * eapply proves_insert_hyp.
        * eapply ImplicationE; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. eapply proves_insert_hyp.
      + eapply ImplicationE with (A := program_at p (Succ i :: ins) i).
        * eapply program_at_cong.
          { simpl. lia. }
          { simpl. lia. }
          { intros [ | z] LT; simpl nth.
            - eapply Succ_cong. eapply proves_insert_hyp.
            - eapply EquationI.
          }
          { eapply EquationI. }
        * do 3 eapply proves_insert. exact BASE.
  }
  rewrite SUBST in IND. eapply ImplicationE; [exact IND | exact BOUND].
Qed.

Theorem PA_bmin_minimum (ps : list (frm L_arith)) (n : nat) (P : nat -> Vector.t nat n -> bool) (PR_P : isPR (S n) (fun v : Vector.t nat (S n) => Nat.b2n (P (V.head v) (V.tail v)))) (ins : list (trm L_arith)) (i : trm L_arith) (t : trm L_arith)
  (LEN : length ins = n)
  (NO_HITS : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall u : trm L_arith, PA_context ps' ⊢ Lt u i -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_P)) (u :: ins) Zero)
  (HIT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_P)) (i :: ins) (numeral 1))
  (BOUND : PA_context ps ⊢ Lt i t)
  : PA_context ps ⊢ program_at (bmin_program n P PR_P) (t :: ins) i.
Proof.
  eapply PA_program_persist; [exact LEN | | | exact BOUND].
  - eapply PA_bmin_hit_step; [exact LEN | | exact HIT]. eapply PA_bmin_no_hits; [exact LEN | exact NO_HITS].
  - intros ps' EXTENDS u BOUND' PROVE. eapply PA_bmin_frozen_step; [exact LEN | exact PROVE | exact BOUND'].
Qed.

(** ** Program factories *)

Lemma PA_program_compose1 (ps : list (frm L_arith)) (n : nat) (f : nat -> nat) (g : Vector.t nat n -> nat) (PR_f : isPR1 f) (PR_g : isPR n g) (ins : list (trm L_arith)) (t : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) [t] out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR1_compose n f g PR_f PR_g))) ins out.
Proof.
  destruct PR_f as [p SPEC].
  destruct PR_g as [p' SPEC'].
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (fromPrimRec p') (MRs_nil)) (fromPrimRec p)) ins out).
  eapply PA_program_compose_intro with (mids := [t]); [exact LEN | reflexivity | | exact VALUE].
  eapply ConjunctionI; [exact PROVE | ].
  eapply EquationI.
Qed.

Lemma PA_program_compose2 (ps : list (frm L_arith)) (n : nat) (f : nat -> nat -> nat) (g : Vector.t nat n -> nat) (g' : Vector.t nat n -> nat) (PR_f : isPR2 f) (PR_g : isPR n g) (PR_g' : isPR n g') (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t)
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g')) ins t')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) [t; t'] out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR2_compose n f g g' PR_f PR_g PR_g'))) ins out.
Proof.
  destruct PR_f as [p SPEC].
  destruct PR_g as [p' SPEC'].
  destruct PR_g' as [p'' SPEC''].
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (fromPrimRec p') (MRs_cons (fromPrimRec p'') (MRs_nil))) (fromPrimRec p)) ins out).
  eapply PA_program_compose_intro with (mids := [t; t']); [exact LEN | reflexivity | | exact VALUE].
  eapply ConjunctionI; [exact PROVE | ].
  eapply ConjunctionI; [exact PROVE' | ].
  eapply EquationI.
Qed.

Lemma PA_program_compose3 (ps : list (frm L_arith)) (n : nat) (f : nat -> nat -> nat -> nat) (g : Vector.t nat n -> nat) (g' : Vector.t nat n -> nat) (g'' : Vector.t nat n -> nat) (PR_f : isPR3 f) (PR_g : isPR n g) (PR_g' : isPR n g') (PR_g'' : isPR n g'') (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t)
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g')) ins t')
  (PROVE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g'')) ins t'')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) [t; t'; t''] out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR3_compose n f g g' g'' PR_f PR_g PR_g' PR_g''))) ins out.
Proof.
  destruct PR_f as [p SPEC].
  destruct PR_g as [p' SPEC'].
  destruct PR_g' as [p'' SPEC''].
  destruct PR_g'' as [p''' SPEC'''].
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (fromPrimRec p') (MRs_cons (fromPrimRec p'') (MRs_cons (fromPrimRec p''') (MRs_nil)))) (fromPrimRec p)) ins out).
  eapply PA_program_compose_intro with (mids := [t; t'; t'']); [exact LEN | reflexivity | | exact VALUE].
  eapply ConjunctionI; [exact PROVE | ].
  eapply ConjunctionI; [exact PROVE' | ].
  eapply ConjunctionI; [exact PROVE'' | ].
  eapply EquationI.
Qed.

Lemma PA_program_compose4 (ps : list (frm L_arith)) (n : nat) (f : nat -> nat -> nat -> nat -> nat) (g : Vector.t nat n -> nat) (g' : Vector.t nat n -> nat) (g'' : Vector.t nat n -> nat) (g''' : Vector.t nat n -> nat) (PR_f : isPR4 f) (PR_g : isPR n g) (PR_g' : isPR n g') (PR_g'' : isPR n g'') (PR_g''' : isPR n g''') (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (t''' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t)
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g')) ins t')
  (PROVE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g'')) ins t'')
  (PROVE''' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g''')) ins t''')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) [t; t'; t''; t'''] out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR4_compose n f g g' g'' g''' PR_f PR_g PR_g' PR_g'' PR_g'''))) ins out.
Proof.
  destruct PR_f as [p SPEC], PR_g as [p' SPEC'], PR_g' as [p'' SPEC''], PR_g'' as [p''' SPEC'''], PR_g''' as [p'''' SPEC''''].
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (fromPrimRec p') (MRs_cons (fromPrimRec p'') (MRs_cons (fromPrimRec p''') (MRs_cons (fromPrimRec p'''') MRs_nil)))) (fromPrimRec p)) ins out).
  eapply PA_program_compose_intro with (mids := [t; t'; t''; t''']); [exact LEN | reflexivity | | exact VALUE].
  eapply ConjunctionI; [exact PROVE | ].
  eapply ConjunctionI; [exact PROVE' | ].
  eapply ConjunctionI; [exact PROVE'' | ].
  eapply ConjunctionI; [exact PROVE''' | ].
  eapply EquationI.
Qed.

Lemma PA_program_compose5 (ps : list (frm L_arith)) (n : nat) (f : nat -> nat -> nat -> nat -> nat -> nat) (g : Vector.t nat n -> nat) (g' : Vector.t nat n -> nat) (g'' : Vector.t nat n -> nat) (g''' : Vector.t nat n -> nat) (g'''' : Vector.t nat n -> nat) (PR_f : isPR5 f) (PR_g : isPR n g) (PR_g' : isPR n g') (PR_g'' : isPR n g'') (PR_g''' : isPR n g''') (PR_g'''' : isPR n g'''') (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (t''' : trm L_arith) (t'''' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t)
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g')) ins t')
  (PROVE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g'')) ins t'')
  (PROVE''' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g''')) ins t''')
  (PROVE'''' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_g'''')) ins t'''')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) [t; t'; t''; t'''; t''''] out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR5_compose n f g g' g'' g''' g'''' PR_f PR_g PR_g' PR_g'' PR_g''' PR_g''''))) ins out.
Proof.
  destruct PR_f as [p SPEC], PR_g as [p' SPEC'], PR_g' as [p'' SPEC''], PR_g'' as [p''' SPEC'''], PR_g''' as [p'''' SPEC''''], PR_g'''' as [p''''' SPEC'''''].
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (fromPrimRec p') (MRs_cons (fromPrimRec p'') (MRs_cons (fromPrimRec p''') (MRs_cons (fromPrimRec p'''') (MRs_cons (fromPrimRec p''''') MRs_nil))))) (fromPrimRec p)) ins out).
  eapply PA_program_compose_intro with (mids := [t; t'; t''; t'''; t'''']); [exact LEN | reflexivity | | exact VALUE].
  eapply ConjunctionI; [exact PROVE | ].
  eapply ConjunctionI; [exact PROVE' | ].
  eapply ConjunctionI; [exact PROVE'' | ].
  eapply ConjunctionI; [exact PROVE''' | ].
  eapply ConjunctionI; [exact PROVE'''' | ].
  eapply EquationI.
Qed.

(** This specializes the representation theorem to fixed numerical inputs.
    It does not assert a graph law for variable inputs. *)
Lemma PA_program_numeral (ps : list (frm L_arith)) (k : nat) (p : MuRec k) (xs : Vector.t nat k) (m : nat)
  (SPEC : MuRecSpec k p xs m)
  : PA_context ps ⊢ program_at p (map numeral (V.to_list xs)) (numeral m).
Proof.
  set (env := fun z : ivar => nth z (V.to_list xs ++ [m]) 0).
  assert (LEN : length (V.to_list xs) = k) by eapply to_list_length.
  assert (INPUTS : vec_of_fun k env = xs).
  { rewrite <- vec_of_fun_to_list with (ys := xs). eapply vec_of_fun_ext. intros z LT.
    unfold env. rewrite app_nth1; [reflexivity | ]. rewrite to_list_length. exact LT.
  }
  assert (OUTPUT : env k = m).
  { unfold env. rewrite app_nth2 by lia.
    rewrite to_list_length, Nat.sub_diag. reflexivity.
  }
  assert (SAME : program_at p (map numeral (V.to_list xs)) (numeral m) = subst_frm (numeral_subst env) (repr_frm p)).
  { unfold program_at. change (map numeral (V.to_list xs) ++ [numeral m]) with (map numeral (V.to_list xs) ++ map numeral [m]).
    rewrite <- map_app. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
    obtain LE with FREE by repr_frm_free. unfold list_subst, numeral_subst, env.
    rewrite <- map_nth with (f := numeral) (l := V.to_list xs ++ [m]) (d := 0) (n := z).
    eapply nth_indep. rewrite length_map, length_app, to_list_length. simpl. lia.
  }
  rewrite SAME. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply repr_frm_true.
  rewrite INPUTS, OUTPUT. exact SPEC.
Qed.

#[local] Opaque program_at.

Lemma PA_program_compose1_case (ps : list (frm L_arith)) (k : nat) (f : nat -> nat) (g : Vector.t nat k -> nat) (PR_f : isPR1 f) (PR_g : isPR k g) (ins : list (trm L_arith)) (out : trm L_arith) (C : frm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR1_compose k f g PR_f PR_g))) ins out)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall t : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_f)) [t] out -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  destruct PR_f as [p SPEC], PR_g as [p' SPEC'].
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (fromPrimRec p') MRs_nil) (fromPrimRec p)) ins out) in PROVE.
  eapply PA_program_compose_case with (PROVE := PROVE); [exact LEN | ]. intros ps' EXTENDS mids LEN' INPUTS VALUE.
  destruct mids as [ | t [ | t' mids]]; simpl in LEN'; try discriminate LEN'.
  eapply CASE with (t := t); [exact EXTENDS | | exact VALUE]. eapply ConjunctionE1. exact INPUTS.
Qed.

Lemma PA_program_compose2_case (ps : list (frm L_arith)) (k : nat) (f : nat -> nat -> nat) (g : Vector.t nat k -> nat) (g' : Vector.t nat k -> nat) (PR_f : isPR2 f) (PR_g : isPR k g) (PR_g' : isPR k g') (ins : list (trm L_arith)) (out : trm L_arith) (C : frm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR2_compose k f g g' PR_f PR_g PR_g'))) ins out)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall t : trm L_arith, forall t' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_g')) ins t' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_f)) [t; t'] out -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  destruct PR_f as [p SPEC], PR_g as [p' SPEC'], PR_g' as [p'' SPEC''].
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (fromPrimRec p') (MRs_cons (fromPrimRec p'') MRs_nil)) (fromPrimRec p)) ins out) in PROVE.
  eapply PA_program_compose_case with (PROVE := PROVE); [exact LEN | ]. intros ps' EXTENDS mids LEN' INPUTS VALUE.
  destruct mids as [ | t [ | t' [ | t'' mids]]]; simpl in LEN'; try discriminate LEN'.
  eapply CASE with (t := t) (t' := t'); [exact EXTENDS | | | exact VALUE].
  - eapply ConjunctionE1. exact INPUTS.
  - eapply ConjunctionE1. eapply ConjunctionE2. exact INPUTS.
Qed.

Lemma PA_program_eqb_numerals (ps : list (frm L_arith)) (k : nat) (f : Vector.t nat k -> nat) (f' : Vector.t nat k -> nat) (PR : isPR k f) (PR' : isPR k f') (ins : list (trm L_arith)) (m : nat) (m' : nat)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins (numeral m))
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins (numeral m'))
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_eqb k f f' PR PR'))) ins (numeral (Nat.b2n (m =? m'))).
Proof.
  unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := numeral m) (t' := numeral m'); [exact LEN | exact PROVE | exact PROVE' | ].
  eapply PA_program_numeral with (p := fromPrimRec (isPR_program isPR2_eqb)) (xs := VCons 1 m (VCons 0 m' VNil)) (m := Nat.b2n (m =? m')).
  eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

(** The inputs remain arbitrary terms; only the two Boolean results are
    fixed numerals. The maximum program is evaluated at those results. *)
Lemma PA_program_orb (ps : list (frm L_arith)) (k : nat) (b : Vector.t nat k -> bool) (b' : Vector.t nat k -> bool) (PR : isPR k (fun xs => Nat.b2n (b xs))) (PR' : isPR k (fun xs => Nat.b2n (b' xs))) (ins : list (trm L_arith)) (m : nat) (m' : nat)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins (numeral m))
  (PROVE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins (numeral m'))
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_orb k b b' PR PR'))) ins (numeral (Nat.max m m')).
Proof.
  unfold isPR_orb. rewrite isPR_program_ext.
  eapply PA_program_compose2 with (PR_f := isPR2_max) (t := numeral m) (t' := numeral m'); [exact LEN | exact PROVE | exact PROVE' | ].
  eapply PA_program_numeral with (p := fromPrimRec (isPR_program isPR2_max)) (xs := VCons 1 m (VCons 0 m' VNil)) (m := Nat.max m m').
  eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Lemma PA_program_result_check (ps : list (frm L_arith)) (k : nat) (p : MuRec k) (p' : MuRec 1) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at p ins c)
  (PROVE' : PA_context ps ⊢ program_at p ins c')
  (CHECK : PA_context ps ⊢ program_at p' [c'] out)
  : PA_context ps ⊢ program_at p' [c] out.
Proof.
  eapply ImplicationE; [ | exact CHECK].
  eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
  eapply ImplicationE with (A := program_at p ins c); [ | exact PROVE].
  eapply ImplicationE with (A := program_at p ins c'); [ | exact PROVE'].
  eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
Qed.

Lemma PA_program_const_result (ps : list (frm L_arith)) (n : nat) (c : nat) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (const_program n c) ins out)
  : PA_context ps ⊢ Eqn_frm out (numeral c).
Proof.
  eapply ImplicationE with (A := program_at (const_program n c) ins (numeral c)).
  - eapply ImplicationE with (A := program_at (const_program n c) ins out); [ | exact PROVE].
    eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
  - eapply PA_program_const_value. exact LEN.
Qed.

Lemma PA_program_compose_const_case (ps : list (frm L_arith)) (n : nat) (f : nat -> nat -> nat) (c : nat) (g : Vector.t nat n -> nat) (PR_f : isPR2 f) (PR_g : isPR n g) (ins : list (trm L_arith)) (out : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR2_compose n f (fun _ : Vector.t nat n => c) g PR_f (isPR_const n c) PR_g))) ins out)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall t : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_g)) ins t -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_f)) [numeral c; t] out -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_compose2_case with (PROVE := PROVE); [exact LEN | ]. intros ps' EXTENDS t t' CONST VALUE NODE.
  eapply CASE with (t := t'); [exact EXTENDS | exact VALUE | ].
  eapply program_binary_transport with (t := t) (u := t'); [ | eapply EquationI | exact NODE].
  eapply PA_program_const_result; [exact LEN | exact CONST].
Qed.

Corollary PA_program_primRec_factory_zero (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat (S (S n)) -> nat) (PR : isPR n f) (PR' : isPR (S (S n)) f') (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_primRec n f f' PR PR'))) (Zero :: ins) out.
Proof.
  destruct PR as [p SPEC], PR' as [p' SPEC']. eapply PA_program_primRec_zero; [exact LEN | exact PROVE].
Qed.

Corollary PA_program_primRec_factory_succ (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat (S (S n)) -> nat) (PR : isPR n f) (PR' : isPR (S (S n)) f') (ins : list (trm L_arith)) (t : trm L_arith) (out : trm L_arith) (out' : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_primRec n f f' PR PR'))) (t :: ins) out)
  (STEP : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) (t :: out :: ins) out')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_primRec n f f' PR PR'))) (Succ t :: ins) out'.
Proof.
  destruct PR as [p SPEC], PR' as [p' SPEC']. eapply PA_program_primRec_succ; [exact LEN | exact PROVE | exact STEP].
Qed.
