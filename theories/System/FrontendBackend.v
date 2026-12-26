Require Import PnV.Prelude.PnVTacs.
Require Import PnV.System.LinearScan.
Require Export PnV.System.VerifiedFrontend.

Import FactsAboutCFG.
Import ListNotations.

Module TrailingScanner <: LexerBackend.

Definition Rule : Type :=
  LGS2.Rule ascii.

Definition Runtime : Type :=
  LGS2.RuntimeTable.

Definition prepare : list Rule -> option Runtime :=
  LGS2.prepare_ascii.

Definition scan : Runtime -> list ascii -> option (list (nat * list ascii)) :=
  LGS2.scan_ascii.

Definition lexes : list Rule -> list ascii -> list (nat * list ascii) -> Prop :=
  LGS2.lexes.

Corollary scan_correct (rules : list Rule) (runtime : Runtime) (cs : list ascii) (ts : list (nat * list ascii))
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = Some ts <-> lexes rules cs ts.
Proof.
  exact (LGS2.prepare_ascii_correct rules runtime cs ts PREPARED).
Qed.

Corollary scan_rejects (rules : list Rule) (runtime : Runtime) (cs : list ascii)
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = None <-> (forall ts, ~ lexes rules cs ts).
Proof.
  exact (LGS2.prepare_ascii_rejects rules runtime cs PREPARED).
Qed.

Corollary lexes_consumes (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  exact (LGS2.lexes_consumes rules cs ts LEXES).
Qed.

Corollary lexes_functional (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  (LEXES' : lexes rules cs ts')
  : ts = ts'.
Proof.
  exact (LGS2.lexes_functional rules cs ts ts' LEXES LEXES').
Qed.

End TrailingScanner.

Module TrailingBackend := PreparedBackend TrailingScanner.

Module RepsBackend <: CompilableBackend.

Include PlainScanner.

Definition run : Compiled -> list ascii -> option (list (nat * list ascii)) :=
  LinearScan.scan_runtime_reps N_of_ascii.

Corollary run_spec (table : Table) (data : Compiled) (cs : list ascii)
  (COMPILED : compile table = data)
  : run data cs = scan (reference table) cs.
Proof.
  unfold run. rewrite LinearScan.scan_runtime_reps_equiv. exact (PlainBackend.run_spec table data cs COMPILED).
Qed.

End RepsBackend.
