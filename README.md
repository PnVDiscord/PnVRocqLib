# PnVRocqLib

A Rocq library written by members of [PnV Discord Server](https://github.com/PnVDiscord).

- Currently, this library is standalone.

## 1. How to build

```bash
git clone https://github.com/PnVDiscord/PnVRocqLib.git
cd PnVRocqLib

eval `opam env`
rocq makefile -f _CoqProject -o CoqMakefile
eval "$(opam env)" && make -f CoqMakefile -j4
```

### `rocq -v`

```
The Rocq Prover, version 9.2
compiled with OCaml 5.2.1
```

A clean build with `-j4` took 4 min 41 s on 2026-11-30, and no single `rocq compile` process exceeded 2.2 GB of memory.

### Checking the global axioms of the main results

After building, run the same check as GitHub Actions from the repository root.

```bash
opam exec -- python3 .github/scripts/check_assumptions.py
```

CI runs `Print Assumptions` for the main results below and compares each declaration's transitive global axioms with its recorded list. The baseline of 2026-12-17 covers 219 declarations. Of these, 174 are closed under the global context, including the cut elimination, linear arithmetic, and SmallLang results, the PGS priority, termination, and nontermination certificate results, the pushdown head-graph and certificate results, and the HOPU session merge laws and regression examples. The other 45 depend only on excluded middle, `Stdlib.Logic.Classical_Prop.classic`. Hypotheses in a theorem's type, such as a `ClassicalAxioms` parameter, remain explicit premises. [Per-declaration baseline](.github/assumptions.json)

A missing declaration or a change to its axiom list fails CI. The check also compiles temporary proofs and verifies that it rejects dependencies on a test axiom, an `Admitted` lemma, and an extra axiom alongside an allowed one. When adding a main result, inspect its `Print Assumptions` output before adding its entry to the baseline.

## 2. Main results

[`Index.v`](theories/Applications/Index.v) requires every theory outside [theories/Applications/](theories/Applications), directly or through their dependencies, and lists the constructive theories, the classical theories, and the theories with quotient types separately.

### 2.1. Logic

- [x] The weak completeness of propositional logic. (`Corollary weak_completeness` in [`PropositionalLogic.v`](theories/Logic/PropositionalLogic.v))

- [x] The soundness, completeness, and compactness theorems of propositional logic. (`Theorem the_propositional_soundness_theorem`, `Theorem the_propositional_completeness_theorem`, and `Corollary the_propositional_compactness_theorem` in [`ClassicalPropositionalLogic.v`](theories/Logic/ClassicalPropositionalLogic.v))

- [x] The soundness theorem of first-order logic, and the completeness theorem for countable languages. (`Theorem HilbertCalculus_sound` and `Theorem HilbertCalculus_countable_complete` in [`ClassicalFol.v`](theories/Logic/ClassicalFol.v))

- [x] The completeness theorem of first-order logic for languages of arbitrary cardinality, and the model existence theorem. (`Theorem HilbertCalculus_complete` and `Theorem consistent_has_model` in [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v))

- [x] The compactness theorem of first-order logic. (`Corollary first_order_compactness` in [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v))

- [x] Natural deduction and the sequent calculus, with cut elimination. Derivations translate between the Hilbert calculus, classical natural deduction NK, and a G3c-style sequent calculus LK with atomic axioms. Given decidable equality on the function, constant, and relation symbols, `lk_cut_elimination` computes a cut-free derivation of the same sequent from any LK derivation. Every formula occurring in a cut-free derivation is a subformula instance of a formula of its end sequent. A formula is derivable from `Γ` in NK iff it is derivable in the Hilbert calculus, and the same holds for LK and for cut-free LK, whose antecedents may also contain closed equality axioms. The constructive equivalences assume decidable symbol equality. The versions in `ClassicalFolProofTheory` use the axiom of choice to obtain these decisions. (`Fixpoint lk_cut_elimination`, `Theorem lk_cutfree_subformula_property`, `Theorem lk_proves_iff_proves'`, and `Theorem proves_iff_lk_cutfree_proves'` in the `FolSequent` module and `Theorem nd_proves_iff_proves'` in the `FolProofTheory` module of [`ProofTheoryFol.v`](theories/Logic/ProofTheoryFol.v). See also `Corollary nd_proves_iff_proves`, `Corollary lk_proves_iff_proves`, and `Corollary proves_iff_lk_cutfree_proves` in the `ClassicalFolProofTheory` module of [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v), with an explicit `ClassicalAxioms` parameter for choice.)

- [x] A proof mode for Hilbert-calculus derivations with named hypotheses. A goal `envs_entails Gamma Delta phi` states that `phi` is derivable from the base theory `Gamma` together with the named hypotheses `Delta`. Equivalently, one can derive from `Gamma` the implication that discharges `Delta`. Tactics such as `iIntros`, `iApply`, `iSpecialize`, `iExists`, `iRewrite`, `iApplySchema`, and `iInduction` work on these goals. `iIntros` and `iDestruct` split a biconditional into its two implications. Well-formed axiom schemata written in higher-order abstract syntax compile to well-typed contextual schemata. Checked schema search returns instances of the original schema. In a structure, under an assignment satisfying `Gamma` and the named hypotheses, every derivable goal is satisfied. The `iModel` tactic uses this result to prove satisfaction goals. (`Definition envs_entails` and `Lemma envs_entails_iff_imp` in the `FolProofMode` module and `Definition compile_typing` and `Lemma schema_consequence_sound` in the `FolHoas` module of [`FolProofMode.v`](theories/System/FolProofMode.v), and `Theorem envs_entails_sound_at` in [`ClassicalFolProofMode.v`](theories/System/ClassicalFolProofMode.v).) The tactics are exercised in [`FolProofModeExamples.v`](theories/Applications/FolProofModeExamples.v).

- [x] Certified linear arithmetic for Peano arithmetic and for the integers. The checker replays a certificate of nonnegative linear combinations and integer rounding for a quantifier-free formula built with `¬` and `→` from linear equations and inequalities. Each product needs a closed factor. For PA, an accepted certificate yields a Hilbert derivation from `PA_rec`, and `pa_lia` transfers it to the schema-generated `PA` by `PA_iff`. For the integers, the language `L_Z` has a constant for each integer, `+`, `−`, `×`, `≤`, and `<`, and `T_Z` is the set of sentences true in `ℤ`. A formula is derivable from `T_Z` iff it holds under every assignment, so `z_lia` derives a formula by checking that it holds in `ℤ`. The certificate search is complete when every branch consists of difference constraints after preprocessing. The `complete` option splits on residues and, for every formula that preprocessing accepts, returns either a certificate that passes the check or an assignment that falsifies the formula. A counterexample from the natural-number search rules out derivability from both `PA_rec` and `PA`. A counterexample from the integer search rules out derivability from `T_Z`. `iLia` runs the same checks on a selection of named hypotheses of the proof mode. (`Theorem check_sound` and `Theorem search_iff_valid` in the `LinearArithmetic` module and `Theorem search_full_decides` in its `Residue` module of [`LinearArithmetic.v`](theories/Logic/LinearArithmetic.v), `Theorem check_pa_proves` and `Theorem search_pa_refutes` in [`PeanoLinearArithmetic.v`](theories/Godel/PeanoLinearArithmetic.v), `Corollary search_pa_refutes_PA` in [`PeanoSchema.v`](theories/Godel/PeanoSchema.v), `Theorem T_Z_proves_iff`, `Corollary check_z_proves`, and `Theorem search_z_refutes` in [`IntegerFol.v`](theories/Logic/IntegerFol.v), and `Corollary pa_lia_selected` and `Corollary z_lia_selected` in [`FolLiaProofMode.v`](theories/System/FolLiaProofMode.v), with examples in [`PeanoSolverExamples.v`](theories/Applications/PeanoSolverExamples.v))

- [x] Isomorphic first-order structures satisfy the same theories and are elementarily equivalent. (`Theorem isomorphism_models` and `Theorem isomorphism_elementarily_equivalent` in the `FolModel` module of [`ExtraFol.v`](theories/Logic/ExtraFol.v))

- [x] The Tarski-Vaught criterion. Let `h : M → M'` be an embedding, an injective map that commutes with the functions and constants and preserves and reflects the relations. Then `h` is elementary iff, for any formula `φ`, variable `x`, and assignment `ρ` into `M`, whenever `φ` holds in `M'` under `h ∘ ρ` for every value of `x` in the image of `h`, it holds for every value of `x`. (`Theorem Tarski_Vaught_criterion` and `Theorem Tarski_Vaught_criterion_converse` in the `FolModel` module of [`ExtraFol.v`](theories/Logic/ExtraFol.v))

- [x] Atomic and elementary diagrams. Extend `L` with a constant for each element of `M`. A model `N` of the atomic diagram of `M` gives an embedding of `M` into the `L`-reduct of `N`, and a model of the elementary diagram gives an elementary embedding. Conversely, if `h : M → M'` is an embedding (an elementary embedding), then `M'`, with each new constant interpreted as the image of its element under `h`, is a model of the atomic (elementary) diagram. (`Theorem atomic_diagram_isEmbedding`, `Theorem elementary_diagram_isElementary`, `Theorem isEmbedding_models_atomic_diagram`, and `Theorem isElementary_models_elementary_diagram` in the `FolDiagram` module of [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v))

- [x] The downward and upward Löwenheim-Skolem theorems. (`Theorem downward_Löwenheim_Skolem`, `Theorem upward_Löwenheim_Skolem`, and their combination `Theorem LöwenheimSkolem.Thm` in [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v))

- [x] The Löwenheim-Skolem theorems for elementary embeddings. Let `κ` be a cardinal at least the cardinality of the set of formulae of `L`, and let `A` be a subset of a structure `M` with `|A| ≤ κ`. Then some structure of size at most `κ` has an elementary embedding into `M` whose image contains `A`, and if `κ ≤ |M|`, some structure of size exactly `κ` has such an embedding. If `M` is infinite and `|M| ≤ λ` for a cardinal `λ` at least the cardinality of the set of formulae, then `M` has an elementary embedding into a structure of size `λ`; if `|M| < λ`, some such embedding is not surjective. (`Theorem downward_Löwenheim_Skolem_substructure`, `Theorem downward_Löwenheim_Skolem_exact`, `Theorem upward_Löwenheim_Skolem_extension`, and `Theorem upward_Löwenheim_Skolem_proper` in the `FolHull` module of [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v), with explicit `ClassicalAxioms` parameters for choice and function/proposition extensionality.)

- [x] The cardinality of the set of formulae of a language `L` is `|L| + ℵ₀`. (`Theorem frm_card` in [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v))

- [x] The space of complete types over a finite variable context is a Stone space, and its clopen subsets are exactly those defined by individual formulae. (`Theorem Stone_isStoneSpace` and `Theorem clopen_iff_basic` in the `FolStone` module of [`ClassicalAdvancedFol.v`](theories/Logic/ClassicalAdvancedFol.v), with explicit `ClassicalAxioms` parameters for choice and function/proposition extensionality.)

### 2.2. Computability and Gödel's incompleteness theorems

- [x] Kleene's normal form theorem, a universal μ-recursive program, and the undecidability of the halting problem. Church's theorem shows that no total μ-recursive program decides the theorems of a consistent extension of `Q`. (`Theorem Kleene_normal_form`, `Theorem univ_spec`, `Theorem halting_undecidable`, and `Theorem Church` in [`Kleene.v`](theories/Godel/Kleene.v))

- [x] The Gödel–Rosser theorem: every consistent, effectively axiomatized extension of the arithmetic theory `Q` of [`Arith1.v`](theories/Godel/Arith1.v) has a Rosser sentence that is neither provable nor refutable. No classical axiom is used. (`Corollary GodelRosser` in [`GodelRosser.v`](theories/Godel/GodelRosser.v))

- [x] Tarski's undefinability of arithmetic truth, and the impossibility of effectively axiomatizing true arithmetic. (`Corollary Tarski_classical` and `Corollary true_arithmetic_not_axiomatizable` in [`ClassicalGodel.v`](theories/Godel/ClassicalGodel.v))

- [x] Every consistent, effectively axiomatized extension of `Q`, including its order axioms, has two models that disagree on its Rosser sentence and are not elementarily equivalent. This includes PA. (`Theorem GodelRosser_two_models` and `Theorem PA_two_models_classical` in [`ClassicalGodel.v`](theories/Godel/ClassicalGodel.v), with explicit `ClassicalAxioms` parameters for choice and function/proposition extensionality.)

- [x] Löb's theorem and Gödel's second incompleteness theorem under the Hilbert–Bernays–Löb derivability conditions. (`Theorem Lob` and `Theorem Godel2_abstract` in [`Godel2.v`](theories/Godel/Godel2.v)) For the concrete provability formula of the recursive presentation `PA_rec`, [`PeanoDerivability.v`](theories/Godel/PeanoDerivability.v) proves D2, internal Σ₁ completeness, D3, and all three derivability conditions; [`PeanoSchema.v`](theories/Godel/PeanoSchema.v) transfers these results to the schema-generated `PA`. `Godel2_PA` assumes only PA's consistency, and `Godel2_PA_classical` in [`ClassicalGodel.v`](theories/Godel/ClassicalGodel.v) proves that its consistency sentence is true and unprovable without D2/D3 assumptions.

- [x] Peano arithmetic `PA` is generated by the contextual axiom-schema framework of [`FolFramework.v`](theories/System/FolFramework.v): induction uses a formula metavariable with explicit parameters and a fresh induction variable, and its instances, including formulae with parameters, characterize the induction axioms up to α-equivalence. `PA_iff` proves equivalence with the recursive presentation `PA_rec`. ([`PeanoSchema.v`](theories/Godel/PeanoSchema.v))

- [x] Numerical certificates for PA axiom-schema applications, including α-equivalent outputs. The certificate checker characterises membership in the schema-generated PA axioms, and concrete application data produces checked axiom witnesses and Hilbert AXM proof nodes. (`Corollary ax_check_spec`, `Lemma encode_application_check`, and `Lemma AXM_check` in the `PeanoSchemaCoding` module of [`PeanoSchemaCoding.v`](theories/Godel/PeanoSchemaCoding.v))

- [x] Incompleteness for effective languages containing arithmetic. Every consistent, effectively axiomatized extension of the embedded `Q` has a Rosser sentence that is neither provable nor refutable. (`Corollary GodelRosser` in [`GodelLanguageRosser.v`](theories/Godel/GodelLanguageRosser.v)) For PA with induction over all formulae of the extended language, the Hilbert–Bernays–Löb conditions are proved for the proof predicate of its equivalent recursive presentation, so the second incompleteness theorem assumes only consistency. (`Theorem HBL` and `Corollary Godel2` in the `PeanoLanguageDerivability` module of [`PeanoLanguage.v`](theories/Godel/PeanoLanguage.v))

### 2.3. Order theory, domain theory, and set theory

- [x] The Knaster-Tarski fixed-point theorem: a monotone map on a complete lattice has a least and a greatest fixed point, and its fixed points form a complete lattice. (`Theorem KnasterTarski_1st`, `Theorem KnasterTarski_2nd`, and `Theorem KnasterTarski_3rd` in [`DomainTheory.v`](theories/Math/DomainTheory.v))

- [x] A simple replica of `pcofix`. (`Theorem pcofix` in [`DomainTheory.v`](theories/Math/DomainTheory.v))

- [x] The Kleene fixed-point theorem. (`Theorem lfp_returns_the_least_fixed_point` in [`ClassicalDomainTheory.v`](theories/Math/ClassicalDomainTheory.v))

- [x] IPO <=> pointed DCPO <=> every monotone map has a least fixed point. (`Theorem ipo_iff_dcpo` and `Theorem dcpo_iff_every_monotonic_function_has_lfp` in [`ClassicalDomainTheory.v`](theories/Math/ClassicalDomainTheory.v))

- [x] The Bourbaki-Witt fixed-point theorem, the generalised Kleene fixed-point theorem, and Zorn's Lemma. (`Theorem BourbakiWittFixedpointTheorem`, `Theorem generalised_Kleene_fixedpoint_theorem`, and `Theorem Zorn's_lemma` in [`ClassicalSetTheory.v`](theories/Math/ClassicalSetTheory.v))

- [x] The well-ordering theorem, the Cantor-Schröder-Bernstein theorem, and Cantor's theorem. (`Theorem well_ordering_thm`, `Theorem CantorSchröderBernstein`, and `Theorem powerCard_gt` in [`ClassicalSetTheory.v`](theories/Math/ClassicalSetTheory.v))

- [x] A well-ordered set has order type `α` iff it is order-isomorphic to `α`. (`Theorem Woset_iso_Ord` in [`ClassicalSetTheory.v`](theories/Math/ClassicalSetTheory.v))

- [x] Hartogs numbers, the alephs, and the beths, with `ℵ_α ≤ ℶ_α`. (`Theorem Hartogs_spec`, `Theorem aleph_hasCardinality`, `Corollary beth_hasCardinality`, and `Theorem aleph_le_beth` in [`ClassicalSetTheory.v`](theories/Math/ClassicalSetTheory.v))

- [x] The beth function `ℶ_α(κ)` over an arbitrary base cardinal `κ`, with `ℶ_α = ℶ_α(ℵ_0)` and `ℶ_{α+β}(κ) = ℶ_β(ℶ_α(κ))`. (`Definition beth_from`, `Theorem beth_from_add`, and `Corollary beth_add` in [`ClassicalSetTheory.v`](theories/Math/ClassicalSetTheory.v))

- [x] `|A × A| ≤ |A|` for any infinite `A`. (`Theorem Cardinality_ofType_prod_self_le_of_nat_le` in [`ClassicalCardinal.v`](theories/Math/ClassicalCardinal.v))

- [x] The trichotomy of ordinals implies the law of excluded middle. (`Corollary OrdTrichotomy_implies_LEM` in [`SetTheory.v`](theories/Math/SetTheory.v))

- [x] ZFC's ordinary axioms and separation/replacement schemata in the contextual axiom-schema framework. Their schema instances yield Hilbert derivations in the generated theory. (`Corollary ordinary_proves`, `Corollary separation_proves`, and `Corollary replacement_proves` in [`ZfcFramework.v`](theories/Applications/ZfcFramework.v))

### 2.4. Type theory and semantics

- [x] The weak normalisation property of STLC, by normalisation by evaluation. (`Corollary Normalisation_by_Evaluation` in [`STLC.v`](theories/System/STLC.v))

- [x] The strong normalisation property of STLC. (`Theorem Typing_implies_StrongNormalisation` in [`STLC.v`](theories/System/STLC.v))

- [x] Two STLC terms of the same type in the same context are βη-equivalent iff their executable normal forms are α-equivalent. (`Theorem equality_iff_semantic_normalise_alpha` in [`STLC.v`](theories/System/STLC.v))

- [x] Two definitions of η-long normal forms coincide. Given a function that chooses a name outside each list, the judgements `clNe` and `clNf` are equivalent to the typed neutral and normal forms `typNe` and `typNf`; the η-expansion of a neutral term is normal and, up to α-equivalence, independent of the chosen fresh names. (`Corollary clNe_iff_typNe`, `Corollary clNf_iff_typNf`, `Lemma etaExpansion_typNf`, and `Lemma etaExpansion_fresh_alpha` in the `ChurchStyleStlc1` module of [`STLC.v`](theories/System/STLC.v))

- [x] Incremental higher-order pattern unification. `HOPUSession` in [`HOPUSolver.v`](theories/System/HOPUSolver.v) provides `solve`, `extend`, and `merge`, and `solve_extend_solution_iff` characterises the solutions of the accumulated constraints by βη factorisation through the result. For two valid sessions, `merge_mutual_factors` proves that if both merge orders succeed, each result substitution factors through the other on the metavariables of the original constraints. `merge_success_swap_supported` proves that if `merge s s'` succeeds and `supported s' s.(constraints)` holds, then `merge s' s` also succeeds. `extend_complete` assumes `supported`: the new constraints are patterns after applying the current assignment and normalising. For a valid session under this condition, failure means there is no typed solution; outside it, `invalid_problem` reports an unsupported input. `extend_anchored_no_invalid`, `extend_anchored_failure`, and `extend_anchored_complete` give the same guarantees under `supported_anchored`, which `supported_anchoredb` decides. The kernel executes `semantic_normalise` from [`STLC.v`](theories/System/STLC.v), which is proved α-equivalent to `NbE`, the function extracted from the normalisation proof.

- [x] Reordering HOPU session merges. If both bracketings of three sessions succeed and the first session is valid, `merge_assoc_mutual_factors` proves that each result substitution factors through the other on the original metavariables. For a finite tree of pattern sessions, `merge_tree_success_supported` proves that the merge succeeds exactly when the combined constraints have a typed solution. Reordering the leaves or changing the bracketing preserves success (`merge_tree_success_permutation`), and the successful substitutions factor through one another (`merge_tree_mutual_factors`). [Examples](theories/Applications/HOPUSessionExamples.v)

- [x] Capture-avoiding copying. [`Copy.v`](theories/System/Copy.v) specifies the copy relation of Miller and Nadathur on named STLC terms, and [`CopySolver.v`](theories/System/CopySolver.v) executes copy goals through HOPU sessions without fuel. `run` reports every failure as `None`; `run_diagnostic` reports the kind of failure, and `run_diagnostic_erase` proves that erasing it gives `run`. `FolCopy` in [`FolFramework.v`](theories/System/FolFramework.v) returns the computed FOL substitution and proves its correctness and totality. `PASolver` in [`PeanoSchema.v`](theories/Godel/PeanoSchema.v) builds Hilbert proofs in PA on these operations: `pa_axiom` selects an axiom, `pa_induction` generates the base and step goals, and `pa_solve` combines arithmetic simplification with induction.

- [x] Decidable instance checking for contextual axiom schemata. For a schema `S` in context `xs` satisfying `matching_anchoredb xs S = true` and equipped with an `automatic_condition xs S` instance, `AxiomSchema.instance_of_dec` decides whether a formula is an instance up to α-equivalence. (`Definition instance_of_dec` and `Lemma instance_of_iff_found` in [`FolFramework.v`](theories/System/FolFramework.v))

- [x] A simple replica of `eutt`. (`Instance eutt`, `Instance itree_MonadLaws_eutt`, and `Instance itree_MonadIterSpec_eutt` in [`BasicITreeTh.v`](theories/System/BasicITreeTh.v))

- [x] For a graph given by successor lists, with decidable vertex equality and a finite list containing every edge target, strong normalisation from a vertex is equivalent to the absence of a reachable cycle, and an infinite execution exists iff a cycle is reachable. (`Theorem sn_iff_no_reachable_cycle` and `Theorem forever_iff_reachable_cycle` in [`Graph.v`](theories/Data/Graph.v)) Verified DFS on pairs of binary natural numbers decides global strong normalisation under the same condition on edge targets. (`Theorem cycle_none_iff` in [`DFS.v`](theories/Control/DFS.v))

- [x] Cycle detection in undirected graphs whose edges are two-element sets of distinct vertices. Given decidable vertex equality, successor lists that list exactly the neighbours of each vertex, and a finite list containing every neighbour, `cycleb` returns `true` iff the graph has a cycle through at least three distinct vertices. (`Theorem cycleb_spec` and `Corollary cycleb_false_spec` in the `Graph` module of [`Graph.v`](theories/Data/Graph.v))

- [x] Hoare logic for SmallLang, a while language over the integers whose assertions are first-order formulae of `L_Z`. Derivable triples are sound for partial correctness, and the weakest liberal precondition of a loop is the greatest fixed point of its one-step unfolding. For an annotated command, if no assignment satisfies the negation of the formula that collects its verification conditions and the implication from the precondition to its computed precondition, the triple for the command without annotations is derivable. Cook's relative completeness holds when the consequence rule takes its implications from `T_Z`, the set of sentences true in `ℤ`: if every terminating run of `C` from a state satisfying `P` ends in a state satisfying `Q`, then `{P} C {Q}` is derivable. The proof expresses the weakest liberal precondition of any command and postcondition by a first-order formula, encoding finite execution traces with a β-function. A triple is derivable iff some annotation of the command has verification conditions derivable from `T_Z` and a computed precondition that `P` implies in `T_Z`. (`Theorem hoare_sound`, `Theorem Wp_while`, and `Theorem vcgen_sound` in the `SmallLang` module, `Theorem wp_frm_spec` in the `SmallLangEncoding` module, and `Theorem cook_relative_completeness`, `Corollary hoare_iff_Wp`, and `Theorem hoare_iff_exists_annotation` in the `SmallLangCompleteness` module of [`SmallLang.v`](theories/System/SmallLang.v), with examples in [`SmallLangExamples.v`](theories/Applications/SmallLangExamples.v))

### 2.5. Formal languages and automata

- [x] The pumping lemma for regular expressions. (`Theorem pumping_lemma` in [`Regex.v`](theories/Control/Regex.v))

- [x] With decidable character equality, regular-expression simplification preserves the language and never increases the number of constructors. (`Theorem reduce_regex_spec` and `Theorem reduce_regex_size` in [`Regex.v`](theories/Control/Regex.v))

- [x] Thompson's construction from regular expressions to ε-NFAs. (`Corollary thompson_accepts` and `Corollary thompson_rules_accepts` in [`Automata.v`](theories/Data/Automata.v))

- [x] The subset construction from ε-NFAs to DFAs; the DFA accepts a word with the least tag among those the ε-NFA accepts it with. (`Theorem powerset_correct` in [`Automata.v`](theories/Data/Automata.v))

- [x] Hopcroft's algorithm preserves the language of a DFA and returns a minimal DFA. (`Theorem hopcroft_accepts` and `Theorem hopcroft_isMinimal` in [`Automata.v`](theories/Data/Automata.v))

- [x] Conversion from total or partial DFAs to regular expressions using Kleene's recurrence with a Floyd–Warshall table. Given an alphabet that lists every character and decidable character equality, the resulting expression matches exactly the words accepted with the specified tag. (`Theorem to_regex_total` and `Theorem to_regex_partial` in [`Automata.v`](theories/Data/Automata.v)) Kleene's theorem characterises regular-expression languages exactly as those accepted by total tagged DFAs, and the Regex → DFA → Regex roundtrip preserves the language. (`Theorem regular_iff_dfa` and `Corollary regex_dfa_roundtrip` in the same file.)

- [x] Soundness and completeness of Kozen's axioms of Kleene algebra for the equivalence of regular expressions. `KleeneDeduction.derivable e e'` means that `e = e'` is derivable from the axioms. A derivable equation holds in any Kleene algebra under any interpretation of the characters, so derivably equal expressions denote the same language; this assumes neither a finite alphabet nor decidable character equality. (`Theorem sound` and `Theorem regex_sound` in the `KleeneDeduction` module of [`Regex.v`](theories/Control/Regex.v)) Conversely, for an alphabet with decidable equality and a list containing every character, expressions denoting the same language are derivably equal. (`Theorem interpret_inclusion` and `Theorem regex_complete` in the `FiniteKleeneCompleteness` module of [`Automata.v`](theories/Data/Automata.v))

- [x] Three descriptions of the language of a context-free grammar coincide: derivations in the grammar, derivations in the augmented grammar, and rightmost derivations in the augmented grammar. (`Theorem three_descriptions_of_language` in [`CFGrammar.v`](theories/Control/CFGrammar.v))

- [x] The viable-prefix theorem: the LR(0) items reached by reading `γ` are exactly the items valid for `γ`. (`Theorem goto_word_valid_prefix_iff` in [`CFGrammar.v`](theories/Control/CFGrammar.v))

- [x] The LALR(1) lookaheads computed from the LR(0) automaton are exact: `A → ω` can be reduced in state `q` on lookahead `t` iff some rightmost derivation `S' ⇒rm* α A t z` has `αω` leading to `q`. (`Theorem construct_can_reduce_grammar_iff` in [`Automata.v`](theories/Data/Automata.v))

- [x] Nontermination certificates for pushdown systems. A head is a pair of a control state and a stack symbol. In the head graph of a list of pushdown rules, a path of positive length leads from one head to another iff the system, started with the first head alone on the stack, reaches the second head above some stack after a positive number of steps. Let the control states and the stack symbols have decidable equality. A certificate consists of a head and two traces of rule indices, `stem` and `loop`. If a certificate passes `check initial head`, then for some stacks `α` and `β`, replaying `stem` from `initial` reaches `head` above `α`, and replaying `loop` from `head` above `βⁿα` reaches `head` above `βⁿ⁺¹α` for any `n`, so the system runs forever from `initial`. A certificate that passes `check initial head` exists iff `head` is reachable from `initial` in the head graph and lies on a cycle of positive length there, and in that case `generate` returns one. (`Theorem head_positive_iff` in the `Pushdown` module, and `Lemma check_pump`, `Corollary check_sound`, `Corollary check_initial_forever`, `Theorem check_complete`, `Theorem check_heads_iff`, and `Definition generate` in the `PushdownCertificate` module of [`Automata.v`](theories/Data/Automata.v))

### 2.6. Verified lexer generator and parser generator

- [x] Verified lexer generator. Given an alphabet that lists every character, `LGS.prepare` compiles a list of regular expressions to a DFA (Thompson's construction, the subset construction, Hopcroft's minimisation, and dead-state removal), and fails iff some rule matches the empty word. The scanner `LGS.scan_all` returns `tokens` iff `tokens` is the maximal-munch tokenisation of the input, where earlier rules win ties, and fails iff no such tokenisation exists. (`Theorem build_accepts`, `Theorem prepare_None`, `Theorem scan_one_correct`, `Theorem scan_all_correct`, and `Corollary scan_all_rejects` in [`LGS.v`](theories/System/LGS.v))

- [x] Verified right-context lexer generator. `Module LGS2` of [`LGS.v`](theories/System/LGS.v) accepts `plain R` and `trailing R R'`, including rules whose body and right context both have variable length. Selection maximises the combined length, then prefers the earlier rule, then the longest body within that rule. Only the body becomes a lexeme; the context remains in the input. Preparation rejects nullable bodies and permits nullable contexts. Success, failure, input preservation, SN termination, compiled execution, and compatibility with plain LGS rules are proved. Computed examples are in [`LGS2Examples.v`](theories/Applications/LGS2Examples.v).

- [x] Verified LALR(1) parser generator. Let `G` be a well-formed grammar whose nonterminals are all productive. `G` is LALR(1), a property defined from valid prefixes and item cores, iff the generated table has no conflict. If `G` is LALR(1), then `G` is LR(1), `build_prepared G` succeeds, and the generated parser returns the tree `τ` on input `x` iff `τ` is a parse tree of `x`, succeeds iff `x ∈ L(G)`, and fails iff `x ∉ L(G)`. (`Theorem grammar_LALR1_iff_conflict_free`, `Theorem grammar_LALR1_isLR1`, and `Theorem lalr1_generator_correct` in [`AdvancedPGS.v`](theories/System/AdvancedPGS.v))

- [x] Parser generation with yacc-style precedences. `PGS.build G` succeeds iff `G` is well-formed, its nonterminals are all productive, and the precedences settle every conflict. When it succeeds, `build_prepared G` succeeds iff the generated parser terminates on every input. Termination is proved as strong normalisation, without fuel. The prepared parser returns exactly the parse trees selected by the grammar's precedence rules, and fails iff no selected parse tree exists. (`Theorem build_spec` in [`PGS.v`](theories/System/PGS.v), and `Theorem build_prepared_totality_iff`, `Theorem build_prepared_divergence_iff`, `Theorem build_prepared_selected_iff`, and `Theorem build_prepared_selected_failure_iff` in [`AdvancedPGS.v`](theories/System/AdvancedPGS.v)) On a looping table, `PGS.build_prepared_diagnostic` reports a finite certificate. Replaying it verifies that the parser runs forever on the concrete word recovered by `PGS.Negative.input`. A certificate that passes `PGS.Negative.check P` exists iff the parser of the table `P` runs forever on some finite input. (`Theorem check_sound` in the `Negative` module and `Theorem negative_certificate_iff` in [`PGS.v`](theories/System/PGS.v)) The compressed diagnostic `PGS.build_prepared_diagnostic_compressed` returns a shared pop-derivation DAG. Its checker verifies exponentially long runs directly, and `PGS.bounded_negative_certificate_iff` relates polynomial-size certificates to divergence on a finite input. (`Theorem check_sound` in the `Negative.Compressed` module, and `Theorem compressed_negative_certificate_iff`, `Theorem bounded_negative_certificate_iff`, `Theorem build_prepared_diagnostic_compressed_counterexample`, and `Theorem build_prepared_diagnostic_compressed_erases` in [`PGS.v`](theories/System/PGS.v)) [Examples](theories/Applications/PGSNonterminationExamples.v)

- [x] The trees returned by the generated parser, described by the priorities alone. Whenever `PGS.build_prepared G` returns `prepared`, `PGS.run prepared x` returns `τ` iff `τ` is a parse tree of `x` without a priority violation: a position where the action required by the tree (a shift at a leaf, a reduction at an internal node) fails to outrank another grammar candidate in the same context, including a tie or an unranked conflict. `build_run_priority_iff` gives the same equivalence for the runner that takes a termination proof. (`Theorem build_prepared_priority_iff` and `Corollary build_run_priority_iff` in [`AdvancedPGS.v`](theories/System/AdvancedPGS.v)) In [`PGSPriorityExamples.v`](theories/Applications/PGSPriorityExamples.v), where `*` binds more tightly than `+` in `A → a | A + A | A * A`, the parser returns `a+(a*a)` on `a+a*a`, and `mixed_priority_offending_subtree` shows that the other parse tree `(a+a)*a` violates the priorities. On `a+a+a`, a left- or right-associative `+` gives the left- or right-nested tree, and a non-associative `+` gives an `UnexpectedToken` error at `+`.

- [x] A reusable verified frontend API. [`VerifiedFrontend.v`](theories/System/VerifiedFrontend.v) separates `FrontendInput`, generated `FrontendArtifacts`, and `CompiledFrontend Input Artifacts`. The artifacts contain frozen execution tables and proofs connecting them to the generators, so calling `lexer`, `tokenize`, `parser`, or `run_string` only interprets those tables. The optimized runners are proved equal to the reference runners and retain their soundness, completeness, failure, and SN termination results.

### 2.7. Example: a C99 frontend

[`C99.v`](theories/Applications/C99.v) supplies the 237-production C99 syntax grammar of Jutta Degener as a `FrontendInput`, prepares its artifacts once in `C99Generated`, and instantiates `C99` and `C99Tokens`. The latter keeps a `Token.t` in each leaf, containing a named token kind and the exact source spelling:

```coq
Require Import PnV.System.VerifiedFrontend.
Require Import PnV.Applications.C99.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* Characters -> tagged lexemes, including whitespace and comments. *)
Eval compute in C99.lexer hello_world_characters.
(* Characters -> tokens with named kinds and source spellings. *)
Eval compute in C99Tokens.tokenize hello_world_characters.
(* Source text -> a tree whose leaves contain those tokens. *)
Eval compute in C99Tokens.run_string hello_world.
(* Recover the leaf tokens in source order. *)
Eval compute in either (fun _ : C99Tokens.Core.Failure => None) (fun tau : C99Tokens.tree => Some (C99Tokens.tokens tau)) (C99Tokens.run_string hello_world).
```

The frontend processes ASCII C99 syntax after preprocessing; preprocessing and the contextual classification of typedef names are outside this input module.

## 3. Contents of `theories/`

### [theories/Applications/](theories/Applications)

- `C99.v` : A verified frontend for the C99 syntax grammar of Jutta Degener.

- `C99Token.v` : Names for the 87 terminals of the C99 grammar.

- `CallableExamples.v` : Examples of the call notation `.@` on options, vectors, functors, state monads, finite maps, tries, shared words, and primitive recursive functions.

- `ClassicalFolProofModeExamples.v` : Proof-mode examples with complete types and satisfaction in structures, and examples of embeddings, diagrams, and the Löwenheim-Skolem theorems.

- `CopyExamples.v` : Examples of the copy kernel: the untyped λ-calculus and capture-avoiding FOL substitution.

- `CopyPerformance.v` : Scaling tests of the copy kernel, with the expected answers checked.

- `FolFrameworkExamples.v` : Examples of the first-order logic framework and its axiom schemata.

- `FolProofModeExamples.v` : Examples of the proof mode in pure logic, Peano arithmetic, and set theory, of schemata in higher-order abstract syntax, and of natural deduction and the sequent calculus.

- `GodelLanguageExamples.v` : The incompleteness theorems for an extension of the arithmetic language by a constant, a ternary function, and a unary predicate.

- `HOPUExamples.v` : Examples of higher-order pattern unification.

- `HOPUPerformance.v` : Scaling families for the HOPU solver, with the returned assignments checked against the original equations.

- `HOPUSessionExamples.v` : Examples of incremental HOPU sessions: refinement, merging, and identifier collisions.

- `Index.v` : Accumulates all source files outside `theories/Applications/` and checks their consistency.

- `LGS2Examples.v` : Computed examples of the right-context lexer generator.

- `PeanoSolverExamples.v` : Hilbert proofs in PA built by `PASolver` and `pa_lia`.

- `PeanoSolverPerformance.v` : Timings of `PASolver` on open terms.

- `PGSNonterminationExamples.v` : Nontermination certificates of looping parser tables, and a grammar whose generated parser runs forever on a two-token input.

- `PGSPriorityExamples.v` : Parse trees selected by precedences and associativity in the grammar `A → a | A + A | A * A`.

- `RegexExamples.v` : Examples of regular-expression simplification.

- `SetoidExamples.v` : Examples of the setoid equality `==`, its Leibniz lift `≈`, and the strong bisimulation `≈ᵇ` of interaction trees.

- `SmallLangExamples.v` : Examples of SmallLang: verification conditions, Hoare triples, and weakest preconditions.

- `ZfcFramework.v` : ZFC in the contextual axiom-schema framework.

### [theories/Control/](theories/Control)

- `CFGrammar.v` : Context-free grammars, rightmost derivations, LR(0) items, and the viable-prefix theorem.

- `Category.v` : Basic theory on category.

- `DFS.v` : Verified depth-first search on finite digraphs whose vertices are pairs of binary natural numbers.

- `Monad.v` : Basic definitions about monad, monad iteration, and monad transformers.

- `Regex.v` : Regular expressions: the pumping lemma, simplification, and Kleene-algebra deduction.

- `Traverse.v` : Monadic traversal of lists.

- `Worklist.v` : A worklist algorithm computing finite closures, terminating by strong normalisation.

### [theories/Data/](theories/Data)

- `Aczel.v` : Aczel's type theoretic interpretation of set theory.

- `Automata.v` : ε-NFAs, DFAs, and the constructions between them and regular expressions; LR(0) and LALR(1) automata; pushdown systems and their nontermination certificates.

- `BalancedTree.v` : Balanced binary trees.

- `BinaryTrie.v` : Finite maps and sets keyed by binary natural numbers or by pairs of them.

- `FiniteMap.v` : Finite partial maps as sorted association lists.

- `FiniteSet.v` : Finite sets as sorted lists.

- `Graph.v` : Basic graph theory: reachability, cycles, and labelled transition systems.

- `HsOrd.v` : Haskell-style comparison functions compatible with a partial order.

- `ITree.v` : Basic definitions on interaction tree.

- `NumRepr.v` : Number representation.

- `SymbolDictionary.v` : Dictionaries encoding symbols as binary natural numbers.

- `Vector.v` : Replaces `Stdlib.Vectors.VectorDef.t`.

### [theories/Godel/](theories/Godel)

- `Arith1.v` : The language of arithmetic, its standard structure, and the theory `Q`.

- `Arith2.v` : Codes of terms and formulae, and their primitive recursive operations.

- `ArithLanguage.v` : Transport of arithmetic proofs along a signature inclusion.

- `ClassicalGodel.v` : Classical corollaries of the incompleteness theorems; the only file of the Gödel development that uses classical axioms.

- `Diagonal.v` : The diagonal lemma, independent of the signature.

- `FolCoding.v` : An interface for effective syntax, and a proof checker derived from it.

- `FolSyntaxCoding.v` : Presentations numbering the symbols of a language with primitive recursive validity tests.

- `Godel1.v` : Gödel's first incompleteness theorem and Tarski's theorem.

- `Godel2.v` : Löb's theorem and Gödel's second incompleteness theorem.

- `GodelLanguage.v` : The first and second incompleteness theorems for extensions of the arithmetic language.

- `GodelLanguageRosser.v` : The Gödel–Rosser theorem for extensions of the arithmetic language.

- `GodelRosser.v` : The Gödel–Rosser theorem.

- `Kleene.v` : Kleene's normal form, the universal program, and the computational first incompleteness theorem.

- `Lob.v` : Löb's theorem and the abstract second incompleteness theorem over an arbitrary language.

- `PeanoArith1.v` : The recursive presentation `PA_rec` of Peano arithmetic.

- `PeanoArith2.v` : Proofs in PA: substitution lemmas and the least number principle.

- `PeanoArith3.v` : Order properties in PA.

- `PeanoCertificates.v` : Representability in PA: division, multiples, certificates, and the beta function.

- `PeanoCoding.v` : The coding of histories, lists, and nodes in PA.

- `PeanoDerivability.v` : Bounded truth, formula completeness, and the derivability conditions for `PA_rec`.

- `PeanoLanguage.v` : Peano arithmetic in an extension of the arithmetic language, and its derivability conditions.

- `PeanoLinearArithmetic.v` : Certified linear arithmetic for PA: accepted certificates as Hilbert derivations from `PA_rec`, and counterexamples in the natural numbers.

- `PeanoNumeralEvaluation.v` : Numeral evaluation and numeral order in PA.

- `PeanoNumeralProofs.v` : Code generators of Hilbert proofs from `Q`, defined as functions on numbers.

- `PeanoPrograms.v` : Programs, composition, and minimization represented in PA.

- `PeanoProofRules.v` : Substitution traces and proof rules on codes.

- `PeanoQuotedFormulae.v` : Term evaluation, atomic completeness, and quotation in PA.

- `PeanoRecursion.v` : Sequences, traces, and primitive recursion represented in PA.

- `PeanoSchema.v` : Peano arithmetic from contextual axiom schemata, and `PASolver`.

- `PeanoSchemaCoding.v` : Numerical certificates for schema applications.

- `PeanoSubstitutionChecking.v` : Substitution checking and free variables on codes.

- `PeanoSyntaxChecking.v` : Proof syntax, provability, proof checking, and quotation checking on codes.

### [theories/Logic/](theories/Logic)

- `AdvancedFol.v` : Henkin extensions of first-order languages.

- `BasicFol.v` : Basic definitions of First-Order Logic.

- `BasicFol2.v` : Extra definitions of First-Order Logic: languages augmented with Henkin constants.

- `ClassicalAdvancedFol.v` : Completeness and compactness for languages of arbitrary cardinality, the Löwenheim-Skolem theorems, diagrams, Stone spaces of types, and the classical equivalences between the Hilbert calculus, NK, and LK.

- `ClassicalFol.v` : The meta-theory on Classical First-Order Logic--such as Soundness Theorem and Completeness Theorem.

- `ClassicalPropositionalLogic.v` : The Soundness, Completeness, and Compactness Theorem for PropositionalLogic.

- `ExtraFol.v` : First-order theories and structures, isomorphism invariance, and the Tarski-Vaught criterion.

- `FolEmbedding.v` : Language inclusions, preserving the sorts and arities of symbols.

- `HilbertFol.v` : Basic facts about Hilbert calculus for First-Order Logic.

- `HilbertFol2.v` : Advanced facts about Hilbert calculus for First-Order Logic.

- `IntegerFol.v` : The language `L_Z` and the theory `T_Z` of the integers, and certified linear arithmetic over them.

- `LinearArithmetic.v` : Certificates of linear arithmetic, their checker, and their search.

- `MuRec.v` : Basic facts about μ-recursive functions.

- `PrimRec.v` : Basic facts about primitive recursive functions.

- `ProofTheoryFol.v` : Natural deduction NK and the sequent calculus LK with cut elimination, and their equivalence with the Hilbert calculus.

- `PropositionalLogic.v` : Constructive meta-theory on the Propositional Logic, Weak Completeness Theorem for PropositionalLogic.

### [theories/Math/](theories/Math)

- `BooleanAlgebra.v` : Basic theory on Boolean algebras.

- `ClassicalCardinal.v` : Classical cardinal arithmetic.

- `ClassicalDomainTheory.v` : Classical domain theory.

- `ClassicalSetTheory.v` : Classical set theory.

- `ClassicalTopology.v` : Classical topology: closed and clopen sets, and bases.

- `DomainTheory.v` : Constructive domain theory.

- `OrderTheory.v` : Basic order theory.

- `SetTheory.v` : Constructive set theory.

- `ThN.v` : Basic facts about the natural numbers.

### [theories/Prelude/](theories/Prelude)

- `ClassicalFacts.v` : Facts about `CIC + (classic : forall P, P \/ ~ P)`, and the class `ClassicalAxioms` of choice and extensionality axioms.

- `ConstructiveFacts.v` : Facts about CIC.

- `Notations.v` : Reserves all notations to avoid the conflict.

- `PnVTacs.v` : Tactics of the library.

- `Prelude.v` : The prelude.

- `Quotient.v` : Quotient types, postulated by the axiom `Quotient_always_exists`.

- `SfLib.v` : A copy of `snu-sf/sflib.v`.

- `X.v` : List utilities, reflexive transitive closures, and strong normalisation.

### [theories/System/](theories/System)

- `AdvancedPGS.v` : The correctness of the LALR(1) parser generator and of precedence selection.

- `BasicITreeTh.v` : A basic theory on interaction trees.

- `ClassicalFolProofMode.v` : Soundness of the proof mode in structures, and the `iModel` tactic.

- `Copy.v` : The copy relation on named terms: the specification of capture-avoiding substitution.

- `CopySolver.v` : The copy kernel: a solver for copy goals on HOPU sessions.

- `FolExternal.v` : An external first-order vocabulary, independent of the internal formula representation.

- `FolFramework.v` : A First-Order Logic Framework with contextual axiom schemata.

- `FolLiaProofMode.v` : The `iLia` tactic: linear arithmetic over selected named hypotheses of the proof mode.

- `FolProofMode.v` : A proof mode for Hilbert-calculus derivations with named hypotheses, and axiom schemata in higher-order abstract syntax.

- `HOPU.v` : Higher-order pattern unification: problems, solutions, and the kernel.

- `HOPUInvariants.v` : Invariants of the HOPU kernel states.

- `HOPUSolver.v` : Results about the HOPU solver, and incremental sessions.

- `Lambda1.v` : Basic definitions for Church-style stlc.

- `Lang.v` : Some formal languages.

- `LGS.v` : A verified lexer generator.

- `P.v` : Names: printing and parsing by base 36.

- `PGS.v` : A verified parser generator.

- `Scan.v` : Iterating a scanner over the input, terminating by strong normalisation.

- `SmallLang.v` : Hoare logic for a while language over the integers: soundness, verification conditions, and Cook's relative completeness.

- `STLC.v` : Basic theorems for Church-style stlc.

- `TokenTree.v` : Parse trees whose leaves carry a token kind and its source spelling.

- `VerifiedFrontend.v` : A reusable verified frontend API.

## 4. References

### Source Code

1. [sflib](https://github.com/snu-sf/sflib)
1. [stdpp](https://plv.mpi-sws.org/coqdoc/stdpp)
1. [DmxLarchey/Murec_Extraction](https://github.com/DmxLarchey/Murec_Extraction)
1. [CoqGym/goedel](https://github.com/princeton-vl/CoqGym/tree/master/coq_projects/goedel)
1. [ernius/formalmetatheory-stoughton](https://github.com/ernius/formalmetatheory-stoughton)
1. [uds-psl/Constructive Analysis of First-Order Completeness](https://github.com/uds-psl/fol-completeness-theorems)
1. [snu-sf/Ordinal](https://github.com/snu-sf/Ordinal)
1. [Damhiya/Logos](https://github.com/damhiya/Logos)
1. [Lean Zulip Chat (1)](https://leanprover.zulipchat.com/#narrow/stream/270676-lean4/topic/Bug.20in.20kernel.20level.20normalization/near/306169266)
1. [DeepSpec/Interaction Trees](https://github.com/DeepSpec/InteractionTrees)
1. [Jutta Degener's ANSI C grammar (C99)](https://www.quut.com/c/ANSI-C-grammar-y-1999.html)

### Literature

1. [A note written by Jayadev Misra](https://www.cs.utexas.edu/users/misra/Notes.dir/KnasterTarski.pdf)
1. [Constructive Completeness Proofs and Delimited Control](https://theses.hal.science/pastel-00530424)
1. [A Mathematical Introduction to Logic](https://www.amazon.com/Mathematical-Introduction-Logic-Herbert-Enderton/dp/0122384520)
1. [The Lambda Calculus: Its Syntax and Semantics](https://api.pageplace.de/preview/DT0400.9780080933757_A23543814/preview-9780080933757_A23543814.pdf)
1. [The Power of Parameterization in Coinductive Proof](https://plv.mpi-sws.org/paco/ppcp.pdf)
1. Andrei Popescu and Dmitriy Traytel, A Formally Verified Abstract Account of Gödel's Incompleteness Theorems (CADE 2019)
1. Dale Miller and Gopalan Nadathur, Programming with Higher-Order Logic (Cambridge University Press, 2012)
1. Dexter Kozen, A Completeness Theorem for Kleene Algebras and the Algebra of Regular Events (Information and Computation, 1994)

## 5. Thanks to

- [Soonwon Moon](https://sf.snu.ac.kr/soonwon.moon)
- [Hanul Jeon](https://hanuljeon95.github.io)
- [Clare Jang](https://ailrun.github.io)
- [Jaehyung Lee](https://sf.snu.ac.kr/jaehyung.lee)

## 6. License

PnVRocqLib is distributed under the BSD 2-Clause License; see [`LICENSE`](LICENSE). The exceptions are the following parts, which are distributed under the licenses of the works they are adapted from; the header of each file says which parts these are.

- The parts of [`ConstructiveFacts.v`](theories/Prelude/ConstructiveFacts.v) adapted from the Coq standard library : the GNU Lesser General Public License Version 2.1; see [`LICENSES/LGPL-2.1.txt`](LICENSES/LGPL-2.1.txt).

- The parts of [`ConstructiveFacts.v`](theories/Prelude/ConstructiveFacts.v) adapted from [an answer on Proof Assistants Stack Exchange](https://proofassistants.stackexchange.com/a/5248) : CC BY-SA 4.0; see [`LICENSES/CC-BY-SA-4.0.txt`](LICENSES/CC-BY-SA-4.0.txt).

- The section `UNBOUNDED_MINIMIZATION` of [`MuRec.v`](theories/Logic/MuRec.v), adapted from [Murec_Extraction](https://github.com/DmxLarchey/Murec_Extraction) : CeCILL v2.1; see [`LICENSES/CeCILL-2.1.txt`](LICENSES/CeCILL-2.1.txt).

The following files contain code adapted from other projects, and their headers carry the notices of those projects:

- [`SfLib.v`](theories/Prelude/SfLib.v) : [sflib](https://github.com/snu-sf/sflib) (BSD 2-Clause).

- [`ConstructiveFacts.v`](theories/Prelude/ConstructiveFacts.v) : [std++](https://gitlab.mpi-sws.org/iris/stdpp) (BSD 3-Clause), the [Coq standard library](https://github.com/coq/coq) (LGPL 2.1), [mathlib4](https://github.com/leanprover-community/mathlib4) (Apache 2.0; see [`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt)), and [an answer on Proof Assistants Stack Exchange](https://proofassistants.stackexchange.com/a/5248) (CC BY-SA 4.0).

- [`MuRec.v`](theories/Logic/MuRec.v) : [Murec_Extraction](https://github.com/DmxLarchey/Murec_Extraction) (CeCILL v2.1).

- [`PrimRec.v`](theories/Logic/PrimRec.v) and [`HilbertFol.v`](theories/Logic/HilbertFol.v) : [goedel](https://github.com/rocq-community/goedel) (MIT).

- [`ITree.v`](theories/Data/ITree.v) and [`BasicITreeTh.v`](theories/System/BasicITreeTh.v) : [Interaction Trees](https://github.com/DeepSpec/InteractionTrees) (MIT).

- [`Aczel.v`](theories/Data/Aczel.v), [`SetTheory.v`](theories/Math/SetTheory.v), [`ClassicalSetTheory.v`](theories/Math/ClassicalSetTheory.v), and [`ClassicalCardinal.v`](theories/Math/ClassicalCardinal.v) : [Ordinal](https://github.com/snu-sf/Ordinal) (MIT).

[`BasicFol.v`](theories/Logic/BasicFol.v) and [`STLC.v`](theories/System/STLC.v) follow the developments of [formalmetatheory-stoughton](https://github.com/ernius/formalmetatheory-stoughton) and [Logos](https://github.com/damhiya/Logos), respectively, and credit them in their headers.
