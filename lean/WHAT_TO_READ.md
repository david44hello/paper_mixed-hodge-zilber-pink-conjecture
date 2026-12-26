# What to read

This guide explains what the Lean files prove about *The Mixed Hodge Zilber–Pink Conjecture Proven, Disproving a Published Density Test* (version 3) and where each definition, proof, and explicit hypothesis lives.

The doc comments in the library are brief summaries; they do not always repeat every hypothesis of a helper declaration. What is proved is the Lean statement, not the comment above it.

## The short version

1. The shared pure-Mathlib definitions are in `MixedHodgeZP/Defs.lean`, and the 14 compared statements are in `RegistryChallenge.lean`. To inspect what `lake comparator` checks, read `RegistryChallenge.lean`.
2. Every proof in the repository uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
3. This is a **partial formalization**. Core algebraic, Lie-theoretic, linear-algebraic, and Hodge-structural results—including the Section 1.2 rank-2 irrational and non-`ℝ`-split mixed Hodge structure counterexamples, Siegel flag-orbit dimensions (`1, 3, 6, 10`), Takagi unitary-congruence diagonalization, the Hermitian Jordan triple hyperplane obstruction (`g ≥ 3`), the codimension-`≥ 2` theorem for proper conjugate-stable Lie subalgebras of `sp_{2g}(ℂ)`, the simple Lie subdirect product theorem, the Hermitian spectral trace-rank bound, and `Π_E` idempotency—are proved directly from Mathlib and the vendored 43-file Apache-2.0 subset of Tau Ceti (`lean/TauCeti/`).
4. The full geometric theorems and intermediate geometric steps (Theorems 2.2, 5.2, 6.3, 7.1, 7.2, 8.1, Corollary 7.3, Propositions 3.2 and 4.2, and Lemmas 3.1, 5.1, and 8.2) are proved conditionally from explicit typed theorem parameters and input structures that bundle **both** cited external theorems / unformalized algebraic-geometric realizations **and** intermediate geometric or arithmetic steps proved in the paper itself (Sections 2.1–2.3, 3–5, 7.1, and 8.1–8.6) rather than in Lean.

## Main theorems and where they live

| Paper result (version 3) | Lean declaration | Module | Explicit hypotheses (cited, geometric, or intermediate paper steps) |
| --- | --- | --- | --- |
| Section 1.2 (irrational rank-2 & non-`ℝ`-split MHS counterexamples) | `sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2`, `sec12IrrationalMHS_untwistedStab_ne_MT`, `nonRSplitIMHS_tannakianMT_eq_affineUpper2`, `tateAdjoin_flagOrbitDim_eq` | `MixedHodgeZP/MumfordTate.lean`, `MixedHodgeZP/TannakianCriterion.lean` | none |
| Section 1.2 (Tannakian criterion equivalence) | `untwistedStab_eq_MT_iff_preservesWeight` | `MixedHodgeZP/TannakianCriterion.lean` | explicit weight-preserving tensor-invariant hypothesis for the reverse direction |
| Lemma 2.1 | `lemma_2_1_subquotient_opt_preservation` | `MixedHodgeZP/OptimaFiniteness.lean` | `hd_le`, `hInc_mono` (the underlying Lie-kernel increment formula and monotonicity `flagOrbitDim_increment_eq_ker`, `flagOrbitDim_increment_mono_subspace` are proved directly) |
| Theorem 2.2 | `thm1_pg_descent_computable_and_degree_bound` | `MixedHodgeZP/OptimaFiniteness.lean` | `PGPrintedInputs` (includes cited `[OAI]`/`[BPS]` inputs and intermediate steps from Sections 2.1–2.3 of the paper: `descent_differential_data`, `henumKCands_valid`, `hFiberDeg`, `hTelescope`) |
| Lemma 3.1, Proposition 3.2, Proposition 4.2, Lemma 5.1 | `lemma_3_1_spread`, `prop_3_2_anchor`, `prop_4_2_realize`, `lemma_5_1_constant_finiteness` | `MixedHodgeZP/OptimaFiniteness.lean` | `hEK_Lan`, `hDescendAnchor`, `hPureBase`/`hExtStep`, `hFiberDeg`/`hEnlarge` (algebraic, combinatorial, and inductive helper steps are proved directly while the geometric spread, anchor-quotient, MHM-realization, and fiber-enlargement conclusions enter as explicit hypotheses) |
| Theorem 5.2 | `thm2_all_optima_finiteness_and_degree_bound` | `MixedHodgeZP/OptimaFiniteness.lean` | `hStratum`, `hFinIncidence`, `hFiberDeg`, `hTelescope` (intermediate steps proved in Sections 2.3 and 3–5 of the paper) |
| Lemmas 6.1 and 6.2 | `lemma_6_1_deltaOpt_is_eOpt`, `lemma_6_2_local_codim_ineq` | `MixedHodgeZP/AtypicalAndDensity.lean` | `PeriodMapPrintedInputs` |
| Theorem 6.3 | `thm3_atypical_locus_finite_union`, `thm2_wired_to_thm3_atypical_finite_union` | `MixedHodgeZP/AtypicalAndDensity.lean`, `MixedHodgeZP/OptimaFiniteness.lean` | `PeriodMapPrintedInputs` and finiteness of `e`-optima (or `hStratum`) |
| Theorem 7.1 (symplectic, Takagi, Jordan triple, Lie subdirect product) | `flagOrbitDim_gsp_values`, `exists_unitary_congruence_diagonal`, `jordan_triple_no_hyperplane`, `sp_proper_hodge_subalgebra_codim_ge_two`, `subdirect_product_eq_top_of_simple_noniso`, `sp_noniso_of_ne` | `MixedHodgeZP/SymplecticJordan.lean` | none (`sp_proper_hodge_subalgebra_codim_ge_two` takes conjugate stability `hconj` as a hypothesis on `𝔥`) |
| Theorem 7.1 (blowup surface counterexample) | `thm4_blowup_counterexample` | `MixedHodgeZP/BlowupCounterexample.lean` | `BlowupSiegelSurfaceInputs` (encodes Siegel-modular pullback geometry and blowup incidence data from Section 7) |
| Theorem 7.2 (abstract topological density core) | `thm5_pure_analytic_dense` | `MixedHodgeZP/DensitySufficiency.lean` | `hGQ_dense`, `hPathLift`, `hCsub_open`, `hCsub_dense_in_C`, `hSubm_open` (steps proved in Section 7.1 of the paper) |
| Theorem 7.2 (full density equivalence) | `thm5_sufficiency_zariski_dense`, `thm5_full_equivalence`, `thm5_pure_analytic_dense_on_IVMHS` | `MixedHodgeZP/DensitySufficiency.lean`, `MixedHodgeZP/AtypicalAndDensity.lean` | `PeriodMapPrintedInputs`, Hodge-locus algebraicity, `Thm5PrintedInputs` |
| Corollary 7.3 (Parts 1 and 2) | `cor6_part1_equidimensional`, `cor6_part2_image_intersection_component` | `MixedHodgeZP/AtypicalAndDensity.lean` | Theorem 7.2 inputs and `Cor6ImageSliceInputs` |
| Section 8.1 (cycle-exception locus) | `eq_cycle_exception_on_variety` | `MixedHodgeZP/CyclesAndGriffiths.lean` | `hfinS` (finiteness of `e`-optima, supplied by Theorem 5.2) and `hPoint_ic` |
| Section 8.0 (`Π_E` idempotency) and Lemma 8.2 spectral bound | `piE_is_idempotent`, `hermitian_trace_le_mul_finrank_range` | `MixedHodgeZP/CyclesAndGriffiths.lean` | none |
| Lemma 8.2 (final trace-rank and binomial deduction) | `lemma_8_1_cycle_level` | `MixedHodgeZP/CyclesAndGriffiths.lean` | `A_op`, `hSym`, `hc`, `hLower`, `hUpper`, `hTraceEq`, `hHodgeCompl` (the positive bounded symmetric operator and Hodge-complement rank bound constructed in Section 8.2 via unitary representation theory and Pieri's rule) |
| Theorem 8.1, Part 1 | `thm6_part1_ceresa_independence` | `MixedHodgeZP/CyclesAndGriffiths.lean` | `CeresaFamilyInputs` (bundles cited `[Hain93]`/`[KerrTayou]` inputs together with Section 8.1–8.3 steps: `hfinSm`, `hd_ambient`, `dependence_to_kernel_and_level`) |
| Theorem 8.1, Part 2 | `thm6_part2_abelian_threefold_griffiths` | `MixedHodgeZP/CyclesAndGriffiths.lean` | `hHitEveryM` (bundles `CeresaFamilyInputs` together with Section 8.4/8.6 isogeny density, Torelli dominance, and field-of-definition embedding) |
| Theorem 8.1, Part 3 | `thm6_part3_elliptic_sym5_griffiths` | `MixedHodgeZP/CyclesAndGriffiths.lean` | `hRuddEveryM` and `RuddSym5FamilyInputs` (bundles cited `[RuddE]` nonvanishing together with Section 8.1/8.5/8.6 steps: `hfinUm`, `hd_ambient`, CM/non-CM dichotomy, translation-kernel bound, isogeny density, and field-of-definition embedding) |

`CLAIM_MAP.tsv` maps every headline claim to its Lean declaration(s) and records which declarations are compared in `RegistryChallenge.lean`.

## Detailed accounting of explicit hypotheses

Every unformalized theorem, geometric realization, and intermediate paper step is passed as an explicit Lean parameter rather than a custom axiom:

- **`PGPrintedInputs` (Theorem 2.2, Section 2):** encodes `k`-definability (`kClosure`), cited `[OAI]`/`[BPS]` inputs, and intermediate steps proved in Sections 2.1–2.3 of the paper: the mixed descent differential rank and kernel inequalities (`descent_differential_data`), primitive-recursive `k`-candidate enumeration and pairwise defect testing (`enumKCands`, `okTest`), Segre/hyperplane fiber degree bounds (`hFiberDeg`), and the Section 2.3 fiber-power defect-telescoping step (`hTelescope`). Given these inputs, the library proves `k`-descent of optima, computability (`Computable`) of the pruned listing, finiteness, and the recursive degree-sum bound.
- **Theorem 5.2 (`thm2_all_optima_finiteness_and_degree_bound`, Section 5):** assumes open-stratum finiteness (`hStratum`), finiteness of incidence optima (`hFinIncidence`), fiber degree bounds (`hFiberDeg`), and the Section 2.3 defect-telescoping inequality (`hTelescope`), steps proved in Sections 2.3 and 3–5 of the paper, and deduces finiteness for all relatively closed inputs by Noetherian induction on `natDim` and the uniform total-degree bound.
- **`PeriodMapPrintedInputs` (Lemmas 6.1–6.2, Theorem 6.3, Theorem 7.2, Corollary 7.3):** encodes algebraic period-map factorization (`[BBT, Thm 1.1]`, `[Khe, Thm 3.29]`), local conjugacy of Deligne cocharacters (`[OAI, Lem 6.2]`), local Hodge-locus equations (`[BPS, Thm 1 & Cor 2]`), Grauert–Remmert analytic branch dimension bounds, and `zariskiDim S.carrier Set.univ = d`.
- **`BlowupSiegelSurfaceInputs` (Theorem 7.1, Section 7):** encodes the Siegel-modular pullback geometry of `S = Bl_P(T)` inside `A_3 × A_4`. The underlying algebraic and Lie-theoretic ingredients (`flagOrbitDim_gsp_values`, `exists_unitary_congruence_diagonal`, `jordan_triple_no_hyperplane`, `sp_proper_hodge_subalgebra_codim_ge_two`, `subdirect_product_eq_top_of_simple_noniso`, `sp_noniso_of_ne`, and Baire countable avoidance on `ℙ^M(ℂ)`) are proved directly in `SymplecticJordan.lean` and `BlowupCounterexample.lean`.
- **`thm5_pure_analytic_dense` and `Thm5PrintedInputs` / `Cor6ImageSliceInputs` (Theorem 7.2 and Corollary 7.3, Section 7):** `thm5_pure_analytic_dense` proves topological density abstractly from explicit hypotheses assuming dense rational points `G_Q`, path lifting along the flag map (`hPathLift`), and openness, density, and open-map properties of the submersive locus (`hCsub_open`, `hCsub_dense_in_C`, `hSubm_open`), steps that the paper establishes in Section 7.1.
- **Lemma 8.2 (`lemma_8_1_cycle_level`) and Theorem 8.1 (`CeresaFamilyInputs`, `RuddSym5FamilyInputs`, `hHitEveryM`, `hRuddEveryM`, Section 8):** `lemma_8_1_cycle_level` formalizes the final trace-rank and binomial deduction of Lemma 8.2, taking as hypotheses the positive bounded symmetric operator `A_op` with trace `c * (g - 2) * t` and the Hodge-complement rank bound `hHodgeCompl` constructed in Section 8.2 via unitary representation theory and Pieri's rule. `CeresaFamilyInputs`, `RuddSym5FamilyInputs`, `hHitEveryM`, and `hRuddEveryM` bundle cited normal-function results (`[Hain93]`, `[KerrTayou]`, `[RuddE]`) together with steps proved in Sections 8.1–8.6 of the paper (finiteness of `e`-optima, ambient flag-orbit dimensions `m(a+b)` and `4m`, translation-kernel rank bounds, the CM/non-CM elliptic dichotomy, isogeny density, Torelli dominance, and field-of-definition descent). The Hermitian spectral bound, `Π_E` idempotency, translation-kernel dimension drop, exceptional-locus deduction, and linear-independence / infinite-rank deductions are proved in `CyclesAndGriffiths.lean`.

## Module organization

| Module | Contents |
| --- | --- |
| `MixedHodgeZP/Defs.lean` | Pure-Mathlib shared definitions (`IsQAlgebraicSubgroup`, `lieAlgebra`, `flagOrbitDim`, `SmoothQuasiProjectiveVariety`, `IsEOptimumOn`, `gspSubgroup`, `jordanTriple`, `PGPrintedInputs`, `piEProjector`, `CeresaFamilyInputs`, `RuddSym5FamilyInputs`) |
| `MixedHodgeZP/MumfordTate.lean` | Graded-polarizable mixed Hodge structures built on `TauCeti`, Tannakian Mumford–Tate groups, and the rank-2 irrational MHS |
| `MixedHodgeZP/VariationMHS.lean` | Integral local systems, graded-polarizable integral variations of mixed Hodge structure, and the upper half-plane elliptic variation |
| `MixedHodgeZP/QuasiProjective.lean` | Projective and relative Zariski topology, Krull dimension, strict special subvarieties, Hodge loci, and concrete examples (`𝔸^1`, `ℙ^1 \ {0, 1, ∞}`) |
| `MixedHodgeZP/TannakianCriterion.lean` | Section 1.2 Tannakian Mumford–Tate criterion, non-`ℝ`-split integral MHS, and Tate-twist flag-orbit invariance |
| `MixedHodgeZP/DensitySufficiency.lean` | Section 7.1 holomorphic nonvanishing, transverse linear-slice density, and abstract topological density (`thm5_pure_analytic_dense`) |
| `MixedHodgeZP/SymplecticJordan.lean` | Concrete `Sp_{2g}` and `GSp_{2g}`, Siegel flag-orbit dimensions, Takagi diagonalization, Hermitian Jordan triple obstruction, codimension-`≥ 2` theorem, and Lie subdirect product lemma |
| `MixedHodgeZP/BlowupCounterexample.lean` | Baire countable avoidance on `ℙ^M(ℂ)`, product Siegel groups `GSp_6 × GSp_8` and `GSp_2 × GSp_4 × GSp_8`, and Theorem 7.1 |
| `MixedHodgeZP/AtypicalAndDensity.lean` | Section 6 Lemmas 6.1–6.2, Theorem 6.3 (`thm3_atypical_locus_finite_union`), full Theorem 7.2 equivalence, and Corollary 7.3 |
| `MixedHodgeZP/OptimaFiniteness.lean` | Sections 2–5: Lemma 2.1, Theorem 2.2 (`thm1_pg_descent_computable_and_degree_bound`), Lemma 3.1, Propositions 3.2 and 4.2, Lemma 5.1, Theorem 5.2, and end-to-end wiring into Theorem 6.3 |
| `MixedHodgeZP/CyclesAndGriffiths.lean` | Section 8: Hermitian spectral bound, Lemma 8.2 (`lemma_8_1_cycle_level`), cycle-exception locus, `Π_E` idempotency, and Theorem 8.1 (Parts 1, 2, 3) |

## Vendored upstream library

The directory `lean/TauCeti/` contains a minimal 43-file Apache-2.0 transitive subset of the Tau Ceti Lean 4 library (`https://github.com/TauCetiProject/TauCeti`, commit `040e460d13a512f97280ca701265d75f71114490`), providing mixed Hodge structures, Deligne splittings, base-change maps, and polarizations. Original copyright headers are preserved in every vendored file.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
