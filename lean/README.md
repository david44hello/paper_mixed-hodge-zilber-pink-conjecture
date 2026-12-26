<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This is a partial formalization: core algebraic, Lie-theoretic, linear-algebraic, and topological results are proved directly from Mathlib and vendored Tau Ceti Hodge structures, while the full geometric theorems and intermediate geometric steps (Theorems 2.2, 5.2, 6.3, 7.1, 7.2, 8.1, Corollary 7.3, Propositions 3.2 and 4.2, and Lemmas 3.1, 5.1, and 8.2) are proved conditionally from explicit typed theorem parameters that include cited external results, unformalized geometric realizations, and intermediate geometric/arithmetic steps of this paper's own proof (proved in the paper rather than in Lean), with zero custom axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the proved theorems match the statements in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mixed-hodge-zilber-pink-conjecture/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: The Mixed Hodge Zilber–Pink Conjecture Proven, Disproving a Published Density Test

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture).

This folder is a partial Lean 4 (`v4.35.0`) formalization built on Mathlib and a vendored 43-file Apache-2.0 Hodge-theory subset of Tau Ceti (`TauCeti/`). No custom axioms are declared; every unformalized external theorem, geometric realization, and intermediate paper step enters openly as an explicit typed theorem parameter rather than being proved in Lean.

- **Section 1.2 (Tannakian Mumford–Tate criterion and rank-2 counterexamples):** proved directly from Mathlib and vendored `TauCeti` Hodge structures (`sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2`, `sec12IrrationalMHS_untwistedStab_ne_MT`, `nonRSplitIMHS_tannakianMT_eq_affineUpper2`, and `tateAdjoin_flagOrbitDim_eq`), with `untwistedStab_eq_MT_iff_preservesWeight` taking an explicit weight-preserving tensor-invariant hypothesis for the reverse implication.
- **Sections 2–5 (Lemma 2.1, Theorem 2.2, Lemma 3.1, Proposition 3.2, Proposition 4.2, Lemma 5.1, Theorem 5.2):** For Lemma 2.1, the Lie-kernel flag-orbit increment formula and specialization monotonicity (`flagOrbitDim_increment_eq_ker`, `flagOrbitDim_increment_mono_subspace`) are proved directly, while `lemma_2_1_subquotient_opt_preservation` deduces preservation of `e`-optima from explicit increment bounds (`hd_le`, `hInc_mono`). For Lemma 3.1 (`lemma_3_1_spread`), Proposition 3.2 (`prop_3_2_anchor`), Proposition 4.2 (`prop_4_2_realize`), and Lemma 5.1 (`lemma_5_1_constant_finiteness`), the algebraic, combinatorial, and inductive helper steps are proved directly, while the geometric spread, anchor-quotient, MHM-realization, and fiber-enlargement conclusions enter via explicit hypotheses (`hEK_Lan`, `hDescendAnchor`, `hPureBase`/`hExtStep`, `hFiberDeg`/`hEnlarge`). Theorem 2.2 (`thm1_pg_descent_computable_and_degree_bound`) proves `k`-descent of optima, primitive-recursive pruning, finiteness, and the recursive degree bound given `PGPrintedInputs` (which includes cited path-geometric inputs as well as intermediate steps proved in Sections 2.1–2.3 of the paper, such as the differential rank/kernel inequalities `descent_differential_data` and the fiber-power defect-telescoping step `hTelescope`). Theorem 5.2 (`thm2_all_optima_finiteness_and_degree_bound`) proves Noetherian stratification finiteness and the uniform degree bound given open-stratum finiteness (`hStratum`), incidence finiteness (`hFinIncidence`), and the Section 2.3 defect-telescoping inequality (`hTelescope`), which the paper proves in Sections 2.3 and 3–5.
- **Section 6 (Lemmas 6.1–6.2 and Theorem 6.3):** `thm3_atypical_locus_finite_union` (and `thm2_wired_to_thm3_atypical_finite_union`) deduces finiteness and proper closedness of the atypical Hodge locus from `PeriodMapPrintedInputs` (cited period-map factorization and local Hodge-locus equations) and finiteness of `e`-optima.
- **Section 7 (Theorem 7.1, Theorem 7.2, Corollary 7.3):** the Siegel flag-orbit dimensions (`1, 3, 6, 10`), Takagi unitary-congruence diagonalization, Hermitian Jordan triple hyperplane obstruction (`g ≥ 3`), codimension-`≥ 2` theorem for proper conjugate-stable Lie subalgebras of `sp_{2g}(ℂ)` (`sp_proper_hodge_subalgebra_codim_ge_two`), simple Lie subdirect product theorem, and non-isomorphism of `sp_{2g}` are proved directly from Mathlib. `thm5_pure_analytic_dense` proves topological density abstractly from explicit hypotheses (`hGQ_dense`, `hPathLift`, `hCsub_open`, `hCsub_dense_in_C`, `hSubm_open`) that the paper establishes in Section 7.1. The full blowup surface counterexample (`thm4_blowup_counterexample`), full density equivalence (`thm5_full_equivalence`), and repaired density criterion (`cor6_part1_equidimensional`, `cor6_part2_image_intersection_component`) are proved conditionally from explicit geometric input structures (`BlowupSiegelSurfaceInputs`, `PeriodMapPrintedInputs`, `Thm5PrintedInputs`, `Cor6ImageSliceInputs`) rather than proved in Lean.
- **Section 8 (Theorem 8.1 and Lemma 8.2):** the Hermitian spectral trace-rank bound (`hermitian_trace_le_mul_finrank_range`) and `Π_E` idempotency (`piE_is_idempotent`) are proved unconditionally; `eq_cycle_exception_on_variety` deduces the proper closed exceptional locus from finiteness of `e`-optima (`hfinS`); `lemma_8_1_cycle_level` formalizes the final trace-rank and binomial deduction of Lemma 8.2 given the positive bounded symmetric operator `A_op` with trace `c * (g - 2) * t` and Hodge-complement bound `hHodgeCompl` (which the paper constructs via unitary representation theory and Pieri's rule in Section 8.2). All three parts of Theorem 8.1 (`thm6_part1_ceresa_independence`, `thm6_part2_abelian_threefold_griffiths`, `thm6_part3_elliptic_sym5_griffiths`) are proved given explicit family packages (`CeresaFamilyInputs`, `RuddSym5FamilyInputs`, `hHitEveryM`, `hRuddEveryM`) that bundle cited normal-function results together with steps proved in Sections 8.1–8.6 of the paper (ambient flag-orbit dimensions, finiteness of `e`-optima, translation-kernel bounds, the CM/non-CM elliptic dichotomy, isogeny density, Torelli dominance, and field-of-definition descent).

The one file with open proofs is `RegistryChallenge.lean`. It states 14 compared pure-Mathlib theorems for independent verification with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is listed in `CLAIM_MAP.tsv`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds `MixedHodgeZP` and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`; `lake comparator` checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
