# Notes on scope

## Partial formalization and explicit hypotheses

All theorems in `MixedHodgeZP` use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom `axiom` declarations appear anywhere in the repository.

This repository is a **partial formalization**. Core algebraic, Lie-theoretic, linear-algebraic, and Hodge-structural statements are proved directly from Mathlib and the vendored 43-file Apache-2.0 subset of Tau Ceti (`lean/TauCeti/`). For the full geometric theorems and intermediate geometric steps (Theorems 2.2, 5.2, 6.3, 7.1, 7.2, 8.1, Corollary 7.3, Propositions 3.2 and 4.2, and Lemmas 3.1, 5.1, and 8.2), all unformalized published results, algebraic-geometric realizations, and intermediate steps proved in Sections 2.1–2.3, 3–5, 7.1, and 8.1–8.6 of the paper enter openly as explicit typed theorem parameters or input structures (`PGPrintedInputs`, `PeriodMapPrintedInputs`, `BlowupSiegelSurfaceInputs`, `Thm5PrintedInputs`, `Cor6ImageSliceInputs`, `CeresaFamilyInputs`, `RuddSym5FamilyInputs`, plus explicit hypotheses in `lemma_3_1_spread`, `prop_3_2_anchor`, `prop_4_2_realize`, `lemma_5_1_constant_finiteness`, `thm2_all_optima_finiteness_and_degree_bound`, `thm5_pure_analytic_dense`, `lemma_8_1_cycle_level`, `thm6_part2_abelian_threefold_griffiths`, and `thm6_part3_elliptic_sym5_griffiths`). [WHAT_TO_READ.md](WHAT_TO_READ.md) lists each input structure and distinguishes proved steps from explicit hypotheses.

## Compared statements (`RegistryChallenge.lean`)

`RegistryChallenge.lean` contains 14 compared theorems whose statements use only Mathlib and the shared definitions in `MixedHodgeZP/Defs.lean`:

- Theorem 2.2 (`thm1_pg_descent_computable_and_degree_bound`),
- Theorem 5.2 (`thm2_all_optima_finiteness_and_degree_bound`),
- Six algebraic and Lie-theoretic theorems underlying Theorem 7.1 (`flagOrbitDim_gsp_values`, `exists_unitary_congruence_diagonal`, `jordan_triple_no_hyperplane`, `sp_proper_hodge_subalgebra_codim_ge_two`, `subdirect_product_eq_top_of_simple_noniso`, `sp_noniso_of_ne`),
- The abstract topological density theorem for Theorem 7.2 (`thm5_pure_analytic_dense`),
- The trace-rank and binomial deduction of Lemma 8.2 (`lemma_8_1_cycle_level`), the cycle-exception locus theorem (`eq_cycle_exception_on_variety`), and all three parts of Theorem 8.1 (`thm6_part1_ceresa_independence`, `thm6_part2_abelian_threefold_griffiths`, `thm6_part3_elliptic_sym5_griffiths`).

Additional theorems built on `lean/TauCeti/`—including Section 1.2's Tannakian Mumford–Tate criterion and rank-2 irrational counterexamples, Theorem 6.3 (`thm3_atypical_locus_finite_union`), the full Theorem 7.1 blowup surface counterexample (`thm4_blowup_counterexample`), the full Theorem 7.2 equivalence (`thm5_full_equivalence`), and Corollary 7.3 (`cor6_part1_equidimensional`, `cor6_part2_image_intersection_component`)—are proved in `MixedHodgeZP` and verified by `./scripts/check.sh`, `PrintAxioms.lean`, and `AUDIT.md`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
