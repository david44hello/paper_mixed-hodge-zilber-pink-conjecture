# Kernel axiom audit

Lean reported dependencies for 41 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MixedHodgeZP.cor6_part1_equidimensional` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.cor6_part2_image_intersection_component` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.eq_cycle_exception_on_variety` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.exists_unitary_congruence_diagonal` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.flagOrbitDim_gsp_values` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.hermitian_trace_le_mul_finrank_range` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.jordan_triple_no_hyperplane` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_2_1_subquotient_opt_preservation` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_3_1_spread` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_5_1_constant_finiteness` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_6_1_deltaOpt_is_eOpt` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_6_2_local_codim_ineq` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_6_2_tensor_component_eq_of_strictSpecial` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_8_1_cycle_level` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.nonRSplitIMHS_not_R_split` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.nonRSplitIMHS_tannakianMT_eq_affineUpper2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.piE_is_idempotent` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.prop_3_2_anchor` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.prop_4_2_realize` | 10 | `Quot.sound`, `propext` |
| `MixedHodgeZP.sec12IrrationalMHS_flagOrbitDim_eq_one` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec12IrrationalMHS_untwistedStab_eq_SL2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec12IrrationalMHS_untwistedStab_ne_MT` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec12IrrationalMHS_untwistedStab_not_preservesWeight` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sp_noniso_of_ne` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sp_proper_hodge_subalgebra_codim_ge_two` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.subdirect_product_eq_top_of_simple_noniso` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.tateAdjoin_flagOrbitDim_eq` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm1_pg_descent_computable_and_degree_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm2_all_optima_finiteness_and_degree_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm2_wired_to_thm3_atypical_finite_union` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm3_atypical_locus_finite_union` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm4_blowup_counterexample` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm5_full_equivalence` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm5_pure_analytic_dense` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm5_pure_analytic_dense_on_IVMHS` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm5_sufficiency_zariski_dense` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm6_part1_ceresa_independence` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm6_part2_abelian_threefold_griffiths` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.thm6_part3_elliptic_sym5_griffiths` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.untwistedStab_eq_MT_iff_preservesWeight` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
