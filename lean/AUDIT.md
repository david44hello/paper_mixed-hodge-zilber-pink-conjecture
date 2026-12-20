# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 38 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MixedHodgeZP.consistency_models_nonvacuous` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.corollary_7_3_equidimensional` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.corollary_7_3_image_intersection_component` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_2_1_increment` | 4 | `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_3_1_spread` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_4_1_generators` | 10 | None |
| `MixedHodgeZP.lemma_5_1_constant_finiteness` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_6_1_period_optimum` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_6_2_local_codimension` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.lemma_8_2_cycle_level` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.proposition_3_2_anchor` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.proposition_4_2_realize` | 11 | `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_1_2_rank2_counterexample` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_1_2_tannakian_criterion` | 2 | `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_2_3_fiber_power_common_section` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_3_1_finite_orbit_lift` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_3_2_centralizer_cancellation` | 32 | `propext` |
| `MixedHodgeZP.sec_3_2_punctual_purity_power` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_7_1_blowup_table_concrete` | 34 | None |
| `MixedHodgeZP.sec_7_1_jordan_triple_no_hyperplane` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_8_1_cycle_exception` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_8_2_prim_cube_binomial_identity` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_8_2_trace_rank_lower_bound` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.sec_8_sym5_projector_idempotent` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_2_2_pg_computable_listing` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_2_2_pg_descent` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_2_2_pg_recursive_degree_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_5_2_all_finiteness_and_degree_bound` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_6_3_atypical_locus_finite_union` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_6_3_finite_max_numerically_atypical` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_6_3_finite_max_special_in_closed` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_7_1_blowup_counterexample` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_7_2_local_sufficiency_no_arith` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_7_2_pure_analytic_density` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_7_2_typical_density_equiv` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_8_1_abelian_threefold_griffiths` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_8_1_ceresa_independence` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedHodgeZP.theorem_8_1_elliptic_sym5_griffiths` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
