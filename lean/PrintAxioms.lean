-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../LICENSE.
module

public import MixedHodgeZP

-- Section 1.2: Tannakian Mumford-Tate criterion and irrational rank-2 counterexamples
#check @MixedHodgeZP.tateOneMHS_tannakianMT_eq_top
#print axioms MixedHodgeZP.tateOneMHS_tannakianMT_eq_top
#check @MixedHodgeZP.tateOneMHS_flagOrbitDim_eq_zero
#print axioms MixedHodgeZP.tateOneMHS_flagOrbitDim_eq_zero
#check @MixedHodgeZP.sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2
#print axioms MixedHodgeZP.sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2
#check @MixedHodgeZP.sec12IrrationalMHS_flagOrbitDim_eq_one
#print axioms MixedHodgeZP.sec12IrrationalMHS_flagOrbitDim_eq_one
#check @MixedHodgeZP.sec12IrrationalGPMHS
#print axioms MixedHodgeZP.sec12IrrationalGPMHS
#check @MixedHodgeZP.nonRSplitIMHS_not_R_split
#print axioms MixedHodgeZP.nonRSplitIMHS_not_R_split
#check @MixedHodgeZP.nonRSplitIMHS_tannakianMT_eq_affineUpper2
#print axioms MixedHodgeZP.nonRSplitIMHS_tannakianMT_eq_affineUpper2
#check @MixedHodgeZP.sec12IrrationalMHS_untwistedStab_eq_SL2
#print axioms MixedHodgeZP.sec12IrrationalMHS_untwistedStab_eq_SL2
#check @MixedHodgeZP.sec12IrrationalMHS_untwistedStab_ne_MT
#print axioms MixedHodgeZP.sec12IrrationalMHS_untwistedStab_ne_MT
#check @MixedHodgeZP.sec12IrrationalMHS_untwistedStab_not_preservesWeight
#print axioms MixedHodgeZP.sec12IrrationalMHS_untwistedStab_not_preservesWeight
#check @MixedHodgeZP.untwistedStab_eq_MT_iff_preservesWeight
#print axioms MixedHodgeZP.untwistedStab_eq_MT_iff_preservesWeight
#check @MixedHodgeZP.tateAdjoin_flagOrbitDim_eq
#print axioms MixedHodgeZP.tateAdjoin_flagOrbitDim_eq

-- Variations of mixed Hodge structure and smooth quasi-projective varieties
#check @MixedHodgeZP.upperHalfPlaneEllipticIVHS
#print axioms MixedHodgeZP.upperHalfPlaneEllipticIVHS
#check @MixedHodgeZP.i_isHodgeLocusPoint_upperHalfPlane
#print axioms MixedHodgeZP.i_isHodgeLocusPoint_upperHalfPlane
#check @MixedHodgeZP.affineLineVariety
#print axioms MixedHodgeZP.affineLineVariety
#check @MixedHodgeZP.thricePuncturedP1Variety
#print axioms MixedHodgeZP.thricePuncturedP1Variety
#check @MixedHodgeZP.zariskiDim_affineLine
#print axioms MixedHodgeZP.zariskiDim_affineLine
#check @MixedHodgeZP.zariskiDim_thricePuncturedP1
#print axioms MixedHodgeZP.zariskiDim_thricePuncturedP1

-- Sections 2-5: Lemma 2.1, Theorem 1, Lemma 3.1, Proposition 3.2, Proposition 4.2, Lemma 5.1, Theorem 2
#check @MixedHodgeZP.lemma_2_1_subquotient_opt_preservation
#print axioms MixedHodgeZP.lemma_2_1_subquotient_opt_preservation
#check @MixedHodgeZP.sec_2_1_descent_of_complex_optima
#print axioms MixedHodgeZP.sec_2_1_descent_of_complex_optima
#check @MixedHodgeZP.sec_2_2_pruneOptimaList_computable
#print axioms MixedHodgeZP.sec_2_2_pruneOptimaList_computable
#check @MixedHodgeZP.sec_2_3_fiber_power_common_section
#print axioms MixedHodgeZP.sec_2_3_fiber_power_common_section
#check @MixedHodgeZP.thm1_pg_descent_computable_and_degree_bound
#print axioms MixedHodgeZP.thm1_pg_descent_computable_and_degree_bound
#check @MixedHodgeZP.lemma_3_1_spread
#print axioms MixedHodgeZP.lemma_3_1_spread
#check @MixedHodgeZP.prop_3_2_anchor
#print axioms MixedHodgeZP.prop_3_2_anchor
#check @MixedHodgeZP.prop_4_2_realize
#print axioms MixedHodgeZP.prop_4_2_realize
#check @MixedHodgeZP.lemma_5_1_constant_finiteness
#print axioms MixedHodgeZP.lemma_5_1_constant_finiteness
#check @MixedHodgeZP.thm2_all_optima_finiteness_and_degree_bound
#print axioms MixedHodgeZP.thm2_all_optima_finiteness_and_degree_bound
#check @MixedHodgeZP.thm2_wired_to_thm3_atypical_finite_union
#print axioms MixedHodgeZP.thm2_wired_to_thm3_atypical_finite_union

-- Section 6: Lemmas 6.1-6.2 and Theorem 3
#check @MixedHodgeZP.lemma_6_1_deltaOpt_is_eOpt
#print axioms MixedHodgeZP.lemma_6_1_deltaOpt_is_eOpt
#check @MixedHodgeZP.lemma_6_2_tensor_component_eq_of_strictSpecial
#print axioms MixedHodgeZP.lemma_6_2_tensor_component_eq_of_strictSpecial
#check @MixedHodgeZP.lemma_6_2_local_codim_ineq
#print axioms MixedHodgeZP.lemma_6_2_local_codim_ineq
#check @MixedHodgeZP.thm3_finite_max_numerically_atypical
#print axioms MixedHodgeZP.thm3_finite_max_numerically_atypical
#check @MixedHodgeZP.thm3_finite_max_special_in_closed
#print axioms MixedHodgeZP.thm3_finite_max_special_in_closed
#check @MixedHodgeZP.thm3_atypical_locus_finite_union
#print axioms MixedHodgeZP.thm3_atypical_locus_finite_union

-- Section 7: Theorem 4 (Symplectic/Jordan/Takagi & Blowup Counterexample), Theorem 5, Corollary 6
#check @MixedHodgeZP.flagOrbitDim_gspSubgroup
#print axioms MixedHodgeZP.flagOrbitDim_gspSubgroup
#check @MixedHodgeZP.flagOrbitDim_gsp_values
#print axioms MixedHodgeZP.flagOrbitDim_gsp_values
#check @MixedHodgeZP.exists_unitary_congruence_diagonal
#print axioms MixedHodgeZP.exists_unitary_congruence_diagonal
#check @MixedHodgeZP.jordan_triple_no_hyperplane
#print axioms MixedHodgeZP.jordan_triple_no_hyperplane
#check @MixedHodgeZP.sp_proper_hodge_subalgebra_codim_ge_two
#print axioms MixedHodgeZP.sp_proper_hodge_subalgebra_codim_ge_two
#check @MixedHodgeZP.subdirect_product_eq_top_of_simple_noniso
#print axioms MixedHodgeZP.subdirect_product_eq_top_of_simple_noniso
#check @MixedHodgeZP.sp_noniso_of_ne
#print axioms MixedHodgeZP.sp_noniso_of_ne
#check @MixedHodgeZP.thm4_blowup_counterexample
#print axioms MixedHodgeZP.thm4_blowup_counterexample
#check @MixedHodgeZP.thm5_sufficiency_zariski_dense
#print axioms MixedHodgeZP.thm5_sufficiency_zariski_dense
#check @MixedHodgeZP.thm5_pure_analytic_dense
#print axioms MixedHodgeZP.thm5_pure_analytic_dense
#check @MixedHodgeZP.thm5_full_equivalence
#print axioms MixedHodgeZP.thm5_full_equivalence
#check @MixedHodgeZP.thm5_pure_analytic_dense_on_IVMHS
#print axioms MixedHodgeZP.thm5_pure_analytic_dense_on_IVMHS
#check @MixedHodgeZP.cor6_part1_equidimensional
#print axioms MixedHodgeZP.cor6_part1_equidimensional
#check @MixedHodgeZP.cor6_part2_image_intersection_component
#print axioms MixedHodgeZP.cor6_part2_image_intersection_component

-- Section 8: Lemma 8.1, cycle-exception locus, Pi_E idempotency, and Theorem 6 (Parts 1-3)
#check @MixedHodgeZP.hermitian_trace_le_mul_finrank_range
#print axioms MixedHodgeZP.hermitian_trace_le_mul_finrank_range
#check @MixedHodgeZP.lemma_8_1_cycle_level
#print axioms MixedHodgeZP.lemma_8_1_cycle_level
#check @MixedHodgeZP.eq_cycle_exception_on_variety
#print axioms MixedHodgeZP.eq_cycle_exception_on_variety
#check @MixedHodgeZP.piE_is_idempotent
#print axioms MixedHodgeZP.piE_is_idempotent
#check @MixedHodgeZP.thm6_part1_ceresa_independence
#print axioms MixedHodgeZP.thm6_part1_ceresa_independence
#check @MixedHodgeZP.thm6_part2_abelian_threefold_griffiths
#print axioms MixedHodgeZP.thm6_part2_abelian_threefold_griffiths
#check @MixedHodgeZP.thm6_part3_elliptic_sym5_griffiths
#print axioms MixedHodgeZP.thm6_part3_elliptic_sym5_griffiths
