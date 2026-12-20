-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedHodgeZP.Defs.HodgeCore
public import MixedHodgeZP.Defs.DensityDefs
public import MixedHodgeZP.Defs.CycleDefs
import MixedHodgeZP.Proofs.TannakianCore
import MixedHodgeZP.Proofs.FiberPowerCore
import MixedHodgeZP.Proofs.LiftAndRealize
import MixedHodgeZP.Proofs.AtypicalFiniteness
import MixedHodgeZP.Proofs.BlowupAndDensity
import MixedHodgeZP.Proofs.CyclesAndGriffiths
import MixedHodgeZP.Proofs.Consistency

/-!
# Formal Statements of Main Results and Supporting Cores

One Lean declaration per mapped claim in `CLAIM_MAP.tsv`.
Every external theorem or missing library component enters as an explicit hypothesis;
no custom assumptions are introduced.
-/

@[expose] public section

namespace MixedHodgeZP

/-! ## Section 1.2: Tannakian Convention and Rank-2 Counterexample -/

/-- Section 1.2 (Tannakian criterion): for a mixed Hodge fiber `V` with Tannakian
Mumford--Tate group `M` and untwisted pointwise stabilizer `P`, `P = M` holds if and only
if `P` preserves the weight filtration of `V`. -/
theorem sec_1_2_tannakian_criterion (D : TannakianCriterionData) :
    D.P = D.M ↔ D.preservesWeight D.P :=
  sec_1_2_tannakian_criterion_proof D

/-- Section 1.2 (rank-2 Borel vs `SL_2` counterexample): for any real irrational `α`,
(1) the conjugated diagonal generator `u(α) diag(1,-1) u(-α)` equals `!![1, -2α; 0, -1]`,
(2) any `ℚ`-subspace `L` of `M_2(ℚ)` whose `ℂ`-span contains `conjDiagC α` must contain both
`diagGenQ` and `upperRootQ`, and
(3) `SL_2(ℚ)` does not preserve the weight line `W_{-2} = ℚ e_1` (whereas the upper
triangular Borel subgroup does). -/
theorem sec_1_2_rank2_counterexample (α : ℝ) (hα : Irrational α) :
    conjDiagC α = !![1, -2 * (α : ℂ); 0, -1] ∧
    (∀ L : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      InComplexSpan L (conjDiagC α) → diagGenQ ∈ L ∧ upperRootQ ∈ L) ∧
    (∃ g : Matrix.SpecialLinearGroup (Fin 2) ℚ, ¬ sl2PreservesWeightLine g) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℚ,
      (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 → sl2PreservesWeightLine g) :=
  sec_1_2_rank2_counterexample_proof α hα

/-! ## Section 2: Increment Monotonicity, Path-Geometric Optima, and Fiber Powers -/

/-- Lemma 2.1: nonnegativity, dominant-pullback invariance, restriction monotonicity of
`d_V(Z)` and `d_{V ⊕ U}(Z) - d_V(Z)`, constancy of the flag-orbit dimension along the marked
smooth branch, and subquotient transfer of `e`-optimality. -/
theorem lemma_2_1_increment (I : IncrementData) :
    (∀ Z, 0 ≤ I.V.d Z ∧ I.V.d Z ≤ I.VU.d Z) ∧
    (∀ Z (z : I.MarkedPoint Z), I.pointOrbitDim Z z = I.V.d Z) ∧
    (∀ Z', I.V'.d Z' = I.V.d (I.domImage Z') ∧
      I.VU'.d Z' - I.V'.d Z' = I.VU.d (I.domImage Z') - I.V.d (I.domImage Z')) ∧
    (∀ Z₁ Z₂, I.B.le Z₁ Z₂ →
      I.V.d Z₁ ≤ I.V.d Z₂ ∧
      I.VU.d Z₁ - I.V.d Z₁ ≤ I.VU.d Z₂ - I.V.d Z₂) ∧
    ((∀ Z, I.VU.d Z = I.U.d Z) →
      ∀ X Z, I.V.IsEOptimum X Z → I.U.IsEOptimum X Z) :=
  Proofs.lemma_2_1_increment_proof I

/-- Section 2.3 (fiber-power common-section degree bound): for any `FiberPowerCoreData`
with `t + slack < m`, every finite set `L` of target subvarieties is captured by one common
prefix, the total degree of `L` is at most `∑ T ∈ optList, degM T`, and the set of all
target subvarieties is finite with total degree bounded by `∑ T ∈ optList, degM T`. -/
theorem sec_2_3_fiber_power_common_section (F : FiberPowerCoreData) :
    (∀ L : Finset F.SubV, (∀ Z ∈ L, F.isTarget Z) →
      (∃ (i : Fin F.m) (pref : Fin i.val → F.SubV),
        ∀ Z ∈ L, ∃ T ∈ F.optList, F.captured i pref T Z) ∧
      ∑ Z ∈ L, F.degV Z ≤ ∑ T ∈ F.optList, F.degM T) ∧
    (∃ hfin : { Z : F.SubV | F.isTarget Z }.Finite,
      ∑ Z ∈ hfin.toFinset, F.degV Z ≤ ∑ T ∈ F.optList, F.degM T) :=
  Proofs.sec_2_3_fiber_power_common_section_proof F

/-- Theorem 2.2(a) (descent of `e`-optima to `k = Q̄`): for any `k`-defined locally closed
input `X`, every `e`-optimum `Z` of `X` equals its `k`-Zariski closure and is defined over `k`. -/
theorem theorem_2_2_pg_descent (PG : PathGeometricSystem)
    (X : PG.B.Input) (hX : PG.descent.isDefinedOverKInput X)
    (Z : PG.B.Subvar) (hZ : PG.V.IsEOptimum X Z) :
    PG.descent.kClosure X Z = Z ∧ PG.descent.isDefinedOverK Z :=
  Proofs.theorem_2_2_pg_descent_proof PG X hX Z hZ

/-- Theorem 2.2(b) (computable listing of optima and defects over `k`): given the valid
finite comparison record, there is a `Computable` function returning a duplicate-free list
of `(code, defect)` pairs in exact bijection with all `e`-optima of every coded `k`-input
`X_p`, and every `k`-defined input `X` is covered by some code `p`. -/
theorem theorem_2_2_pg_computable_listing (PG : PathGeometricSystem) :
    ∃ listOpt : PG.InputCode → List (PG.SubvarCode × ℤ),
      Computable listOpt ∧
      (∀ X : PG.B.Input, PG.descent.isDefinedOverKInput X → ∃ p : PG.InputCode, PG.evalInput p = X) ∧
      ∀ p : PG.InputCode,
        (listOpt p).Nodup ∧
        (∀ entry ∈ listOpt p,
          PG.V.IsEOptimum (PG.evalInput p) (PG.evalSubvar entry.1) ∧
          entry.2 = PG.V.e (PG.evalSubvar entry.1)) ∧
        (∀ Z : PG.B.Subvar, PG.V.IsEOptimum (PG.evalInput p) Z →
          ∃! entry, entry ∈ listOpt p ∧ PG.evalSubvar entry.1 = Z) :=
  Proofs.theorem_2_2_pg_computable_listing_proof PG

/-- Theorem 2.2(c) (finiteness and recursive uniform degree bound for complex inputs):
there exists a `Computable` function `F : ℕ → ℕ` such that for every complex locally closed
input `X` of total degree at most `D`, the set of `e`-optima of `X` is finite and the sum
of projective closure degrees of its optima is at most `F D`. -/
theorem theorem_2_2_pg_recursive_degree_bound (PG : PathGeometricSystem) :
    ∃ F : ℕ → ℕ, Computable F ∧
      ∀ (D : ℕ) (X : PG.B.Input), PG.inputDeg X ≤ D →
        ∃ hfin : (PG.V.EOptima X).Finite,
          ∑ Z ∈ hfin.toFinset, PG.B.deg Z ≤ F D :=
  Proofs.theorem_2_2_pg_recursive_degree_bound_proof PG

/-! ## Section 3: Recovering Representations Lost by the Adjoint -/

/-- Section 3.1 (finite-orbit group deduction): if `Γ` is finitely generated, `Z` is finite,
`Out(H^ad)` is finite, and the adjoint orbit is finite, then the set of homomorphisms
`Γ →* Z` is finite and the transport orbit of `ρ` is finite. -/
theorem sec_3_1_finite_orbit_lift (D : FiniteOrbitLiftData) :
    Finite (D.Γ →* D.Z) ∧ (Set.range D.transported).Finite :=
  Proofs.sec_3_1_finite_orbit_lift_proof D

/-- Lemma 3.1: after finite étale cover, a polarizable pure integral variation `V` on `S`
extends as a rational variation with invariant lattice to the complexification of a smooth
connected quasi-projective variety over `k = Q̄`. -/
theorem lemma_3_1_spread (I : PureSpreadInputs) (V : I.PureVar) :
    I.ExtendsOverK V :=
  Proofs.lemma_3_1_spread_proof I V

/-- Section 3.2 (punctual purity from root-lattice power): if a complex number `z` has a
positive power `z^N` (`N ≥ 1`) with `normSq (z^N) = 1` (i.e. `|z^N| = 1`), then
`normSq z = 1` (i.e. `|z| = 1`). -/
theorem sec_3_2_punctual_purity_power (z : ℂ) (N : ℕ) (hN : 1 ≤ N)
    (hpow : Complex.normSq (z ^ N) = 1) :
    Complex.normSq z = 1 :=
  Proofs.sec_3_2_punctual_purity_power_proof z N hN hpow

/-- Section 3.2 (centralizer cancellation on the matched system): if `ν` is a unit commuting
with `A`, and `μ_x = lx * ν`, `μ_y = ly * ν`, then `μ_x * A * μ_y⁻¹ = lx * A * ly⁻¹`. -/
theorem sec_3_2_centralizer_cancellation {R : Type*} [Monoid R]
    (lx ly A : R) (ν : Rˣ) (hcomm : (ν : R) * A = A * (ν : R)) :
    (lx * (ν : R)) * A * ((↑ν⁻¹ : R) * ly) = lx * A * ly :=
  Proofs.sec_3_2_centralizer_cancellation_proof lx ly A ν hcomm

/-- Proposition 3.2: on a dense open after finite étale cover, a polarizable pure integral
variation `V` is a quotient of the tensor product of a constant pure variation and the
pullback of an anchor over `k`. -/
theorem proposition_3_2_anchor (I : MatchedAnchorInputs) (V : I.PureVar) :
    I.IsAnchorQuotient V :=
  Proofs.proposition_3_2_anchor_proof I V

/-! ## Section 4: Generators and Arbitrary Extension Classes -/

/-- Lemma 4.1: every finite list of generators comes by pullback from a joint list of
path-geometric triples over `k`, and tensor products of generators are generators with
additive relative dimension. -/
theorem lemma_4_1_generators (I : MixedRealizationInputs) :
    (∀ gs : List I.Gen, I.FromPathGeometric gs) ∧
    (∀ g₁ g₂ : I.Gen, I.relDim (I.tensorGen g₁ g₂) = I.relDim g₁ + I.relDim g₂) :=
  Proofs.lemma_4_1_generators_proof I

/-- Proposition 4.2: every admissible graded-polarizable integral variation `V` on `S`, on a
connected finite étale cover of a dense open, is a subquotient of a finite sum of generators
tensored with arbitrary constant mixed Hodge structures. -/
theorem proposition_4_2_realize (I : MixedRealizationInputs) (V : I.VMHS) :
    I.IsSubquotOfGenConst V :=
  Proofs.proposition_4_2_realize_proof I V

/-! ## Section 5: Finiteness with Arbitrary Constants and General Admissible VMHS -/

/-- Lemma 5.1: if the joint variation of `V` on powers has finitely many `e`-optima, then
adjoining an arbitrary constant mixed Hodge structure `C` preserves finiteness of `e`-optima
(with total degree bounded by the Segre degree sum of `O_V(X^{d(C)+1})`). -/
theorem lemma_5_1_constant_finiteness (D : AdjoinConstantData) :
    ∃ hfin : (D.VC.EOptima D.X).Finite,
      ∑ Z ∈ hfin.toFinset, D.B.deg Z ≤ ∑ T ∈ D.optVList, D.degM T :=
  Proofs.lemma_5_1_constant_finiteness_proof D

/-- Theorem 5.2: for every admissible graded-polarizable integral variation on a smooth
complex quasi-projective variety, the `e`-optima of every locally closed input form a finite
set, and their total degree is bounded in terms of the degree of the input. -/
theorem theorem_5_2_all_finiteness_and_degree_bound (G : GeneralVMHSData) :
    (∀ X : G.B.Input, (G.V.EOptima X).Finite) ∧
    (∃ F : ℕ → ℕ, ∀ (D : ℕ) (X : G.B.Input), G.inputDeg X ≤ D →
      ∃ hfin : (G.V.EOptima X).Finite,
        ∑ Z ∈ hfin.toFinset, G.B.deg Z ≤ F D) :=
  Proofs.theorem_5_2_all_finiteness_and_degree_bound_proof G

/-! ## Section 6: From Optima to the Atypical Hodge Locus -/

/-- Lemma 6.1: every `δ`-optimum (`δ = d - r`) on a locally closed input is an `e`-optimum
(`e = d - dim`) on that input. -/
theorem lemma_6_1_period_optimum {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (X : B.Input) (Z : B.Subvar)
    (hZ : P.IsDeltaOptimum X Z) :
    V.IsEOptimum X Z :=
  Proofs.lemma_6_1_period_optimum_proof P X Z hZ

/-- Lemma 6.2: for every strict special subvariety `Z` and every irreducible enlargement `U`
in `S`, the inverse image of `M_Z(C) F(z)` has reduced germ `(Z, z)`, and
`dim U - dim Z ≤ d(U) - d(Z)`, equivalently `e(Z) ≤ e(U)`. -/
theorem lemma_6_2_local_codimension {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (Z U : B.Subvar)
    (hZ : P.IsStrictSpecial Z) (hZU : B.le Z U) :
    P.flagOrbitGerm Z = P.subvarGerm Z ∧
    (B.dim U : ℤ) - (B.dim Z : ℤ) ≤ (V.d U : ℤ) - (V.d Z : ℤ) ∧
    V.e Z ≤ V.e U :=
  Proofs.lemma_6_2_local_codimension_proof P Z U hZ hZU

/-- Theorem 6.3(a): there are finitely many maximal strict special subvarieties satisfying
`δ(Z) < δ(S)`, and every numerically atypical strict special subvariety is contained in one. -/
theorem theorem_6_3_finite_max_numerically_atypical {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (hfin : (V.EOptima B.topInput).Finite) :
    { Z | P.IsMaxNumericallyAtypical Z }.Finite ∧
    (∀ Z, P.IsNumericallyAtypical Z →
      ∃ W, P.IsMaxNumericallyAtypical W ∧ B.le Z W) :=
  Proofs.theorem_6_3_finite_max_numerically_atypical_proof P hfin

/-- Theorem 6.3(b): for any fixed proper closed algebraic subset `A ⊊ S`, there are finitely
many maximal strict special subvarieties contained in `A`, and every strict special
subvariety in `A` is contained in one. -/
theorem theorem_6_3_finite_max_special_in_closed {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (A : P.ProperClosed)
    (hfinA : (V.EOptima (P.closedInput A)).Finite) :
    { Z | P.IsMaxStrictSpecialIn A Z }.Finite ∧
    (∀ Z, P.IsStrictSpecial Z → B.inInput (P.closedInput A) Z →
      ∃ W, P.IsMaxStrictSpecialIn A W ∧ B.le Z W) :=
  Proofs.theorem_6_3_finite_max_special_in_closed_proof P A hfinA

/-- Theorem 6.3(c): for any prescribed singularity locus `SingLoc` (either `p⁻¹(Sing T)` or
`p⁻¹(Sing T ∪ closure(T \ p(S)))`), the atypical Hodge locus equals a finite union of
atypical proper strict special subvarieties: every `W ∈ F` is itself atypical (hence strict
special) and every atypical strict special `Z` is contained in some `W ∈ F`. -/
theorem theorem_6_3_atypical_locus_finite_union {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite) :
    ∃ F : Finset B.Subvar,
      (∀ W ∈ F, P.IsAtypical SingLoc W) ∧
      (∀ Z, P.IsAtypical SingLoc Z → ∃ W ∈ F, B.le Z W) :=
  Proofs.theorem_6_3_atypical_locus_finite_union_proof P SingLoc hfinTop hfinSing

/-! ## Section 7: Typicality Counterexample and Base-Codimension Density Criterion -/

/-- Section 7.1 (Jordan triple-product codimension-2 matrix lemma with full Takagi
diagonalization): for `g ≥ 3`,
(1) for distinct `i, j, k`, `S_{ij} S̄_{jk} S_{ki} + S_{ki} S̄_{jk} S_{ij} = 2 E_{ii}`, and
(2) for EVERY nonzero complex symmetric matrix `A : Matrix (Fin g) (Fin g) ℂ`, the
hyperplane `{X ∈ Sym_g(ℂ) | tr(A * X) = 0}` is NOT closed under the Hermitian Jordan triple
product `(X, Y, Z) ↦ X Ȳ Z + Z Ȳ X`. -/
theorem sec_7_1_jordan_triple_no_hyperplane (g : ℕ) (hg : 3 ≤ g) :
    (∀ i j k : Fin g, i ≠ j → j ≠ k → i ≠ k →
      jordanTriple (symmUnit i j) (symmUnit j k) (symmUnit k i) = (2 : ℂ) • matUnit i i) ∧
    (∀ A : Matrix (Fin g) (Fin g) ℂ, IsComplexSymm A → A ≠ 0 →
      ¬ (∀ X Y Z : Matrix (Fin g) (Fin g) ℂ,
          IsComplexSymm X → IsComplexSymm Y → IsComplexSymm Z →
          (A * X).trace = 0 → (A * Y).trace = 0 → (A * Z).trace = 0 →
          (A * jordanTriple X Y Z).trace = 0)) :=
  sec_7_1_jordan_triple_no_hyperplane_proof g hg

/-- Section 7.1 (concrete blowup numerical table): in the blowup `S = Bl_{(x,y)}(C × D)`,
`(dim, d, r, δ, e)` equals `(2, 16, 2, 14, 14)` on `S`, `(1, 14, 1, 13, 13)` on `W'`, and
`(1, 14, 0, 14, 13)` on `E`; thus `W'` is atypical (`δ = 13 < 14`), `E` is literal-typical
(`δ = 14 = δ(S)`), yet both satisfy `e < e(S)`. -/
theorem sec_7_1_blowup_table_concrete :
    blowupDelta .S = 14 ∧ blowupBaseDefect .S = 14 ∧
    blowupDelta .W' = 13 ∧ blowupBaseDefect .W' = 13 ∧
    blowupDelta .E = 14 ∧ blowupBaseDefect .E = 13 ∧
    blowupDelta .W' < blowupDelta .S ∧
    blowupDelta .E = blowupDelta .S ∧
    blowupBaseDefect .E < blowupBaseDefect .S :=
  sec_7_1_blowup_table_concrete_proof

/-- Theorem 7.1: on the smooth projective surface `S = Bl_{(x,y)}(C × D)` with its weight-one
abelian-scheme variation, proper period map, and smooth period image, the strict special
subvarieties are derived to be precisely `W'` and `E`, the exceptional curve `E` is typical
under the literal BKU / Khelifa test, `W'` is atypical, the typical Hodge locus is nonempty
(witnessed on `E`), the full Hodge locus is contained in `W' ∪ E` and fails to be Zariski
dense, and `e(E) < e(S)`. Independent of arithmetic comparison results. -/
theorem theorem_7_1_blowup_counterexample (G : BlowupGeometricInputs)
    (T : DensityTopologyData G.B G.V G.P)
    (xE : T.Point) (hxE : T.memSubvar xE G.E) :
    (∀ Z, ¬ G.B.inInput (G.P.closedInput G.P.singPreimage) Z) ∧
    (∀ Z, G.P.IsStrictSpecial Z ↔ Z = G.W' ∨ Z = G.E) ∧
    G.P.IsTypical G.P.singPreimage G.E ∧
    G.P.IsAtypical G.P.singPreimage G.W' ∧
    (∀ Z, G.P.IsTypical G.P.singPreimage Z ↔ Z = G.E) ∧
    (∃ x, T.InTypicalHodgeLocus G.P.singPreimage x) ∧
    (¬ T.IsZariskiDense T.InFullHodgeLocus) ∧
    G.V.e G.E < G.V.e G.B.topSubvar :=
  theorem_7_1_blowup_counterexample_proof G T xE hxE

/-- Theorem 7.2(b) (local sufficiency without arithmetic comparison): if some strict special
subvariety `Z` satisfies `dim S - dim Z = d(S) - d(Z)` (equivalently `e(Z) = e(S)`), then
the full Hodge locus is Zariski dense — proved without any arithmetic comparison or
finiteness hypothesis. -/
theorem theorem_7_2_local_sufficiency_no_arith {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T)
    (hZ : ∃ Z, P.IsStrictSpecial Z ∧ V.e Z = V.e B.topSubvar) :
    T.IsZariskiDense T.InFullHodgeLocus :=
  theorem_7_2_local_sufficiency_no_arith_proof T L hZ

/-- Theorem 7.2(a) (base-codimension density equivalence): the following are equivalent:
(1) the full Hodge locus is Zariski dense;
(2) the typical Hodge locus is Zariski dense;
(3) some strict special `Z` satisfies `e(Z) = e(S)` (equivalently
`dim S - dim Z = d(S) - d(Z)`). -/
theorem theorem_7_2_typical_density_equiv {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite) :
    (T.IsZariskiDense T.InFullHodgeLocus ↔ T.IsZariskiDense (T.InTypicalHodgeLocus SingLoc)) ∧
    (T.IsZariskiDense T.InFullHodgeLocus ↔
      ∃ Z, P.IsStrictSpecial Z ∧ V.e Z = V.e B.topSubvar) :=
  theorem_7_2_typical_density_equiv_proof T L SingLoc hfinTop hfinSing

/-- Theorem 7.2(c) (pure complex-analytic density): in the pure case, if some strict special
`Z` satisfies `e(Z) = e(S)`, then both the full Hodge locus and the typical Hodge locus are
dense in the complex-analytic topology. -/
theorem theorem_7_2_pure_analytic_density {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (PA : PureAnalyticDensityData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite)
    (hZ : ∃ Z, P.IsStrictSpecial Z ∧ V.e Z = V.e B.topSubvar) :
    T.IsAnalyticDense T.InFullHodgeLocus ∧
    T.IsAnalyticDense (T.InTypicalHodgeLocus SingLoc) :=
  theorem_7_2_pure_analytic_density_proof T PA SingLoc hfinTop hfinSing hZ

/-- Corollary 7.3(a): if a typical special subvariety `Z` exists and the period map has
equidimensional fibers over its image (`dim Z - r(Z) ≤ dim S - r(S)`), then `e(Z) = e(S)`
and both the full and typical Hodge loci are Zariski dense. -/
theorem corollary_7_3_equidimensional {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite)
    (Z : B.Subvar) (hTyp : P.IsTypical SingLoc Z)
    (hEquidim : (B.dim Z : ℤ) - (P.r Z : ℤ) ≤ (B.dim B.topSubvar : ℤ) - (P.r B.topSubvar : ℤ)) :
    V.e Z = V.e B.topSubvar ∧
    T.IsZariskiDense T.InFullHodgeLocus ∧
    T.IsZariskiDense (T.InTypicalHodgeLocus SingLoc) :=
  corollary_7_3_equidimensional_proof T L SingLoc hfinTop hfinSing Z hTyp hEquidim

/-- Corollary 7.3(b): if a strict special subvariety `Z` has image germ at a smooth point of
the period image that is a component of the intersection with its Hodge subdomain of the
expected dimension, then all density conclusions of Theorem 7.2 hold. -/
theorem corollary_7_3_image_intersection_component {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T)
    (IS : ImageIntersectionSliceData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite)
    (Z : B.Subvar) (hSp : P.IsStrictSpecial Z) (hComp : IS.IsExpectedImageComponent Z) :
    T.IsZariskiDense T.InFullHodgeLocus ∧
    T.IsZariskiDense (T.InTypicalHodgeLocus SingLoc) ∧
    (∃ W, P.IsStrictSpecial W ∧ V.e W = V.e B.topSubvar) :=
  corollary_7_3_image_intersection_component_proof T L IS SingLoc hfinTop hfinSing Z hSp hComp

/-! ## Section 8: Ceresa Cycles, Abelian Threefolds, and Symmetric-Fifth Griffiths Groups -/

/-- Section 8.2 (primitive-cube binomial identity): for every `g ≥ 3`,
`C(g, 3) + (g - 2) * siegelDim g = primCubeHalfDim g` and
`2 * primCubeHalfDim g = C(2g, 3) - 2g`. -/
theorem sec_8_2_prim_cube_binomial_identity (g : ℕ) (hg : 3 ≤ g) :
    Nat.choose g 3 + (g - 2) * siegelDim g = primCubeHalfDim g ∧
    2 * primCubeHalfDim g = Nat.choose (2 * g) 3 - 2 * g :=
  sec_8_2_prim_cube_binomial_identity_proof g hg

/-- Section 8.2 (operator trace-rank lower bound): if `μ : Fin n → ℝ` satisfies
`0 ≤ μ i ≤ c` with `c > 0` and `∑ i, μ i = c * k`, then at least `k` entries of `μ` are
strictly positive. -/
theorem sec_8_2_trace_rank_lower_bound {n : ℕ} (μ : Fin n → ℝ) (c : ℝ) (k : ℕ)
    (hc : 0 < c) (h0 : ∀ i, 0 ≤ μ i) (h1 : ∀ i, μ i ≤ c)
    (hsum : ∑ i : Fin n, μ i = c * (k : ℝ)) :
    k ≤ (Finset.univ.filter fun i : Fin n => 0 < μ i).card :=
  sec_8_2_trace_rank_lower_bound_proof μ c k hc h0 h1 hsum

/-- Lemma 8.2: for a principally polarized abelian variety of dimension `g ≥ 3`,
`b - l ≥ C(g, 3) + (g - 2) t`, and in particular `b - l ≥ t + 1`. -/
theorem lemma_8_2_cycle_level {g : ℕ} (D : CycleLevelData g) :
    Nat.choose g 3 + (g - 2) * D.t ≤ primCubeHalfDim g - D.l ∧
    D.t + 1 ≤ primCubeHalfDim g - D.l :=
  lemma_8_2_cycle_level_proof D

/-- Section 8 (symmetric-fifth projector idempotence): if `act : S_5 → End(W)` is a group
action commuting with an idempotent `π`, then `Π_E = (1 / 5!) ∑ sgn(σ) (σ ∘ π)` is
idempotent (`Π_E ∘ Π_E = Π_E`). -/
theorem sec_8_sym5_projector_idempotent {W : Type*} [AddCommGroup W] [Module ℚ W]
    (act : Equiv.Perm (Fin 5) → (W →ₗ[ℚ] W))
    (pi5 : W →ₗ[ℚ] W)
    (hact_one : act 1 = LinearMap.id)
    (hact_mul : ∀ σ τ, act (σ * τ) = (act σ).comp (act τ))
    (hpi_idem : pi5.comp pi5 = pi5)
    (hcomm : ∀ σ, (act σ).comp pi5 = pi5.comp (act σ)) :
    (sym5Projector act pi5).comp (sym5Projector act pi5) = sym5Projector act pi5 :=
  sec_8_sym5_projector_idempotent_proof act pi5 hact_one hact_mul hpi_idem hcomm

/-- Section 8.1 (point-defect exceptional set, Equation (8.1)): whenever `V` has finitely
many `e`-optima on `S`, the set `{x ∈ S(C) | d(x) < e(S)}` is contained in a single proper
closed algebraic subset of `S`. -/
theorem sec_8_1_cycle_exception {B : SubvarietySpace} {V : DefectSystem B}
    (pts : PointDefectSpace B V) (hfin : (V.EOptima B.topInput).Finite) :
    ∃ A : pts.ProperClosed, ∀ x : pts.Point,
      (V.d (pts.ptSubvar x) : ℤ) < V.e B.topSubvar → pts.memClosed x A :=
  sec_8_1_cycle_exception_proof pts hfin

/-- Theorem 8.1(1) (independence of transported Ceresa cycles): for `g ≥ 3` and `m ≥ 1`,
there exists a proper closed subset `B_{g,m} ⊊ M_g^m` such that for every curve tuple
`C ∉ B_{g,m}` and EVERY transport choice `tgt` (common abelian variety `A`, base points,
and arbitrary unpolarized isogenies `f_i : J(C_i) → A`), the `m` transported Ceresa classes
are `ℚ`-linearly independent in `Griff^{g-1}(A)_Q`. Uses only the path-geometric finiteness
result (Theorem 2.2). -/
theorem theorem_8_1_ceresa_independence {g m : ℕ} (I : CeresaIndependenceInputs g m) :
    ∃ B_gm : I.ModuliProperClosed,
      ∀ (C : I.ModuliTuple), ¬ I.memModuliClosed C B_gm →
        ∀ (tgt : I.IsogenyChoice C), LinearIndependent ℚ (I.transportedClasses C tgt) :=
  theorem_8_1_ceresa_independence_proof I

/-- Theorem 8.1(2) (Griffiths group of every abelian threefold): for every abelian threefold
`A` over an algebraically closed field of characteristic zero, `Griff^2(A)_Q` has infinite
`ℚ`-dimension (for every `m ≥ 1` there exist `m` linearly independent classes, hence not
finite-dimensional over `ℚ`). -/
theorem theorem_8_1_abelian_threefold_griffiths (I : AbelianThreefoldGriffithsInputs)
    (A : I.Threefold) :
    (∀ m : ℕ, 1 ≤ m → ∃ v : Fin m → I.Griff2 A, LinearIndependent ℚ v) ∧
    ¬ Module.Finite ℚ (I.Griff2 A) :=
  theorem_8_1_abelian_threefold_griffiths_proof I A

/-- Theorem 8.1(3) (symmetric fifth Griffiths summand of every elliptic curve): for every
elliptic curve `E` over an algebraically closed field of characteristic zero (including CM
curves and curves over `Q̄`), the projected summand `Π_E Griff^3(E^5)_Q` — explicitly given as
the range of the displayed idempotent `sym5Projector (I.act E) (I.pi5 E)` — has infinite
`ℚ`-dimension. Explicitly records Rudd's family and computer-assisted nonvanishing at `p = 23`. -/
theorem theorem_8_1_elliptic_sym5_griffiths (I : EllipticSym5GriffithsInputs)
    (E : I.EllipticCurve) :
    (sym5Projector (I.act E) (I.pi5 E)).comp (sym5Projector (I.act E) (I.pi5 E)) =
      sym5Projector (I.act E) (I.pi5 E) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ v : Fin m → LinearMap.range (sym5Projector (I.act E) (I.pi5 E)),
        LinearIndependent ℚ v) ∧
    ¬ Module.Finite ℚ (LinearMap.range (sym5Projector (I.act E) (I.pi5 E))) :=
  theorem_8_1_elliptic_sym5_griffiths_proof I E

/-! ## Consistency Witness (Non-Vacuity of Explicit Hypothesis Bundles) -/

/-- Unconditional consistency witness showing that all major hypothesis bundles across
Sections 1.2--8 (`TannakianCriterionData`, `IncrementData`, `FiberPowerCoreData`,
`PathGeometricSystem`, `PureSpreadInputs`, `MatchedAnchorInputs`, `MixedRealizationInputs`,
`AdjoinConstantData`, `GeneralVMHSData`, `BlowupGeometricInputs` with `DensityTopologyData`
and a point on `E`, the density slice bundles `LocalSliceSufficiencyData` /
`PureAnalyticDensityData` / `ImageIntersectionSliceData`, `CycleLevelData 3`,
`CeresaIndependenceInputs 3 1`, `AbelianThreefoldGriffithsInputs`, and
`EllipticSym5GriffithsInputs`) are simultaneously non-vacuous. -/
theorem consistency_models_nonvacuous :
    Nonempty TannakianCriterionData ∧
    Nonempty IncrementData ∧
    Nonempty FiberPowerCoreData ∧
    Nonempty PathGeometricSystem ∧
    Nonempty MatchedAnchorInputs ∧
    Nonempty MixedRealizationInputs ∧
    Nonempty AdjoinConstantData ∧
    Nonempty GeneralVMHSData ∧
    Nonempty (Σ (G : BlowupGeometricInputs) (T : DensityTopologyData G.B G.V G.P),
      { x : T.Point // T.memSubvar x G.E }) ∧
    Nonempty (Σ (B : SubvarietySpace) (V : DefectSystem B) (P : PeriodMapSystem B V)
      (T : DensityTopologyData B V P),
      LocalSliceSufficiencyData B V P T ×
      PureAnalyticDensityData B V P T ×
      ImageIntersectionSliceData B V P T) ∧
    Nonempty (CycleLevelData 3) ∧
    Nonempty (CeresaIndependenceInputs 3 1) ∧
    Nonempty AbelianThreefoldGriffithsInputs ∧
    Nonempty EllipticSym5GriffithsInputs :=
  Proofs.consistency_models_nonvacuous_proof

end MixedHodgeZP
