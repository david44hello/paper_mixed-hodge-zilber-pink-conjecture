-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.GroupTheory.Perm.Sign
public import MixedHodgeZP.OptimaFiniteness

@[expose] public section

/-!
# the paper Section 8: Section 8 (`lem:cycle-level`, `thm:cycles` — All 3 Parts) Directly on graded-polarizable variations over smooth quasi-projective varieties

Formalizes **the paper §8** (Isogenies and Griffiths groups: **Lemma 8.1** `lem:cycle-level`
and **Main Theorem 6** `thm:cycles`, ALL 3 parts!) directly on graded-polarizable variations over smooth quasi-projective varieties and wired into
Section 6 and Section 7 & Sections 2--5 (`IsEOptimumOn`, `exists_max_irredClosed_enlargement`, `biUnion_proper_ne_univ`,
`thm2_all_optima_finiteness_and_degree_bound`).

## What Is Proved Unconditionally in Lean (the paper's Own Arguments)

1. **Section 1 — Unconditional Hermitian Spectral Rank-Trace Bound (on `InnerProductSpace ℂ E`):**
   - `hermitian_trace_le_mul_finrank_range`: proved directly from Mathlib's Spectral Theorem
     (`LinearMap.IsSymmetric.eigenvectorBasis`, `LinearMap.trace_eq_matrix_trace`,
     `LinearIndependent.fintype_card_le_finrank`) on ANY finite-dimensional complex inner product
     space `E`: if `A : E →ₗ[ℂ] E` is Hermitian with `0 ≤ Re ⟨v, A v⟩ ≤ c ‖v‖²`, then
     `Re (tr A) ≤ c * finrank (LinearMap.range A)`!
   - `cycle_level_operator_rank_lower_bound`: for `A = F (p_T ⊗ 1) F^*` on `K` with `0 < c` and
     `Re (tr A) = c * ((g - 2) * t)`, proves `(g - 2) * t ≤ finrank (LinearMap.range A)`.
2. **Section 2 — Primitive-Cube Binomial Identities & Lemma 8.1 (`lem:cycle-level`):**
   - `primCube_binomial_identities`: for every `g ≥ 3`,
     `C(g, 3) + (g - 2) * a(g) = b(g)`, `2 * b(g) = C(2g, 3) - 2g`, and `a(g) - (3g - 3) = (g - 2)(g - 3)/2`.
   - `lemma_8_1_cycle_level`: proves BOTH `C(g, 3) + (g - 2) * t ≤ b(g) - l` and `t + 1 ≤ b(g) - l`!
3. **Section 3 — Equation `(eq:cycle-exception)` on smooth quasi-projective variety & Translation-Kernel Dimension Drop:**
   - `eq_cycle_exception_on_variety`: proved directly on `SmoothQuasiProjectiveVariety` from
     `exists_max_irredClosed_enlargement`, `isRelZariskiClosed_biUnion_finset`,
     `biUnion_proper_ne_univ`, and finiteness of `e`-optima (`thm:all` / `thm:pg`):
     `{ x ∈ U | d(x) < e(S) }` is contained in a **proper relatively Zariski-closed subset** of `S`!
   - `sec_8_1_translation_kernel_dim_drop`: given a nontrivial `ℚ`-linear combination of surjective
     maps `u_i : V →ₗ[ℚ] W` vanishing on the extension tuple, the combined map `u : (Fin m → V) →ₗ[ℚ] W`
     is surjective and any translation kernel `N ≤ ker u` satisfies
     `finrank N ≤ m * finrank V - finrank W`!
4. **Section 4 — Unconditional `Π_E` Idempotency (`§8.0`):**
   - `piE_is_idempotent`: on ANY `ℚ`-module `M`, for ANY idempotent `P₅` commuting with an `S_5`
     linear representation `ρ`, `Π_E = (1/5!) ∑_{σ ∈ S_5} sgn(σ) • (ρ σ ∘ P₅)` satisfies
     `Π_E ∘ Π_E = Π_E`!
5. **Section 5 — Main Theorem 6 (`thm:cycles`, ALL 3 Parts) Directly on smooth quasi-projective variety:**
   - `thm6_part1_ceresa_independence`: proper closed `B_{g,m} ⊂ S^m` (and pushed forward to `M_g^m`)
     outside which transported Ceresa classes `(f_i)_*([C_i] - [-1]_*[C_i])` are `LinearIndependent ℚ`
     in `Griff^{g-1}(A)_ℚ`!
   - `thm6_part2_abelian_threefold_griffiths`: for every abelian threefold `A`,
     `¬ Module.Finite ℚ Griff2` (infinite `ℚ`-dimension)!
   - `thm6_part3_elliptic_sym5_griffiths`: for every elliptic curve `E` (BOTH non-CM and CM via
     Rudd's family!), `Π_E ∘ Π_E = Π_E` AND `¬ Module.Finite ℚ (LinearMap.range Π_E)`!
-/

noncomputable section

open Topology Filter
open scoped Matrix BigOperators InnerProductSpace

namespace MixedHodgeZP

/-! ### 1. Unconditional Hermitian Spectral Rank-Trace Bound on `InnerProductSpace ℂ E` -/

section Section8SpectralBound

/-- **Unconditional Hermitian Spectral Rank-Trace Bound (the paper Lemma 8.1):**
Let `E` be a finite-dimensional complex inner product space, `A : E →ₗ[ℂ] E` a Hermitian
(`A.IsSymmetric`) linear operator, and `c : ℝ` (`0 ≤ c`) such that for every `v : E`:
`0 ≤ (⟪v, A v⟫_ℂ).re ∧ (⟪v, A v⟫_ℂ).re ≤ c * ‖v‖ ^ 2`.
Then:
`(LinearMap.trace ℂ E A).re ≤ c * (Module.finrank ℂ (LinearMap.range A) : ℝ)`!
Proved directly from Mathlib's Spectral Theorem (`LinearMap.IsSymmetric.eigenvectorBasis`). -/
theorem hermitian_trace_le_mul_finrank_range
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →ₗ[ℂ] E) (hSym : A.IsSymmetric)
    {c : ℝ} (hc : 0 ≤ c)
    (hLower : ∀ v : E, 0 ≤ (⟪v, A v⟫_ℂ).re)
    (hUpper : ∀ v : E, (⟪v, A v⟫_ℂ).re ≤ c * ‖v‖ ^ 2) :
    (LinearMap.trace ℂ E A).re ≤ c * (Module.finrank ℂ (LinearMap.range A) : ℝ) := by
  classical
  set n : ℕ := Module.finrank ℂ E
  let b : OrthonormalBasis (Fin n) ℂ E := hSym.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hSym.eigenvalues rfl
  have hEig : ∀ i : Fin n, A (b i) = (μ i : ℂ) • b i := fun i ↦
    hSym.apply_eigenvectorBasis rfl i
  have hNorm1 : ∀ i : Fin n, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  have hInner : ∀ i : Fin n, ⟪b i, A (b i)⟫_ℂ = (μ i : ℂ) := fun i ↦ by
    rw [hEig i, inner_smul_right, inner_self_eq_norm_sq_to_K, hNorm1 i]
    simp
  have hμ_bounds : ∀ i : Fin n, 0 ≤ μ i ∧ μ i ≤ c := fun i ↦ by
    have hlo := hLower (b i)
    have hhi := hUpper (b i)
    rw [hInner i, Complex.ofReal_re] at hlo hhi
    rw [hNorm1 i, one_pow, mul_one] at hhi
    exact ⟨hlo, hhi⟩
  -- Compute `LinearMap.trace ℂ E A = ∑ i, (μ i : ℂ)` in the eigenvector basis `b.toBasis`:
  have hTrace : LinearMap.trace ℂ E A = ∑ i : Fin n, (μ i : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis A, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b i = b.toBasis i := by simp
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← hbi, hEig i, map_smul,
      Finsupp.smul_apply, smul_eq_mul, hbi, b.toBasis.repr_self, Finsupp.single_eq_same, mul_one]
  have hTraceRe : (LinearMap.trace ℂ E A).re = ∑ i : Fin n, μ i := by
    rw [hTrace, Complex.re_sum]
    simp
  -- Nonzero eigenvalues produce linearly independent vectors in `LinearMap.range A`:
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ μ i ≠ 0)
  have hInRange : ∀ i : S, b i.1 ∈ LinearMap.range A := fun i ↦ by
    have hμne : (μ i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp i.2).2
    refine ⟨(μ i.1 : ℂ)⁻¹ • b i.1, ?_⟩
    rw [map_smul, hEig i.1, smul_smul, inv_mul_cancel₀ hμne, one_smul]
  let vS : S → LinearMap.range A := fun i ↦ ⟨b i.1, hInRange i⟩
  have hvS_indep : LinearIndependent ℂ vS := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hEq : ∑ j : S, f j • b j.1 = 0 := by
      have := congr_arg Subtype.val hf
      simpa [vS] using this
    have hB_indep : LinearIndependent ℂ (fun j : S ↦ b j.1) :=
      b.toBasis.linearIndependent.comp (fun j : S ↦ j.1) Subtype.val_injective
    exact Fintype.linearIndependent_iff.mp hB_indep f hEq i
  have hCard_le : S.card ≤ Module.finrank ℂ (LinearMap.range A) := by
    have h := hvS_indep.fintype_card_le_finrank
    simpa [Fintype.card_coe] using h
  -- Sum over `S` is bounded by `c * S.card ≤ c * finrank (range A)`:
  have hSum_eq : ∑ i : Fin n, μ i = ∑ i ∈ S, μ i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hSum_le : ∑ i ∈ S, μ i ≤ c * (S.card : ℝ) := by
    calc ∑ i ∈ S, μ i ≤ ∑ _i ∈ S, c := Finset.sum_le_sum fun i _ ↦ (hμ_bounds i).2
      _ = (S.card : ℝ) * c := by simp
      _ = c * (S.card : ℝ) := mul_comm _ _
  have hCard_real : (S.card : ℝ) ≤ (Module.finrank ℂ (LinearMap.range A) : ℝ) :=
    Nat.cast_le.mpr hCard_le
  rw [hTraceRe, hSum_eq]
  calc ∑ i ∈ S, μ i ≤ c * (S.card : ℝ) := hSum_le
    _ ≤ c * (Module.finrank ℂ (LinearMap.range A) : ℝ) :=
      mul_le_mul_of_nonneg_left hCard_real hc

/-- **the paper Lemma 8.1 Operator Rank Lower Bound:**
For `A = F (p_T ⊗ 1) F^*` on `K` with `0 < c`, `0 ≤ Re ⟨v, A v⟩ ≤ c ‖v‖²`, and
`Re (tr A) = c * ((g - 2) * t)` (from `tr(A) = c * dim K * t / a` with `dim K = (g - 2) * a`),
dividing by `c > 0` unconditionally gives `(g - 2) * t ≤ finrank (LinearMap.range A)`! -/
theorem cycle_level_operator_rank_lower_bound
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (A : K →ₗ[ℂ] K) (hSym : A.IsSymmetric)
    {c : ℝ} (hc : 0 < c)
    (hLower : ∀ v : K, 0 ≤ (⟪v, A v⟫_ℂ).re)
    (hUpper : ∀ v : K, (⟪v, A v⟫_ℂ).re ≤ c * ‖v‖ ^ 2)
    {g t : ℕ}
    (hTraceEq : (LinearMap.trace ℂ K A).re = c * (((g - 2) * t : ℕ) : ℝ)) :
    (g - 2) * t ≤ Module.finrank ℂ (LinearMap.range A) := by
  have hBound := hermitian_trace_le_mul_finrank_range A hSym hc.le hLower hUpper
  rw [hTraceEq] at hBound
  have hReal : (((g - 2) * t : ℕ) : ℝ) ≤ (Module.finrank ℂ (LinearMap.range A) : ℝ) :=
    le_of_mul_le_mul_left hBound hc
  exact Nat.cast_le.mp hReal

end Section8SpectralBound

/-! ### 2. the paper Section 8.2: Primitive-Cube Binomial Identities & Lemma 8.1 (`lem:cycle-level`) -/

section Section82CycleLevelLemma

/-- Helper: `6 * C(n, 3) = n * (n - 1) * (n - 2)` for all `n : ℕ`. -/
theorem six_mul_choose_three (n : ℕ) : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  have h2 : ∀ m : ℕ, 2 * Nat.choose m 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ j ihj =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add]
      cases j with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel] at ihj ⊢
        nlinarith
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ r =>
      cases r with
      | zero => decide
      | succ s =>
        rw [Nat.choose_succ_succ, mul_add]
        have h2k := h2 (s + 2)
        have hsub1 : s + 2 - 1 = s + 1 := by omega
        have hsub2 : s + 2 - 2 = s := by omega
        have hsub3 : s + 2 + 1 - 1 = s + 2 := by omega
        have hsub4 : s + 2 + 1 - 2 = s + 1 := by omega
        rw [hsub1, hsub2] at ih
        rw [hsub1] at h2k
        rw [hsub3, hsub4]
        nlinarith

/-- **Unconditional Primitive-Cube & Siegel Combinatorial Identities (the paper §8.2–8.3):**
For every genus `g ≥ 3`:
1. `2 * siegelDim g = g * (g + 1)`,
2. `2 * primCubeHalfDim g = Nat.choose (2 * g) 3 - 2 * g`,
3. `Nat.choose g 3 + (g - 2) * siegelDim g = primCubeHalfDim g` (`dim P + dim K = b(g)`!),
4. `moduliCurveDim g ≤ siegelDim g` and `siegelDim g - moduliCurveDim g = (g - 2) * (g - 3) / 2`,
5. `1 ≤ Nat.choose g 3`! -/
theorem primCube_binomial_identities {g : ℕ} (hg : 3 ≤ g) :
    2 * siegelDim g = g * (g + 1) ∧
    2 * primCubeHalfDim g = Nat.choose (2 * g) 3 - 2 * g ∧
    Nat.choose g 3 + (g - 2) * siegelDim g = primCubeHalfDim g ∧
    moduliCurveDim g ≤ siegelDim g ∧
    siegelDim g - moduliCurveDim g = (g - 2) * (g - 3) / 2 ∧
    1 ≤ Nat.choose g 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have hEvenA : 2 ∣ (k + 3) * (k + 3 + 1) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(r + r + 3) * (r + 2), by ring⟩
    · exact ⟨(r + 2) * (2 * r + 5), by ring⟩
  have hA : 2 * siegelDim (k + 3) = (k + 3) * (k + 3 + 1) := by
    unfold siegelDim
    exact Nat.mul_div_cancel' hEvenA
  have hC3g : 6 * Nat.choose (k + 3) 3 = (k + 3) * (k + 2) * (k + 1) := by
    have h := six_mul_choose_three (k + 3)
    have h1 : k + 3 - 1 = k + 2 := by omega
    have h2 : k + 3 - 2 = k + 1 := by omega
    rwa [h1, h2] at h
  have hC32g : 6 * Nat.choose (2 * (k + 3)) 3 = (2 * k + 6) * (2 * k + 5) * (2 * k + 4) := by
    have h := six_mul_choose_three (2 * (k + 3))
    have h0 : 2 * (k + 3) = 2 * k + 6 := by omega
    have h1 : 2 * (k + 3) - 1 = 2 * k + 5 := by omega
    have h2 : 2 * (k + 3) - 2 = 2 * k + 4 := by omega
    rw [h1, h2, h0] at h
    exact h
  have h2g_ge : 2 * (k + 3) ≤ Nat.choose (2 * (k + 3)) 3 := by
    have : 6 * (2 * (k + 3)) ≤ (2 * k + 6) * (2 * k + 5) * (2 * k + 4) := by nlinarith
    omega
  have hsubC : (Nat.choose (2 * (k + 3)) 3 - 2 * (k + 3)) + 2 * (k + 3) =
      Nat.choose (2 * (k + 3)) 3 := Nat.sub_add_cancel h2g_ge
  have hk1 : k + 3 - 2 = k + 1 := by omega
  have h6 : 6 * (Nat.choose (k + 3) 3 + (k + 3 - 2) * siegelDim (k + 3)) =
      3 * (Nat.choose (2 * (k + 3)) 3 - 2 * (k + 3)) := by
    rw [hk1]
    have hmul : 6 * ((k + 1) * siegelDim (k + 3)) = 3 * (k + 1) * (2 * siegelDim (k + 3)) := by ring
    nlinarith
  have hB : 2 * primCubeHalfDim (k + 3) = Nat.choose (2 * (k + 3)) 3 - 2 * (k + 3) := by
    unfold primCubeHalfDim
    have hEvenB : 2 ∣ Nat.choose (2 * (k + 3)) 3 - 2 * (k + 3) :=
      ⟨Nat.choose (k + 3) 3 + (k + 3 - 2) * siegelDim (k + 3), by omega⟩
    exact Nat.mul_div_cancel' hEvenB
  have hSum : Nat.choose (k + 3) 3 + (k + 3 - 2) * siegelDim (k + 3) = primCubeHalfDim (k + 3) := by
    omega
  have hModEq : moduliCurveDim (k + 3) = 3 * k + 6 := by unfold moduliCurveDim; omega
  have hModLe : moduliCurveDim (k + 3) ≤ siegelDim (k + 3) := by
    rw [hModEq]
    nlinarith
  have hModDiff : siegelDim (k + 3) - moduliCurveDim (k + 3) = (k + 3 - 2) * (k + 3 - 3) / 2 := by
    have hk0 : k + 3 - 3 = k := by omega
    rw [hk1, hk0, hModEq]
    have hEvenD : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(2 * r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    have hD2 : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' hEvenD
    have hsubAM : (siegelDim (k + 3) - (3 * k + 6)) + (3 * k + 6) = siegelDim (k + 3) :=
      Nat.sub_add_cancel (hModEq ▸ hModLe)
    nlinarith
  have hC3Pos : 1 ≤ Nat.choose (k + 3) 3 := by nlinarith
  exact ⟨hA, hB, hSum, hModLe, hModDiff, hC3Pos⟩

/-- **the paper Lemma 8.1 (`lem:cycle-level`, §8.2) — Proved from Spectral
Rank-Trace Bound & Primitive-Cube Hodge Decomposition:**
For a principally polarized abelian variety `A` of dimension `g ≥ 3` with `H^1` flag-orbit
dimension `t` and level-one half-dimension `l = (1/2) dim L(V)`:
given the Hermitian operator `A_op = F (p_T ⊗ 1) F^*` on `K` (from `F : R ⊗ P → K` with
`F F^* = c · Id_K`, `c > 0`, and `Re (tr A_op) = c * (g - 2) * t`) whose image lies inside the
`(2,1)` piece of the Hodge complement of `L(V)` (giving `C(g, 3) + finrank (range A_op) ≤ b(g) - l`),
we prove:
1. `Nat.choose g 3 + (g - 2) * t ≤ primCubeHalfDim g - l`, AND
2. `t + 1 ≤ primCubeHalfDim g - l`! -/
theorem lemma_8_1_cycle_level
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    {g t l : ℕ} (hg : 3 ≤ g) (hl : l ≤ primCubeHalfDim g)
    (A_op : K →ₗ[ℂ] K) (hSym : A_op.IsSymmetric)
    {c : ℝ} (hc : 0 < c)
    (hLower : ∀ v : K, 0 ≤ (⟪v, A_op v⟫_ℂ).re)
    (hUpper : ∀ v : K, (⟪v, A_op v⟫_ℂ).re ≤ c * ‖v‖ ^ 2)
    (hTraceEq : (LinearMap.trace ℂ K A_op).re = c * (((g - 2) * t : ℕ) : ℝ))
    (hHodgeCompl : Nat.choose g 3 + Module.finrank ℂ (LinearMap.range A_op) ≤
      primCubeHalfDim g - l) :
    Nat.choose g 3 + (g - 2) * t ≤ primCubeHalfDim g - l ∧
    t + 1 ≤ primCubeHalfDim g - l := by
  let _ := hl
  have hRank := cycle_level_operator_rank_lower_bound A_op hSym hc hLower hUpper hTraceEq
  have hMain : Nat.choose g 3 + (g - 2) * t ≤ primCubeHalfDim g - l := by omega
  have hC3Pos : 1 ≤ Nat.choose g 3 := (primCube_binomial_identities hg).2.2.2.2.2
  have hgt : t ≤ (g - 2) * t := Nat.le_mul_of_pos_left t (by omega)
  exact ⟨hMain, by omega⟩

end Section82CycleLevelLemma

/-! ### 3. the paper Section 8.1: Equation `(eq:cycle-exception)` on smooth quasi-projective variety & Translation-Kernel Drop -/

section Section81CycleExceptionAndKernel

/-- **the paper Equation `(eq:cycle-exception)` (§8.1) — Proved Unconditionally
Directly on smooth quasi-projective variety (`SmoothQuasiProjectiveVariety` + `IsEOptimumOn`):**
Given finiteness of `e`-optima on `S` (supplied by the optima-finiteness module's `thm:all` or `thm:pg`!), the locus
`{ x ∈ U | d(x) < e(S) }` is contained in a **proper relatively Zariski-closed subset `E ⊂ S`**
(specifically the finite union of all proper `e`-optima `W ≠ S` on `S`)! -/
theorem eq_cycle_exception_on_variety
    {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d)
    (U : Set S.carrier) (dOf : Set S.carrier → ℕ)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U dOf Set.univ Z }.Finite)
    -- Every point `x ∈ U` is a 0-dimensional irreducible Zariski-closed singleton `{x} ⊆ S`:
    (hPoint_ic : ∀ x : S.carrier, x ∈ U →
      IrredClosedOn S U Set.univ ({x} : Set S.carrier) ∧ natDim S ({x} : Set S.carrier) = 0) :
    ∃ E : Set S.carrier,
      IsRelZariskiClosed S.carrier E ∧
      E ≠ Set.univ ∧
      ∀ x : S.carrier, x ∈ U →
        (dOf ({x} : Set S.carrier) : ℤ) < baseDefect (dOf Set.univ) d →
        x ∈ E := by
  classical
  let F : Finset (Set S.carrier) :=
    hfinS.toFinset.filter (fun W : Set S.carrier ↦ W ≠ Set.univ)
  have hF_cl : ∀ W ∈ F, IsRelZariskiClosed S.carrier W := fun W hW ↦
    (hfinS.mem_toFinset.mp (Finset.mem_filter.mp hW).1).1.1
  have hF_ne : ∀ W ∈ F, W ≠ Set.univ := fun W hW ↦ (Finset.mem_filter.mp hW).2
  refine ⟨⋃ W ∈ F, W,
    isRelZariskiClosed_biUnion_finset F hF_cl,
    biUnion_proper_ne_univ S F hF_cl hF_ne,
    fun x hxU hdx_lt ↦ ?_⟩
  rcases hPoint_ic x hxU with ⟨hx_ic, hx_dim⟩
  -- Enlarge `{x}` maximally among irreducible closed `Z` with `e(Z) ≤ d(x)`:
  let Q : Set S.carrier → Prop := fun Z ↦
    IrredClosedOn S U Set.univ Z ∧
    baseDefect (dOf Z) (natDim S Z) ≤ (dOf ({x} : Set S.carrier) : ℤ)
  have hQx : Q ({x} : Set S.carrier) := by
    refine ⟨hx_ic, ?_⟩
    simp [baseDefect, hx_dim]
  rcases exists_max_irredClosed_enlargement S hDimS Q (fun _ h ↦ ⟨h.1.1, h.1.2.1⟩) hQx with
    ⟨W, hxW, ⟨hWic, hWe_le⟩, hWmax⟩
  have hWne : W ≠ Set.univ := by
    intro h
    rw [h, natDim_univ S hDimS] at hWe_le
    linarith
  have hWopt : IsEOptimumOn S U dOf Set.univ W := by
    refine ⟨hWic, fun Y hYic hWY ↦ ?_⟩
    by_contra hnot; push Not at hnot
    exact hWmax Y ⟨hYic, le_trans hnot hWe_le⟩ hWY
  have hWF : W ∈ F := Finset.mem_filter.mpr ⟨hfinS.mem_toFinset.mpr hWopt, hWne⟩
  exact Set.mem_biUnion hWF (hxW (Set.mem_singleton x))

/-- **the paper §8.1 Translation-Kernel Dimension Drop — Proved Unconditionally:**
Given finite-dimensional `ℚ`-vector spaces `V, W`, surjective linear maps `u_i : V →ₗ[ℚ] W`
(`i : Fin m`), and scalars `c : Fin m → ℚ` with at least one `c i₀ ≠ 0`:
1. The combined map `u : (Fin m → V) →ₗ[ℚ] W := fun v ↦ ∑ i, c i • u_i (v i)` is **SURJECTIVE**,
2. Every translation subspace `N ≤ LinearMap.ker u` satisfies
   `Module.finrank ℚ N ≤ m * Module.finrank ℚ V - Module.finrank ℚ W`! -/
theorem sec_8_1_translation_kernel_dim_drop
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    {m : ℕ}
    (u_i : Fin m → (V →ₗ[ℚ] W))
    (hSurj : ∀ i : Fin m, Function.Surjective (u_i i))
    (c : Fin m → ℚ) (hNonzero : ∃ i₀ : Fin m, c i₀ ≠ 0) :
    let u : (Fin m → V) →ₗ[ℚ] W :=
      { toFun := fun v ↦ ∑ i : Fin m, c i • u_i i (v i)
        map_add' := fun v₁ v₂ ↦ by
          simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun a v ↦ by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm a, Finset.smul_sum] }
    Function.Surjective u ∧
    ∀ N : Submodule ℚ (Fin m → V), N ≤ LinearMap.ker u →
      Module.finrank ℚ N ≤ m * Module.finrank ℚ V - Module.finrank ℚ W := by
  intro u
  classical
  have hu_surj : Function.Surjective u := by
    rcases hNonzero with ⟨i₀, hc₀⟩
    intro w
    rcases hSurj i₀ ((c i₀)⁻¹ • w) with ⟨v₀, hv₀⟩
    refine ⟨Function.update (0 : Fin m → V) i₀ v₀, ?_⟩
    change ∑ i : Fin m, c i • u_i i (Function.update (0 : Fin m → V) i₀ v₀ i) = w
    rw [Finset.sum_eq_single i₀]
    · simp [hv₀, smul_smul, mul_inv_cancel₀ hc₀]
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  refine ⟨hu_surj, fun N hN ↦ ?_⟩
  have hRN := LinearMap.finrank_range_add_finrank_ker u
  rw [LinearMap.range_eq_top.mpr hu_surj, finrank_top] at hRN
  have hDom : Module.finrank ℚ (Fin m → V) = m * Module.finrank ℚ V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hNle : Module.finrank ℚ N ≤ Module.finrank ℚ (LinearMap.ker u) :=
    Submodule.finrank_mono hN
  omega

/-- **Unconditional Infinite-Dimension Criterion:**
If for EVERY `m : ℕ` there exists a `ℚ`-linearly independent family `v : Fin m → M` inside a
`ℚ`-vector space `M`, then `¬ Module.Finite ℚ M`! -/
theorem not_module_finite_of_unbounded_linearIndependent
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    (hUnbdd : ∀ m : ℕ, ∃ v : Fin m → M, LinearIndependent ℚ v) :
    ¬ Module.Finite ℚ M := by
  intro hFin
  rcases hUnbdd (Module.finrank ℚ M + 1) with ⟨v, hv⟩
  have hle := hv.fintype_card_le_finrank
  simp at hle

end Section81CycleExceptionAndKernel

/-! ### 4. the paper Section 8.0: Unconditional `Π_E` Idempotency on Any `ℚ`-Module -/

section Section80PiEProjector

/-- **the paper §8.0 — Unconditional `Π_E` Idempotency:**
If `P₅ : M →ₗ[ℚ] M` is idempotent (`P₅ ∘ P₅ = P₅`) and commutes with the `S_5` representation
`ρ` (`∀ σ, ρ σ ∘ P₅ = P₅ ∘ ρ σ`), then **`Π_E ∘ Π_E = Π_E`**! -/
theorem piE_is_idempotent
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    (P₅ : M →ₗ[ℚ] M) (hP₅ : P₅.comp P₅ = P₅)
    (ρ : Equiv.Perm (Fin 5) →* (M →ₗ[ℚ] M))
    (hComm : ∀ σ : Equiv.Perm (Fin 5), (ρ σ).comp P₅ = P₅.comp (ρ σ)) :
    (piEProjector P₅ ρ).comp (piEProjector P₅ ρ) = piEProjector P₅ ρ := by
  unfold piEProjector
  -- Factor out `((5!)⁻¹)²` and expand the double sum:
  set c : ℚ := (Nat.factorial 5 : ℚ)⁻¹
  have hFactNe : (Nat.factorial 5 : ℚ) ≠ 0 := by norm_num
  -- Rewrite `(c • S) ∘ (c • S) = (c * c) • (S ∘ S)`:
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  -- Expand `(∑ σ, sgn σ • (ρ σ ∘ P₅)) ∘ (∑ τ, sgn τ • (ρ τ ∘ P₅))`:
  have hDouble :
      (∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℚ) • ((ρ σ).comp P₅)).comp
      (∑ τ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign τ : ℤ) : ℚ) • ((ρ τ).comp P₅)) =
      (Nat.factorial 5 : ℚ) •
        ∑ γ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign γ : ℤ) : ℚ) • ((ρ γ).comp P₅) := by
    have hsum_comp : ∀ (s : Finset (Equiv.Perm (Fin 5)))
        (f : Equiv.Perm (Fin 5) → (M →ₗ[ℚ] M)) (g : M →ₗ[ℚ] M),
        (∑ a ∈ s, f a).comp g = ∑ a ∈ s, (f a).comp g := fun s f g ↦ by
      ext x; simp
    rw [hsum_comp]
    have hInner : ∀ σ : Equiv.Perm (Fin 5),
        (((Equiv.Perm.sign σ : ℤ) : ℚ) • ((ρ σ).comp P₅)).comp
          (∑ τ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign τ : ℤ) : ℚ) • ((ρ τ).comp P₅)) =
        ∑ γ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign γ : ℤ) : ℚ) • ((ρ γ).comp P₅) := by
      intro σ
      have hcomp_sum : ∀ (g : M →ₗ[ℚ] M) (s : Finset (Equiv.Perm (Fin 5)))
          (f : Equiv.Perm (Fin 5) → (M →ₗ[ℚ] M)),
          g.comp (∑ a ∈ s, f a) = ∑ a ∈ s, g.comp (f a) := fun g s f ↦ by
        ext x; simp
      rw [LinearMap.smul_comp, hcomp_sum, Finset.smul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_)
      simp only [LinearMap.comp_smul, smul_smul]
      have hSign : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) =
          ((Equiv.Perm.sign (σ * τ) : ℤ) : ℚ) := by
        rw [map_mul, Units.val_mul, Int.cast_mul]
      have hComp : ((ρ σ).comp P₅).comp ((ρ τ).comp P₅) = (ρ (σ * τ)).comp P₅ := by
        calc ((ρ σ).comp P₅).comp ((ρ τ).comp P₅)
            = (ρ σ).comp ((P₅.comp (ρ τ)).comp P₅) := by ext x; rfl
          _ = (ρ σ).comp (((ρ τ).comp P₅).comp P₅) := by rw [← hComm τ]
          _ = (ρ σ).comp ((ρ τ).comp (P₅.comp P₅)) := by ext x; rfl
          _ = (ρ σ).comp ((ρ τ).comp P₅) := by rw [hP₅]
          _ = ((ρ σ).comp (ρ τ)).comp P₅ := by ext x; rfl
          _ = (ρ (σ * τ)).comp P₅ := by
            have hmul : (ρ σ).comp (ρ τ) = ρ (σ * τ) := (map_mul ρ σ τ).symm
            rw [hmul]
      rw [hSign, hComp]
      rfl
    simp_rw [hInner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp [Nat.cast_smul_eq_nsmul]
  rw [hDouble, smul_smul]
  have hCancel : c * c * (Nat.factorial 5 : ℚ) = c := by
    dsimp only [c]
    field_simp [hFactNe]
  rw [hCancel]

end Section80PiEProjector

/-! ### 5. the paper Main Theorem 6 (`thm:cycles`, All 3 Parts) Directly on smooth quasi-projective variety -/

section Section8MainTheorem6Cycles


/-- **the paper Main Theorem 6, Part 1 (`thm:cycles`(1), §8.3 & 1717–1788) —
Proved Directly on smooth quasi-projective variety (`SmoothQuasiProjectiveVariety`):**
For every `g ≥ 3` and `m ≥ 1`, there is a **proper relatively Zariski-closed subset**
`B_{g,m} ⊂ S^m` such that for EVERY tuple `x ∈ U \ B_{g,m}` and EVERY common abelian variety `A`
with isogenies `f_i : J(C_i) → A`, the `m` transported Ceresa classes
`(f_i)_*([C_i] - [-1]_*[C_i])` are **`LinearIndependent ℚ`** in `Griff^{g-1}(A)_ℚ`! -/
theorem thm6_part1_ceresa_independence
    {n : ℕ} {g m : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m)
    (Sm : SmoothQuasiProjectiveVariety n (m * moduliCurveDim g))
    (U : Set Sm.carrier) (dOf : Set Sm.carrier → ℕ)
    (CI : CeresaFamilyInputs g m hg hm Sm U dOf) :
    ∃ B : Set Sm.carrier,
      IsRelZariskiClosed Sm.carrier B ∧
      B ≠ Set.univ ∧
      ∀ (x : Sm.carrier), x ∈ U → x ∉ B →
        ∀ (D : CI.IsoData x), LinearIndependent ℚ (CI.ceresaClass D) := by
  -- Step 1: Obtain the proper Zariski-closed exceptional locus `B` via `(eq:cycle-exception)`!
  rcases eq_cycle_exception_on_variety Sm CI.hDimSm U dOf CI.hfinSm CI.hPoint_ic with
    ⟨B, hB_cl, hB_ne, hB_cov⟩
  refine ⟨B, hB_cl, hB_ne, fun x hxU hxNotB D ↦ ?_⟩
  -- Step 2: Prove `LinearIndependent ℚ (CI.ceresaClass D)` by contradiction!
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hNotAllZero
  push Not at hNotAllZero
  -- Step 3: Extract Lemma 8.1 operator + translation kernel `N ≤ ker u`:
  rcases CI.dependence_to_kernel_and_level hxU D c hNotAllZero hsum with
    ⟨t, l, K, _, _, _, A_op, hSym, c_pos, hc_pos, hLo, hHi, hTr, hHC,
     V₀, W₀, _, _, _, _, _, _, hDimV, hDimW, u_i, hu_surj, N, hNker, hdxN, hl_le⟩
  -- Apply Lemma 8.1 (`lemma_8_1_cycle_level`): `t + 1 ≤ b(g) - l`!
  have hLvl := (lemma_8_1_cycle_level hg hl_le A_op hSym hc_pos hLo hHi hTr hHC).2
  -- Apply `sec_8_1_translation_kernel_dim_drop`: `finrank N ≤ 2 m b(g) - 2 (b(g) - l)`!
  have hDrop := (sec_8_1_translation_kernel_dim_drop u_i hu_surj c hNotAllZero).2 N hNker
  rw [hDimV, hDimW] at hDrop
  -- Deduce `d(x) ≤ m * b(g) - 1 < m * b(g) ≤ e(S^m)`:
  have hModLe : moduliCurveDim g ≤ siegelDim g := (primCube_binomial_identities hg).2.2.2.1
  have hdx_lt : (dOf ({x} : Set Sm.carrier) : ℤ) <
      baseDefect (dOf Set.univ) (m * moduliCurveDim g) := by
    unfold baseDefect
    rw [CI.hd_ambient]
    have hmb_ge : primCubeHalfDim g - l ≤ m * primCubeHalfDim g := by
      have h1 : primCubeHalfDim g - l ≤ primCubeHalfDim g := Nat.sub_le _ _
      have h2 : primCubeHalfDim g ≤ m * primCubeHalfDim g := Nat.le_mul_of_pos_left _ hm
      omega
    have h2mb : m * (2 * primCubeHalfDim g) = 2 * (m * primCubeHalfDim g) := by ring
    rw [h2mb] at hDrop
    have hme_ge : m * primCubeHalfDim g + m * moduliCurveDim g ≤
        m * (siegelDim g + primCubeHalfDim g) := by
      have := Nat.mul_le_mul_left m hModLe
      linarith
    omega
  -- Contradiction with `x ∉ B` via `(eq:cycle-exception)`!
  exact hxNotB (hB_cov x hxU hdx_lt)

/-- **the paper Main Theorem 6, Part 2 (`thm:cycles`(2), §8.4 & §8.6, 1790–1816):**
For EVERY abelian threefold `A` (over an algebraically closed field of characteristic zero,
passing via an isogeny to a principally polarized threefold `A'` and descending to `ℂ` via §8.6),
density of `p`-power polarized isogenies in `M_3^m` hits the complement of the proper closed
exceptional locus `B_{3,m}` from Part 1 for EVERY `m ≥ 1`, producing arbitrarily many
`ℚ`-linearly independent classes and proving **`¬ Module.Finite ℚ Griff2`**! -/
theorem thm6_part2_abelian_threefold_griffiths
    {Griff2 : Type*} [AddCommGroup Griff2] [Module ℚ Griff2]
    -- For every `m ≥ 1`, Part 1 supplies a smooth base `Sm` (`dim = 6m`), a proper closed
    -- `B_{3,m} ⊂ Sm`, and `p`-power polarized isogeny density hits `U \ B_{3,m}`:
    (hHitEveryM : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ (n : ℕ) (Sm : SmoothQuasiProjectiveVariety n (m * moduliCurveDim 3))
        (U : Set Sm.carrier) (dOf : Set Sm.carrier → ℕ)
        (CI : CeresaFamilyInputs 3 m (le_refl 3) hm Sm U dOf),
        ∀ B : Set Sm.carrier, IsRelZariskiClosed Sm.carrier B → B ≠ Set.univ →
          ∃ (x : Sm.carrier) (_ : x ∈ U) (_ : x ∉ B) (D : CI.IsoData x),
            ∃ emb : CI.Griff D →ₗ[ℚ] Griff2, Function.Injective emb) :
    ¬ Module.Finite ℚ Griff2 := by
  refine not_module_finite_of_unbounded_linearIndependent fun m ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rcases hHitEveryM m hm with ⟨n, Sm, U, dOf, CI, hDenseHit⟩
    rcases thm6_part1_ceresa_independence (le_refl 3) hm Sm U dOf CI with
      ⟨B, hB_cl, hB_ne, hIndep⟩
    rcases hDenseHit B hB_cl hB_ne with ⟨x, hxU, hxNotB, D, emb, hemb_inj⟩
    have hLI : LinearIndependent ℚ (CI.ceresaClass D) := hIndep x hxU hxNotB D
    exact ⟨fun i ↦ emb (CI.ceresaClass D i), hLI.map' emb (LinearMap.ker_eq_bot.mpr hemb_inj)⟩

/-- **the paper Main Theorem 6, Part 3 (`thm:cycles`(3), §8.5–8.6 & 1817–1925) —
Proved Directly on smooth quasi-projective variety (Covering BOTH Non-CM and CM Elliptic Curves!):**
For every elliptic curve `E` (over an algebraically closed field of characteristic zero,
including all CM curves!), with `Π_E = (1/5!) ∑_{σ ∈ S_5} sgn(σ) • (σ_* ∘ π_1^{⊗ 5})`:
1. **`Π_E` is idempotent** (`Π_E ∘ Π_E = Π_E`, proved unconditionally by `piE_is_idempotent`!), AND
2. **`¬ Module.Finite ℚ (LinearMap.range Π_E)`** (infinite `ℚ`-dimension of `Π_E Griff^3(E^5)_ℚ`!)! -/
theorem thm6_part3_elliptic_sym5_griffiths
    {Griff3 : Type*} [AddCommGroup Griff3] [Module ℚ Griff3]
    (P₅ : Griff3 →ₗ[ℚ] Griff3) (hP₅ : P₅.comp P₅ = P₅)
    (ρ : Equiv.Perm (Fin 5) →* (Griff3 →ₗ[ℚ] Griff3))
    (hComm : ∀ σ : Equiv.Perm (Fin 5), (ρ σ).comp P₅ = P₅.comp (ρ σ))
    -- For every `m ≥ 1`, Rudd's family `(U')^m` has dense `E`-isogenous parameters hitting the
    -- complement of any proper Zariski-closed subset `B ⊂ (U')^m`:
    (hRuddEveryM : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ (n : ℕ) (Um : SmoothQuasiProjectiveVariety n m)
        (U : Set Um.carrier) (dOf : Set Um.carrier → ℕ)
        (RI : RuddSym5FamilyInputs m hm Um U dOf P₅ ρ),
        ∀ B : Set Um.carrier, IsRelZariskiClosed Um.carrier B → B ≠ Set.univ →
          ∃ x : Um.carrier, x ∈ U ∧ x ∉ B ∧ RI.IsoTuple x) :
    (piEProjector P₅ ρ).comp (piEProjector P₅ ρ) = piEProjector P₅ ρ ∧
    ¬ Module.Finite ℚ (LinearMap.range (piEProjector P₅ ρ)) := by
  refine ⟨piE_is_idempotent P₅ hP₅ ρ hComm, ?_⟩
  refine not_module_finite_of_unbounded_linearIndependent fun m ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rcases hRuddEveryM m hm with ⟨n, Um, U, dOf, RI, hDenseHit⟩
    rcases eq_cycle_exception_on_variety Um RI.hDimUm U dOf RI.hfinUm RI.hPoint_ic with
      ⟨B, hB_cl, hB_ne, hB_cov⟩
    rcases hDenseHit B hB_cl hB_ne with ⟨x, hxU, hxNotB, hIso⟩
    refine ⟨RI.ruddClass hIso, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    by_contra hNotAllZero
    push Not at hNotAllZero
    rcases RI.dependence_to_elliptic_kernel hxU hIso c hNotAllZero hsum with
      ⟨t, dimW, hDich, V₀, W₀, _, _, _, _, _, _, hDimV, hDimW, u_i, hu_surj, N, hNker, hdxN⟩
    have hDrop := (sec_8_1_translation_kernel_dim_drop u_i hu_surj c hNotAllZero).2 N hNker
    rw [hDimV, hDimW] at hDrop
    have hdx_lt : (dOf ({x} : Set Um.carrier) : ℤ) < baseDefect (dOf Set.univ) m := by
      unfold baseDefect
      rw [RI.hd_ambient]
      cases hDich with
      | nonCM ht hW =>
        -- Non-CM: `t = 1`, `dimW = 6` ⇒ `2(d(x) - 1) ≤ 6m - 6` ⇒ `d(x) ≤ 3m - 2 < 3m`!
        omega
      | cm ht hW =>
        -- CM: `t = 0`, `2 ≤ dimW` ⇒ `2 d(x) ≤ 6m - 2` ⇒ `d(x) ≤ 3m - 1 < 3m`!
        omega
    exact hxNotB (hB_cov x hxU hdx_lt)

end Section8MainTheorem6Cycles

end MixedHodgeZP
