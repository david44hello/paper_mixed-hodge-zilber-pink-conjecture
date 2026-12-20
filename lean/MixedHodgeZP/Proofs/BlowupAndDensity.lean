-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.Compact
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import MixedHodgeZP.Defs.DensityDefs

/-!
# Proofs for Section 7: Blowup Counterexample and Base-Codimension Density Criterion

Proves:
- `sec_7_1_jordan_triple_no_hyperplane_proof`: full Takagi unitary-congruence diagonalization
  of complex symmetric matrices (via compact maximization on the unit sphere and first-variation
  calculus), explicit Jordan triple-product identity
  `S_{ij} S̄_{jk} S_{ki} + S_{ki} S̄_{jk} S_{ij} = 2 E_{ii}`, and general hyperplane
  obstruction for EVERY nonzero complex symmetric matrix `A` when `g ≥ 3`.
- `sec_7_1_blowup_table_concrete_proof`: exact `(dim, d, r, δ, e)` table for
  `S = Bl_{(x,y)}(C × D)`, `W'`, and `E`.
- `theorem_7_1_blowup_counterexample_proof`: derives `IsStrictSpecial Z ↔ Z = W' ∨ Z = E`
  from the group-drop strata and Lemma 6.2, establishes literal typicality of `E` and
  atypicality of `W'`, proves point-level nonemptiness of the typical locus, and proves
  failure of Zariski density of the full Hodge locus (independent of arithmetic comparison).
- `theorem_7_2_local_sufficiency_no_arith_proof`: local slice sufficiency `(3) ⇒ (1)` on a
  shrunk local neighborhood with ZERO arithmetic comparison or finiteness assumptions,
  deriving a strict special subvariety from `d(W) < d(S)` by maximizing dimension at fixed `d`.
- `theorem_7_2_typical_density_equiv_proof`: full equivalence `(1) ⇔ (2) ⇔ (3)`.
- `theorem_7_2_pure_analytic_density_proof`: complex-analytic density of full and typical
  Hodge loci in the pure case.
- `corollary_7_3_equidimensional_proof` and `corollary_7_3_image_intersection_component_proof`.
-/

@[expose] public section

namespace MixedHodgeZP

open Matrix Finset

/-! ## Section 7.1: Full Takagi Unitary-Congruence Diagonalization -/

private def symBilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j

private lemma symBilin_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᵀ = A)
    (u v : EuclideanSpace ℂ (Fin n)) :
    symBilin A u v = symBilin A v u := by
  unfold symBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hji : A j i = A i j := congrFun (congrFun hA i) j
  rw [hji]
  ring

private lemma symBilin_add_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    symBilin A (u₁ + u₂) v = symBilin A u₁ v + symBilin A u₂ v := by
  unfold symBilin
  simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private lemma symBilin_add_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    symBilin A u (v₁ + v₂) = symBilin A u v₁ + symBilin A u v₂ := by
  unfold symBilin
  simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma symBilin_smul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    symBilin A (c • u) v = c * symBilin A u v := by
  unfold symBilin
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma symBilin_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    symBilin A u (c • v) = c * symBilin A u v := by
  unfold symBilin
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma symBilin_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) :
    symBilin A u 0 = 0 := by
  simp [symBilin]

private lemma symBilin_eq_zero_of_isMaxOn_sphere {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᵀ = A) {v₀ : EuclideanSpace ℂ (Fin n)} (hv₀ : ‖v₀‖ = 1)
    (hmax : ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 →
      Complex.normSq (symBilin A v v) ≤ Complex.normSq (symBilin A v₀ v₀))
    {w : EuclideanSpace ℂ (Fin n)} (horth : inner ℂ v₀ w = 0) :
    symBilin A v₀ w = 0 := by
  by_cases hQ0 : symBilin A v₀ v₀ = 0
  · have hQall : ∀ v : EuclideanSpace ℂ (Fin n), symBilin A v v = 0 := by
      intro v
      by_cases hv : v = 0
      · subst hv; exact symBilin_zero_right A 0
      · have hnorm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
        let u : EuclideanSpace ℂ (Fin n) := ((‖v‖ : ℂ)⁻¹) • v
        have hu : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hle := hmax u hu
        rw [hQ0, map_zero] at hle
        have hsq0 : Complex.normSq (symBilin A u u) = 0 :=
          le_antisymm hle (Complex.normSq_nonneg _)
        have hu0 : symBilin A u u = 0 := Complex.normSq_eq_zero.mp hsq0
        rw [symBilin_smul_left, symBilin_smul_right] at hu0
        have hne : ((‖v‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left hne)).resolve_left hne
    have hpol : symBilin A (v₀ + w) (v₀ + w) =
        symBilin A v₀ v₀ + 2 * symBilin A v₀ w + symBilin A w w := by
      rw [symBilin_add_left, symBilin_add_right, symBilin_add_right, symBilin_comm hA w v₀]
      ring
    rw [hQall (v₀ + w), hQall v₀, hQall w] at hpol
    have h2 : (2 : ℂ) * symBilin A v₀ w = 0 := by linear_combination -hpol
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · by_cases hw0 : w = 0
    · subst hw0; exact symBilin_zero_right A v₀
    · have hre_zero : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 → inner ℂ v₀ u = 0 →
          (symBilin A v₀ u * star (symBilin A v₀ v₀)).re = 0 := by
        intro u hu horthu
        let c0 : ℂ := symBilin A v₀ v₀
        let b0 : ℂ := symBilin A v₀ u
        let d0 : ℂ := symBilin A u u
        let γ : ℝ → EuclideanSpace ℂ (Fin n) :=
          fun t => (Real.cos t : ℂ) • v₀ + (Real.sin t : ℂ) • u
        have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := by
          intro t
          have hinner_t : inner ℂ ((Real.cos t : ℂ) • v₀) ((Real.sin t : ℂ) • u) = 0 := by
            rw [inner_smul_left, inner_smul_right, horthu, mul_zero, mul_zero]
          have hsq : ‖γ t‖ ^ 2 = 1 := by
            dsimp only [γ]
            rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner_t]
            simp only [← sq, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv₀, hu, mul_one,
              sq_abs]
            exact Real.cos_sq_add_sin_sq t
          nlinarith [norm_nonneg (γ t)]
        have hQγ : ∀ t : ℝ, symBilin A (γ t) (γ t) =
            ((Real.cos t : ℂ) ^ 2) * c0 +
              (2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) * b0 +
              ((Real.sin t : ℂ) ^ 2) * d0 := by
          intro t
          dsimp only [γ, c0, b0, d0]
          rw [symBilin_add_left, symBilin_add_right, symBilin_add_right]
          rw [symBilin_smul_left, symBilin_smul_right, symBilin_smul_left, symBilin_smul_right,
            symBilin_smul_left, symBilin_smul_right, symBilin_smul_left, symBilin_smul_right,
            symBilin_comm hA u v₀]
          ring
        let f : ℝ → ℝ := fun t => Complex.normSq (symBilin A (γ t) (γ t))
        have hmax_f : IsLocalMax f 0 := by
          refine Filter.Eventually.of_forall fun t => ?_
          have hγ0 : γ 0 = v₀ := by simp [γ]
          dsimp only [f]
          rw [hγ0]
          exact hmax (γ t) (hγ_norm t)
        let fre : ℝ → ℝ := fun t =>
          (Real.cos t) ^ 2 * c0.re + (2 * Real.cos t * Real.sin t) * b0.re +
            (Real.sin t) ^ 2 * d0.re
        let fim : ℝ → ℝ := fun t =>
          (Real.cos t) ^ 2 * c0.im + (2 * Real.cos t * Real.sin t) * b0.im +
            (Real.sin t) ^ 2 * d0.im
        have hf_eq : f = fun t => (fre t) ^ 2 + (fim t) ^ 2 := by
          ext t
          dsimp only [f, fre, fim]
          rw [hQγ t, Complex.normSq_apply]
          have hre_t : (((Real.cos t : ℂ) ^ 2) * c0 +
              (2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) * b0 +
              ((Real.sin t : ℂ) ^ 2) * d0).re =
              (Real.cos t) ^ 2 * c0.re + (2 * Real.cos t * Real.sin t) * b0.re +
                (Real.sin t) ^ 2 * d0.re := by
            simp only [sq, Complex.add_re, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
            ring
          have him_t : (((Real.cos t : ℂ) ^ 2) * c0 +
              (2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) * b0 +
              ((Real.sin t : ℂ) ^ 2) * d0).im =
              (Real.cos t) ^ 2 * c0.im + (2 * Real.cos t * Real.sin t) * b0.im +
                (Real.sin t) ^ 2 * d0.im := by
            simp only [sq, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
            ring
          rw [hre_t, him_t]
          ring
        have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
        have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
        have hcos2 : HasDerivAt (fun t => (Real.cos t) ^ 2) 0 0 := by
          simpa using hcos.fun_pow 2
        have hsin2 : HasDerivAt (fun t => (Real.sin t) ^ 2) 0 0 := by
          simpa using hsin.fun_pow 2
        have hcs : HasDerivAt (fun t => 2 * Real.cos t * Real.sin t) 2 0 := by
          have h1 : HasDerivAt (fun t => 2 * Real.cos t) 0 0 := by
            simpa using hcos.const_mul 2
          have h2 : HasDerivAt (fun t => (2 * Real.cos t) * Real.sin t)
              (0 * Real.sin 0 + (2 * Real.cos 0) * 1) 0 :=
            HasDerivAt.fun_mul h1 hsin
          simpa using h2
        have hfre : HasDerivAt fre (2 * b0.re) 0 := by
          have h1 : HasDerivAt
              (fun t => (Real.cos t) ^ 2 * c0.re + (2 * Real.cos t * Real.sin t) * b0.re)
              (0 * c0.re + 2 * b0.re) 0 :=
            HasDerivAt.fun_add (hcos2.mul_const c0.re) (hcs.mul_const b0.re)
          have h2 : HasDerivAt fre ((0 * c0.re + 2 * b0.re) + 0 * d0.re) 0 :=
            HasDerivAt.fun_add h1 (hsin2.mul_const d0.re)
          simpa using h2
        have hfim : HasDerivAt fim (2 * b0.im) 0 := by
          have h1 : HasDerivAt
              (fun t => (Real.cos t) ^ 2 * c0.im + (2 * Real.cos t * Real.sin t) * b0.im)
              (0 * c0.im + 2 * b0.im) 0 :=
            HasDerivAt.fun_add (hcos2.mul_const c0.im) (hcs.mul_const b0.im)
          have h2 : HasDerivAt fim ((0 * c0.im + 2 * b0.im) + 0 * d0.im) 0 :=
            HasDerivAt.fun_add h1 (hsin2.mul_const d0.im)
          simpa using h2
        have hf_deriv : HasDerivAt f (2 * fre 0 * (2 * b0.re) + 2 * fim 0 * (2 * b0.im)) 0 := by
          rw [hf_eq]
          have h1 : HasDerivAt (fun t => (fre t) ^ 2) (2 * fre 0 ^ (2 - 1) * (2 * b0.re)) 0 :=
            hfre.fun_pow 2
          have h2 : HasDerivAt (fun t => (fim t) ^ 2) (2 * fim 0 ^ (2 - 1) * (2 * b0.im)) 0 :=
            hfim.fun_pow 2
          simpa [pow_one] using HasDerivAt.fun_add h1 h2
        have hzero : 2 * fre 0 * (2 * b0.re) + 2 * fim 0 * (2 * b0.im) = 0 :=
          hmax_f.hasDerivAt_eq_zero hf_deriv
        have hfre0 : fre 0 = c0.re := by simp [fre]
        have hfim0 : fim 0 = c0.im := by simp [fim]
        rw [hfre0, hfim0] at hzero
        have : (b0 * star c0).re = b0.re * c0.re + b0.im * c0.im := by
          simp [Complex.mul_re]
        linarith
      have hwnorm : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℂ (Fin n) := ((‖w‖ : ℂ)⁻¹) • w
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hwnorm.ne']
      have hu_orth : inner ℂ v₀ u = 0 := by
        simp [u, inner_smul_right, horth]
      have hre := hre_zero u hu_norm hu_orth
      have hiu_norm : ‖Complex.I • u‖ = 1 := by
        simp [norm_smul, hu_norm]
      have hiu_orth : inner ℂ v₀ (Complex.I • u) = 0 := by
        simp [inner_smul_right, hu_orth]
      have him_raw := hre_zero (Complex.I • u) hiu_norm hiu_orth
      rw [symBilin_smul_right] at him_raw
      have him : (symBilin A v₀ u * star (symBilin A v₀ v₀)).im = 0 := by
        have : (Complex.I * (symBilin A v₀ u * star (symBilin A v₀ v₀))).re =
            -(symBilin A v₀ u * star (symBilin A v₀ v₀)).im := by
          simp [Complex.mul_re]
        rw [mul_assoc] at him_raw
        linarith
      have hprod0 : symBilin A v₀ u * star (symBilin A v₀ v₀) = 0 :=
        Complex.ext (by simpa using hre) (by simpa using him)
      have hBu0 : symBilin A v₀ u = 0 :=
        (mul_eq_zero.mp hprod0).resolve_right (star_ne_zero.mpr hQ0)
      rw [symBilin_smul_right] at hBu0
      exact (mul_eq_zero.mp hBu0).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr hwnorm.ne'))

/-- Takagi / unitary-congruence diagonalization: every complex symmetric matrix `A` admits
a unitary matrix `U` (`Uᴴ * U = 1`) such that `Uᵀ * A * U` is diagonal. -/
private theorem exists_unitary_congruence_diagonal :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), Aᵀ = A →
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ ∀ i j : Fin n, i ≠ j → (Uᵀ * A * U) i j = 0
  | 0, A, _ => ⟨1, by simp, fun i => i.elim0⟩
  | n + 1, A, hA => by
    let S : Set (EuclideanSpace ℂ (Fin (n + 1))) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨EuclideanSpace.single 0 1, ?_⟩
      simp [S]
    have hcont_Q : Continuous (fun v : EuclideanSpace ℂ (Fin (n + 1)) => symBilin A v v) := by
      unfold symBilin
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hpi : ∀ k : Fin (n + 1), Continuous (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v k) :=
        fun k => (PiLp.continuous_apply 2 (fun _ => ℂ) k)
      exact ((hpi i).mul continuous_const).mul (hpi j)
    have hcont : Continuous (fun v : EuclideanSpace ℂ (Fin (n + 1)) =>
        Complex.normSq (symBilin A v v)) :=
      Complex.continuous_normSq.comp hcont_Q
    obtain ⟨v₀, hv₀S, hv₀max⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀S
    have hmax : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖v‖ = 1 →
        Complex.normSq (symBilin A v v) ≤ Complex.normSq (symBilin A v₀ v₀) := by
      intro v hv
      exact hv₀max (by simpa [S] using hv)
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := (Submodule.span ℂ {v₀})ᗮ
    have hdimK : Module.finrank ℂ K = n := by
      have hspan_dim : Module.finrank ℂ (Submodule.span ℂ ({v₀} : Set _)) = 1 := by
        rw [finrank_span_singleton]
        intro h0
        rw [h0, norm_zero] at hv₀_norm
        norm_num at hv₀_norm
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({v₀} : Set _))
      rw [finrank_euclideanSpace_fin, hspan_dim] at hadd
      change 1 + Module.finrank ℂ K = n + 1 at hadd
      omega
    let bK : OrthonormalBasis (Fin n) ℂ K :=
      (stdOrthonormalBasis ℂ K).reindex (Fintype.equivFinOfCardEq (by simp [hdimK]))
    let col : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
      Fin.cases v₀ (fun j => (bK j : EuclideanSpace ℂ (Fin (n + 1))))
    have hcol_ortho : Orthonormal ℂ col := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [col, inner_self_eq_norm_sq_to_K, hv₀_norm]
        · have hj' : (bK j' : EuclideanSpace ℂ (Fin (n + 1))) ∈ K := (bK j').2
          have h0 : inner ℂ v₀ (bK j' : EuclideanSpace ℂ (Fin (n + 1))) = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp hj'
          have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simpa [col, hne] using h0
      · refine Fin.cases ?_ (fun j' => ?_) j
        · have hi' : (bK i' : EuclideanSpace ℂ (Fin (n + 1))) ∈ K := (bK i').2
          have h0 : inner ℂ (bK i' : EuclideanSpace ℂ (Fin (n + 1))) v₀ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp hi'
          have hne : i'.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i'
          simpa [col, hne] using h0
        · have h := (orthonormal_iff_ite.mp bK.orthonormal) i' j'
          simpa [col, Submodule.coe_inner] using h
    let U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun r c => col c r)
    have hU₁_unitary : U₁ᴴ * U₁ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : inner ℂ (col i) (col j) = ∑ k : Fin (n + 1), star (col i k) * col j k := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [RCLike.inner_apply, mul_comm]
      have h := (orthonormal_iff_ite.mp hcol_ortho) i j
      rw [hinner] at h
      simpa [U₁, Matrix.conjTranspose_apply] using h
    have hU₁_entry : ∀ i j : Fin (n + 1), (U₁ᵀ * A * U₁) i j = symBilin A (col i) (col j) := by
      intro i j
      unfold symBilin
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U₁, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hrow0 : ∀ j : Fin n, (U₁ᵀ * A * U₁) 0 j.succ = 0 := by
      intro j
      rw [hU₁_entry]
      have hj : (bK j : EuclideanSpace ℂ (Fin (n + 1))) ∈ K := (bK j).2
      have horth : inner ℂ v₀ (bK j : EuclideanSpace ℂ (Fin (n + 1))) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hj
      exact symBilin_eq_zero_of_isMaxOn_sphere hA hv₀_norm hmax horth
    have hcol0 : ∀ i : Fin n, (U₁ᵀ * A * U₁) i.succ 0 = 0 := by
      intro i
      rw [hU₁_entry, symBilin_comm hA, ← hU₁_entry]
      exact hrow0 i
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U₁ᵀ * A * U₁
    let A' : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => M i.succ j.succ)
    have hA' : A'ᵀ = A' := by
      ext i j
      simp only [Matrix.transpose_apply, A', Matrix.of_apply, M]
      have hM : Mᵀ = M := by
        simp [M, Matrix.mul_assoc, Matrix.transpose_mul, hA]
      exact congrFun (congrFun hM i.succ) j.succ
    obtain ⟨U₂, hU₂_unit, hU₂_diag⟩ := exists_unitary_congruence_diagonal A' hA'
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases
          (Fin.cases (1 : ℂ) (fun _ => 0) j)
          (fun i' => Fin.cases (0 : ℂ) (fun j' => U₂ i' j') j)
          i
    have hV_unit : Vᴴ * V = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [V]
      · simp [V, (Fin.succ_ne_zero j').symm]
      · simp [V, Fin.succ_ne_zero i']
      · have h := congrFun (congrFun hU₂_unit i') j'
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simpa [V, Matrix.conjTranspose_apply] using h
    refine ⟨U₁ * V, ?_, ?_⟩
    · calc
        (U₁ * V)ᴴ * (U₁ * V) = Vᴴ * (U₁ᴴ * U₁) * V := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hU₁_unitary, Matrix.mul_one, hV_unit]
    · intro i j
      have hrew : (U₁ * V)ᵀ * A * (U₁ * V) = Vᵀ * M * V := by
        simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hrew]
      have hMV : ∀ r c : Fin (n + 1),
          (Vᵀ * M * V) r c = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), V a r * M a b * V b c := by
        intro r c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hMV]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij; exact (hij rfl).elim
      · intro _
        rw [Fin.sum_univ_succ]
        have h1 : ∑ b : Fin (n + 1), V 0 0 * M 0 b * V b j'.succ = 0 := by
          rw [Fin.sum_univ_succ]
          have h0 : V 0 0 * M 0 0 * V 0 j'.succ = 0 := by simp [V]
          rw [h0, zero_add]
          refine Finset.sum_eq_zero fun b' _ => ?_
          have hm : M 0 b'.succ = 0 := hrow0 b'
          simp [hm]
        have h2 : ∀ a' : Fin n, ∑ b : Fin (n + 1), V a'.succ 0 * M a'.succ b * V b j'.succ = 0 := by
          intro a'
          simp [V]
        simp [h1, h2]
      · intro _
        rw [Fin.sum_univ_succ]
        have h1 : ∑ b : Fin (n + 1), V 0 i'.succ * M 0 b * V b 0 = 0 := by
          simp [V]
        have h2 : ∀ a' : Fin n, ∑ b : Fin (n + 1), V a'.succ i'.succ * M a'.succ b * V b 0 = 0 := by
          intro a'
          rw [Fin.sum_univ_succ]
          have h0 : M a'.succ 0 = 0 := hcol0 a'
          simp [V, h0]
        simp [h1, h2]
      · intro hij
        have hij' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        have hsub : (U₂ᵀ * A' * U₂) i' j' = 0 := hU₂_diag i' j' hij'
        rw [Fin.sum_univ_succ]
        have h0 : ∑ b : Fin (n + 1), V 0 i'.succ * M 0 b * V b j'.succ = 0 := by
          simp [V]
        rw [h0, zero_add]
        have hsum : ∑ a' : Fin n, ∑ b : Fin (n + 1),
            V a'.succ i'.succ * M a'.succ b * V b j'.succ = (U₂ᵀ * A' * U₂) i' j' := by
          simp only [Fin.sum_univ_succ, V, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply,
            mul_zero, zero_add]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, A', Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hsum, hsub]

/-! ## Section 7.1: Jordan Triple Product and General Hyperplane Obstruction -/

private lemma matUnit_apply {g : ℕ} (i j r c : Fin g) :
    matUnit i j r c = if r = i ∧ c = j then 1 else 0 := rfl

private lemma symmUnit_ne_apply {g : ℕ} {i j : Fin g} (hij : i ≠ j) (r c : Fin g) :
    symmUnit i j r c =
      (if r = i ∧ c = j then (1 : ℂ) else 0) + (if r = j ∧ c = i then 1 else 0) := by
  simp [symmUnit, hij, matUnit_apply]

private lemma symmUnit_isComplexSymm {g : ℕ} (i j : Fin g) : IsComplexSymm (symmUnit i j) := by
  unfold IsComplexSymm
  ext r c
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.transpose_apply, symmUnit, ↓reduceIte, matUnit_apply]
    exact if_congr and_comm rfl rfl
  · rw [Matrix.transpose_apply, symmUnit_ne_apply hij, symmUnit_ne_apply hij, add_comm]
    congr 1 <;> exact if_congr and_comm rfl rfl

private lemma symmUnit_conj {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    (symmUnit i j).map star = symmUnit i j := by
  ext r c
  rw [Matrix.map_apply, symmUnit_ne_apply hij]
  split_ifs <;> simp

private lemma jordanTriple_symmUnits {g : ℕ} {i j k : Fin g}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    jordanTriple (symmUnit i j) (symmUnit j k) (symmUnit k i) = (2 : ℂ) • matUnit i i := by
  have hki : k ≠ i := hik.symm
  unfold jordanTriple
  rw [symmUnit_conj hjk]
  ext r c
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    symmUnit_ne_apply hij, symmUnit_ne_apply hjk, symmUnit_ne_apply hki,
    matUnit_apply, Finset.sum_mul]
  have hterm1 : ∑ a : Fin g, ∑ b : Fin g,
      ((if r = i ∧ b = j then (1 : ℂ) else 0) + (if r = j ∧ b = i then 1 else 0)) *
      ((if b = j ∧ a = k then 1 else 0) + (if b = k ∧ a = j then 1 else 0)) *
      ((if a = k ∧ c = i then 1 else 0) + (if a = i ∧ c = k then 1 else 0)) =
      if r = i ∧ c = i then 1 else 0 := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · by_cases hr : r = i
        · subst hr
          by_cases hc : c = r
          · subst hc; simp [hij.symm, hjk, hki]
          · simp [hc, hij.symm, hjk, hki]
        · by_cases hc : c = i
          · subst hc; simp [hr, hij.symm, hjk, hki]
          · simp [hr, hc, hjk, hki]
      · intro b _ hbj
        simp [hbj, hjk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ hak
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases haj : a = j
      · subst haj
        by_cases hbk : b = k
        · subst hbk; simp [hki, hjk, hjk.symm, hij.symm]
        · simp [hbk, hjk]
      · simp [hak, haj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hterm2 : ∑ a : Fin g, ∑ b : Fin g,
      ((if r = k ∧ b = i then (1 : ℂ) else 0) + (if r = i ∧ b = k then 1 else 0)) *
      ((if b = j ∧ a = k then 1 else 0) + (if b = k ∧ a = j then 1 else 0)) *
      ((if a = i ∧ c = j then 1 else 0) + (if a = j ∧ c = i then 1 else 0)) =
      if r = i ∧ c = i then 1 else 0 := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · by_cases hr : r = i
        · subst hr
          by_cases hc : c = r
          · subst hc; simp [hij, hjk, hki.symm]
          · simp [hc, hij.symm, hjk, hki.symm]
        · by_cases hc : c = i
          · subst hc; simp [hr, hij, hjk, hki]
          · simp [hr, hc, hjk, hki]
      · intro b _ hbk
        simp [hbk, hjk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ haj
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hak : a = k
      · subst hak
        by_cases hbj : b = j
        · subst hbj; simp [hki, hjk, hjk.symm, hij.symm]
        · simp [hbj, hjk.symm]
      · simp [haj, hak]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hterm1, hterm2]
  split_ifs <;> ring

private lemma unitary_congruence_triple {g : ℕ} {U X Y Z : Matrix (Fin g) (Fin g) ℂ}
    (hU : Uᴴ * U = 1) :
    (Uᵀ * X * U) * (Uᵀ * Y * U).map star * (Uᵀ * Z * U) =
      Uᵀ * (X * Y.map star * Z) * U := by
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUbarUt : U.map star * Uᵀ = 1 := by
    have ht := congrArg Matrix.transpose hU
    rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
    have hconj_t : (Uᴴ)ᵀ = U.map star := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj_t] at ht
    exact mul_eq_one_comm.mp ht
  have hmap_mul : ∀ A B : Matrix (Fin g) (Fin g) ℂ,
      (A * B).map star = A.map star * B.map star := by
    intro A B
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hconjUt : (Uᵀ).map star = Uᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  calc
    (Uᵀ * X * U) * (Uᵀ * Y * U).map star * (Uᵀ * Z * U)
        = (Uᵀ * X * U) * ((Uᵀ).map star * Y.map star * U.map star) * (Uᵀ * Z * U) := by
          rw [hmap_mul, hmap_mul]
    _ = Uᵀ * X * (U * Uᴴ) * Y.map star * (U.map star * Uᵀ) * Z * U := by
          rw [hconjUt]; simp [Matrix.mul_assoc]
    _ = Uᵀ * (X * Y.map star * Z) * U := by
          rw [hUUh, hUbarUt]; simp [Matrix.mul_assoc]

/-- Proof of Section 7.1 (Jordan triple-product codimension-2 matrix lemma with full Takagi
unitary-congruence diagonalization for EVERY nonzero complex symmetric matrix `A`). -/
theorem sec_7_1_jordan_triple_no_hyperplane_proof (g : ℕ) (hg : 3 ≤ g) :
    (∀ i j k : Fin g, i ≠ j → j ≠ k → i ≠ k →
      jordanTriple (symmUnit i j) (symmUnit j k) (symmUnit k i) = (2 : ℂ) • matUnit i i) ∧
    (∀ A : Matrix (Fin g) (Fin g) ℂ, IsComplexSymm A → A ≠ 0 →
      ¬ (∀ X Y Z : Matrix (Fin g) (Fin g) ℂ,
          IsComplexSymm X → IsComplexSymm Y → IsComplexSymm Z →
          (A * X).trace = 0 → (A * Y).trace = 0 → (A * Z).trace = 0 →
          (A * jordanTriple X Y Z).trace = 0)) := by
  refine ⟨fun i j k hij hjk hik => jordanTriple_symmUnits hij hjk hik, ?_⟩
  intro A hAsym hAne hclosed
  obtain ⟨U, hUunit, hDoff⟩ := exists_unitary_congruence_diagonal A hAsym
  let D : Matrix (Fin g) (Fin g) ℂ := Uᵀ * A * U
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hUunit
  have hUbarUt : U.map star * Uᵀ = 1 := by
    have ht := congrArg Matrix.transpose hUunit
    rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
    have hconj_t : (Uᴴ)ᵀ = U.map star := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj_t] at ht
    exact mul_eq_one_comm.mp ht
  have hUtUbar : Uᵀ * U.map star = 1 := mul_eq_one_comm.mp hUbarUt
  have hA_eq : A = U.map star * D * Uᴴ := by
    symm
    calc
      U.map star * D * Uᴴ = (U.map star * Uᵀ) * A * (U * Uᴴ) := by
        simp [D, Matrix.mul_assoc]
      _ = A := by rw [hUbarUt, hUUh]; simp
  have htr_map : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      (A * (U * X * Uᵀ)).trace = (D * X).trace := by
    intro X
    calc
      (A * (U * X * Uᵀ)).trace
          = (U.map star * D * (Uᴴ * U) * X * Uᵀ).trace := by
            rw [hA_eq]; simp [Matrix.mul_assoc]
      _ = (U.map star * (D * X * Uᵀ)).trace := by
            rw [hUunit]; simp [Matrix.mul_assoc]
      _ = ((D * X * Uᵀ) * U.map star).trace := Matrix.trace_mul_comm _ _
      _ = (D * X * (Uᵀ * U.map star)).trace := by simp [Matrix.mul_assoc]
      _ = (D * X).trace := by rw [hUtUbar, Matrix.mul_one]
  have hUt_unit : (Uᵀ)ᴴ * Uᵀ = 1 := by
    have : (Uᵀ)ᴴ = U.map star := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [this]
    exact hUbarUt
  have hDclosed : ∀ X Y Z : Matrix (Fin g) (Fin g) ℂ,
      IsComplexSymm X → IsComplexSymm Y → IsComplexSymm Z →
      (D * X).trace = 0 → (D * Y).trace = 0 → (D * Z).trace = 0 →
      (D * jordanTriple X Y Z).trace = 0 := by
    intro X Y Z hX hY hZ hDX hDY hDZ
    let X' := U * X * Uᵀ
    let Y' := U * Y * Uᵀ
    let Z' := U * Z * Uᵀ
    have hX' : IsComplexSymm X' := by
      unfold IsComplexSymm at hX ⊢; simp [X', Matrix.transpose_mul, Matrix.mul_assoc, hX]
    have hY' : IsComplexSymm Y' := by
      unfold IsComplexSymm at hY ⊢; simp [Y', Matrix.transpose_mul, Matrix.mul_assoc, hY]
    have hZ' : IsComplexSymm Z' := by
      unfold IsComplexSymm at hZ ⊢; simp [Z', Matrix.transpose_mul, Matrix.mul_assoc, hZ]
    have h1 := hclosed X' Y' Z' hX' hY' hZ'
      (by rw [htr_map]; exact hDX)
      (by rw [htr_map]; exact hDY)
      (by rw [htr_map]; exact hDZ)
    have htr1 : X' * Y'.map star * Z' = U * (X * Y.map star * Z) * Uᵀ := by
      have := unitary_congruence_triple (U := Uᵀ) (X := X) (Y := Y) (Z := Z) hUt_unit
      simpa [X', Y', Z'] using this
    have htr2 : Z' * Y'.map star * X' = U * (Z * Y.map star * X) * Uᵀ := by
      have := unitary_congruence_triple (U := Uᵀ) (X := Z) (Y := Y) (Z := X) hUt_unit
      simpa [X', Y', Z'] using this
    unfold jordanTriple at h1 ⊢
    rw [htr1, htr2] at h1
    have hsum : U * (X * Y.map star * Z) * Uᵀ + U * (Z * Y.map star * X) * Uᵀ =
        U * (X * Y.map star * Z + Z * Y.map star * X) * Uᵀ := by
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [hsum, htr_map] at h1
    exact h1
  have hD_symUnit : ∀ i j : Fin g, i ≠ j → (D * symmUnit i j).trace = 0 := by
    intro i j hij
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, symmUnit_ne_apply hij]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hrs : r = s
    · subst hrs
      have h1 : ¬ (r = i ∧ r = j) := fun ⟨hri, hrj⟩ => hij (hri.symm.trans hrj)
      have h2 : ¬ (r = j ∧ r = i) := fun ⟨hrj, hri⟩ => hij (hri.symm.trans hrj)
      simp [h1, h2]
    · have hDrs : D r s = 0 := hDoff r s hrs
      rw [hDrs, zero_mul]
  have hD_diag : ∀ i : Fin g, D i i = 0 := by
    intro i
    have hex_j : ∃ j : Fin g, j ≠ i := by
      have : 1 < Fintype.card (Fin g) := by simp; omega
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
      by_cases hai : a = i
      · exact ⟨b, fun h => hab (hai.trans h.symm)⟩
      · exact ⟨a, hai⟩
    obtain ⟨j, hji⟩ := hex_j
    have hex_k : ∃ k : Fin g, k ≠ i ∧ k ≠ j := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin g)) ⊆ {i, j} := by
        intro x _
        by_cases hxi : x = i
        · simp [hxi]
        · simp [hall x hxi]
      have hle := Finset.card_le_card hsub
      have hle2 : ({i, j} : Finset (Fin g)).card ≤ 2 := Finset.card_le_two
      have : g ≤ 2 := by simpa using le_trans hle hle2
      omega
    obtain ⟨k, hki, hkj⟩ := hex_k
    have hres := hDclosed (symmUnit i j) (symmUnit j k) (symmUnit k i)
      (symmUnit_isComplexSymm i j) (symmUnit_isComplexSymm j k) (symmUnit_isComplexSymm k i)
      (hD_symUnit i j hji.symm) (hD_symUnit j k hkj.symm) (hD_symUnit k i hki)
    rw [jordanTriple_symmUnits hji.symm hkj.symm hki.symm] at hres
    have htr_unit : (D * ((2 : ℂ) • matUnit i i)).trace = 2 * D i i := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [Matrix.trace, Finset.sum_eq_single i]
      · simp [Matrix.diag_apply, Matrix.mul_apply, matUnit_apply]
      · intro r _ hri
        simp only [Matrix.diag_apply, Matrix.mul_apply, matUnit_apply]
        refine Finset.sum_eq_zero fun s _ => ?_
        simp [hri]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [htr_unit] at hres
    exact (mul_eq_zero.mp hres).resolve_left (by norm_num)
  have hD0 : D = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hD_diag i
    · exact hDoff i j hij
  apply hAne
  rw [hA_eq, hD0]
  simp

/-- Proof of Section 7.1 (concrete blowup numerical table). -/
theorem sec_7_1_blowup_table_concrete_proof :
    blowupDelta .S = 14 ∧ blowupBaseDefect .S = 14 ∧
    blowupDelta .W' = 13 ∧ blowupBaseDefect .W' = 13 ∧
    blowupDelta .E = 14 ∧ blowupBaseDefect .E = 13 ∧
    blowupDelta .W' < blowupDelta .S ∧
    blowupDelta .E = blowupDelta .S ∧
    blowupBaseDefect .E < blowupBaseDefect .S := by
  decide

/-! ## Shared Helpers for Section 7.1, Section 7.2, and Corollary 7.3 -/

/-- Local codimension inequality from `PeriodMapSystem` (reduced germ + analytic dimension bound). -/
private lemma strictSpecial_e_le {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) {Z U : B.Subvar}
    (hZ : P.IsStrictSpecial Z) (hZU : B.le Z U) :
    V.e Z ≤ V.e U := by
  have hgerm : P.flagOrbitGerm Z = P.subvarGerm Z :=
    P.germLe_antisymm (P.orbitGerm_le_subvar hZ) (P.subvar_le_orbitGerm Z)
  have hdim := P.analytic_branch_dim_bound hZU hgerm
  have hcod := P.orbitCodim_eq hZU
  unfold DefectSystem.e
  omega

/-- Derived reverse maximality from Lemma 6.2: any strict enlargement of a strict special
subvariety strictly increases `d`. -/
private lemma strictSpecial_d_lt {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) {Z U : B.Subvar}
    (hZ : P.IsStrictSpecial Z) (hZU : B.strictLt Z U) :
    V.d Z < V.d U := by
  have he := strictSpecial_e_le P hZ hZU.1
  have hdim := B.dim_lt_of_strict hZU.1 hZU.2
  unfold DefectSystem.e at he
  omega

/-- General maximal-dimension enlargement inside `B.Subvar`: given any property `Q` on
subvarieties holding at `Z₀`, there exists `W` with `Z₀ ⊆ W` and `Q W` such that NO strict
enlargement `U ⊋ W` satisfies `Q U`. -/
private lemma exists_max_enlargement (B : SubvarietySpace)
    (Q : B.Subvar → Prop) (Z₀ : B.Subvar) (hZ₀ : Q Z₀) :
    ∃ W, B.le Z₀ W ∧ Q W ∧ ∀ U, B.strictLt W U → ¬ Q U := by
  have hstep : ∀ k : ℕ, ∀ Z : B.Subvar, B.ambientDim - B.dim Z ≤ k → Q Z →
      ∃ W, B.le Z W ∧ Q W ∧ ∀ U, B.strictLt W U → ¬ Q U := by
    intro k
    induction k with
    | zero =>
      intro Z hk hQZ
      refine ⟨Z, B.le_refl Z, hQZ, ?_⟩
      intro U hZU _
      have hlt := B.dim_lt_of_strict hZU.1 hZU.2
      have hle := B.dim_le_ambient U
      omega
    | succ k ih =>
      intro Z hk hQZ
      by_cases hex : ∃ U, B.strictLt Z U ∧ Q U
      · obtain ⟨U, hZU, hQU⟩ := hex
        have hlt := B.dim_lt_of_strict hZU.1 hZU.2
        have hle := B.dim_le_ambient U
        obtain ⟨W, hUW, hQW, hmax⟩ := ih U (by omega) hQU
        exact ⟨W, B.le_trans hZU.1 hUW, hQW, hmax⟩
      · push Not at hex
        exact ⟨Z, B.le_refl Z, hQZ, hex⟩
  exact hstep (B.ambientDim - B.dim Z₀) Z₀ le_rfl hZ₀

/-- Given a subvariety `W` with strictly dropped generic group `d(W) < d(S)`, maximizing
dimension among enlargements with the same `d` yields a strict special subvariety `W* ⊇ W`. -/
private lemma exists_strictSpecial_of_d_lt {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (W : B.Subvar) (hd : V.d W < V.d B.topSubvar) :
    ∃ Wstar, B.le W Wstar ∧ P.IsStrictSpecial Wstar := by
  obtain ⟨Wstar, hWW, hdEq, hmax⟩ :=
    exists_max_enlargement B (fun U => V.d U = V.d W) W rfl
  have hne : Wstar ≠ B.topSubvar := by
    intro htop
    rw [htop] at hdEq
    omega
  have hsp : P.IsStrictSpecial Wstar := by
    by_contra hnot
    obtain ⟨U, hlt, hdU⟩ := P.not_strictSpecial_imp hne hnot
    exact hmax U hlt (hdU.trans hdEq)
  exact ⟨Wstar, hWW, hsp⟩

/-! ## Section 7.1: Theorem 7.1 (Blowup Counterexample) -/

/-- Proof of Theorem 7.1: derives `IsStrictSpecial Z ↔ Z = W' ∨ Z = E` from the group-drop
strata and Lemma 6.2, establishes typicality of `E` and atypicality of `W'`, witnesses
nonemptiness of the typical Hodge locus at `xE`, and proves failure of Zariski density. -/
theorem theorem_7_1_blowup_counterexample_proof (G : BlowupGeometricInputs)
    (T : DensityTopologyData G.B G.V G.P)
    (xE : T.Point) (hxE : T.memSubvar xE G.E) :
    (∀ Z, ¬ G.B.inInput (G.P.closedInput G.P.singPreimage) Z) ∧
    (∀ Z, G.P.IsStrictSpecial Z ↔ Z = G.W' ∨ Z = G.E) ∧
    G.P.IsTypical G.P.singPreimage G.E ∧
    G.P.IsAtypical G.P.singPreimage G.W' ∧
    (∀ Z, G.P.IsTypical G.P.singPreimage Z ↔ Z = G.E) ∧
    (∃ x, T.InTypicalHodgeLocus G.P.singPreimage x) ∧
    (¬ T.IsZariskiDense T.InFullHodgeLocus) ∧
    G.V.e G.E < G.V.e G.B.topSubvar := by
  -- Step 1: Derive `IsStrictSpecial Z ↔ Z = W' ∨ Z = E` from `drop_strata`, `not_strictSpecial_imp`,
  -- and Lemma 6.2 (`strictSpecial_d_lt`)
  have hW'_sp : G.P.IsStrictSpecial G.W' := by
    by_contra hnot
    obtain ⟨U, hlt, hd⟩ := G.P.not_strictSpecial_imp G.W'_ne_S hnot
    have hUS : U = G.B.topSubvar := G.W'_maximal_proper U hlt
    rw [hUS, G.d_S, G.d_W'] at hd
    omega
  have hE_sp : G.P.IsStrictSpecial G.E := by
    by_contra hnot
    obtain ⟨U, hlt, hd⟩ := G.P.not_strictSpecial_imp G.E_ne_S hnot
    have hUS : U = G.B.topSubvar := G.E_maximal_proper U hlt
    rw [hUS, G.d_S, G.d_E] at hd
    omega
  have hsp_iff : ∀ Z, G.P.IsStrictSpecial Z ↔ Z = G.W' ∨ Z = G.E := by
    intro Z
    constructor
    · intro hZ
      have hZneS : Z ≠ G.B.topSubvar := G.P.strictSpecial_ne_top hZ
      rcases G.drop_strata Z hZneS with ⟨hsub, hd14⟩ | hd16
      · rcases hsub with hZW' | hZE
        · by_cases hEq : Z = G.W'
          · exact Or.inl hEq
          · exfalso
            have hlt := strictSpecial_d_lt G.P hZ ⟨hZW', hEq⟩
            rw [hd14, G.d_W'] at hlt
            omega
        · by_cases hEq : Z = G.E
          · exact Or.inr hEq
          · exfalso
            have hlt := strictSpecial_d_lt G.P hZ ⟨hZE, hEq⟩
            rw [hd14, G.d_E] at hlt
            omega
      · exfalso
        have hlt := strictSpecial_d_lt G.P hZ ⟨G.B.le_top Z, hZneS⟩
        rw [hd16, G.d_S] at hlt
        omega
    · rintro (rfl | rfl)
      · exact hW'_sp
      · exact hE_sp
  -- Step 2: Compute defects δ and e on S, W', E
  have hdelta_S : G.P.delta G.B.topSubvar = 14 := by
    unfold PeriodMapSystem.delta; rw [G.d_S, G.r_S]; norm_num
  have hdelta_W' : G.P.delta G.W' = 13 := by
    unfold PeriodMapSystem.delta; rw [G.d_W', G.r_W']; norm_num
  have hdelta_E : G.P.delta G.E = 14 := by
    unfold PeriodMapSystem.delta; rw [G.d_E, G.r_E]; norm_num
  have hE_typ : G.P.IsTypical G.P.singPreimage G.E :=
    ⟨hE_sp, by rw [hdelta_S, hdelta_E], G.smoothPeriodImage G.E⟩
  have hW'_atyp : G.P.IsAtypical G.P.singPreimage G.W' :=
    ⟨hW'_sp, Or.inl (by rw [hdelta_W', hdelta_S]; norm_num)⟩
  have htyp_iff : ∀ Z, G.P.IsTypical G.P.singPreimage Z ↔ Z = G.E := by
    intro Z
    constructor
    · intro ⟨hZsp, hZdelta, _⟩
      rcases (hsp_iff Z).mp hZsp with rfl | rfl
      · rw [hdelta_S, hdelta_W'] at hZdelta
        omega
      · rfl
    · rintro rfl; exact hE_typ
  have htyp_nonempty : ∃ x, T.InTypicalHodgeLocus G.P.singPreimage x :=
    ⟨xE, G.E, hE_typ, hxE⟩
  -- Step 3: Failure of Zariski density (the full Hodge locus lies in W' ∪ E)
  have hnot_dense : ¬ T.IsZariskiDense T.InFullHodgeLocus := by
    intro hdense
    classical
    let F : Finset G.B.Subvar := {G.W', G.E}
    have hF_prop : ∀ Z ∈ F, Z ≠ G.B.topSubvar := by
      intro Z hZ
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl
      · exact G.W'_ne_S
      · exact G.E_ne_S
    obtain ⟨A, hA⟩ := T.finite_proper_union_closed F hF_prop
    obtain ⟨x, ⟨Z, hZsp, hxZ⟩, hxNotA⟩ := hdense A
    have hZF : Z ∈ F := by
      rcases (hsp_iff Z).mp hZsp with rfl | rfl <;> simp [F]
    exact hxNotA (hA Z hZF x hxZ)
  have he_lt : G.V.e G.E < G.V.e G.B.topSubvar := by
    unfold DefectSystem.e
    rw [G.d_E, G.dim_E, G.d_S, G.dim_S]
    norm_num
  exact ⟨G.smoothPeriodImage, hsp_iff, hE_typ, hW'_atyp, htyp_iff, htyp_nonempty, hnot_dense, he_lt⟩

/-- Local self-contained proof of finite atypical cover (Theorem 6.3(c) deduction) for use in
Section 7 without importing `AtypicalFiniteness.lean`. -/
private lemma exists_finite_atypical_cover_local {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite) :
    ∃ F : Finset B.Subvar,
      (∀ W ∈ F, W ≠ B.topSubvar) ∧
      (∀ Z, P.IsAtypical SingLoc Z → ∃ W ∈ F, B.le Z W) := by
  classical
  have hnum_cover : ∀ Z, P.IsNumericallyAtypical Z →
      ∃ W ∈ hfinTop.toFinset, W ≠ B.topSubvar ∧ B.le Z W := by
    intro Z hZ
    obtain ⟨W, hZW, hWle, hWmax⟩ :=
      exists_max_enlargement B (fun U => P.delta U ≤ P.delta Z) Z le_rfl
    have hWneS : W ≠ B.topSubvar := by
      intro htop
      rw [htop] at hWle
      linarith [hZ.2]
    have hWdeltaOpt : P.IsDeltaOptimum B.topInput W := by
      refine ⟨B.inInput_top W, ?_⟩
      intro U _ hWU
      by_contra hnot
      push Not at hnot
      exact hWmax U hWU (le_trans hnot hWle)
    have hWeOpt : V.IsEOptimum B.topInput W := by
      refine ⟨B.inInput_top W, ?_⟩
      intro U hU hWU
      obtain ⟨W₀, hW₀in, hWW₀, hW₀U, hrW₀, hdW₀, hfib⟩ :=
        P.period_fiber_component (B.inInput_top W) hU hWU
      have hW₀eq : W₀ = W := by
        by_contra hne
        have hlt := hWdeltaOpt.2 W₀ hW₀in ⟨hWW₀, fun h => hne h.symm⟩
        unfold PeriodMapSystem.delta at hlt
        omega
      have hfib' := hfib hW₀eq
      have hlt := hWdeltaOpt.2 U hU hWU
      unfold PeriodMapSystem.delta at hlt
      unfold DefectSystem.e
      linarith
    exact ⟨W, hfinTop.mem_toFinset.mpr hWeOpt, hWneS, hZW⟩
  have hsing_cover : ∀ Z, P.IsStrictSpecial Z → B.inInput (P.closedInput SingLoc) Z →
      ∃ W ∈ hfinSing.toFinset, W ≠ B.topSubvar ∧ B.le Z W := by
    intro Z hZsp hZin
    obtain ⟨W, hZW, ⟨hWsp, hWin⟩, hWmax⟩ :=
      exists_max_enlargement B
        (fun U => P.IsStrictSpecial U ∧ B.inInput (P.closedInput SingLoc) U) Z ⟨hZsp, hZin⟩
    have hWeOpt : V.IsEOptimum (P.closedInput SingLoc) W := by
      refine ⟨hWin, ?_⟩
      intro Y hYin hWY
      have hYnotSp : ¬ P.IsStrictSpecial Y := fun hYsp => hWmax Y hWY ⟨hYsp, hYin⟩
      have hYneS : Y ≠ B.topSubvar := P.closedInput_ne_top SingLoc Y hYin
      obtain ⟨U, hYU, hdU⟩ := P.not_strictSpecial_imp hYneS hYnotSp
      have hWU : B.le W U := B.le_trans hWY.1 hYU.1
      have heWU : V.e W ≤ V.e U := strictSpecial_e_le P hWsp hWU
      have hdimYU : B.dim Y < B.dim U := B.dim_lt_of_strict hYU.1 hYU.2
      unfold DefectSystem.e at heWU ⊢
      omega
    exact ⟨W, hfinSing.mem_toFinset.mpr hWeOpt, P.strictSpecial_ne_top hWsp, hZW⟩
  let Ftop := hfinTop.toFinset.filter (fun W => W ≠ B.topSubvar)
  let Fsing := hfinSing.toFinset.filter (fun W => W ≠ B.topSubvar)
  refine ⟨Ftop ∪ Fsing, ?_, ?_⟩
  · intro W hW
    simp only [Ftop, Fsing, Finset.mem_union, Finset.mem_filter] at hW
    rcases hW with ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact hne
  · intro Z ⟨hZsp, hZatyp⟩
    rcases hZatyp with hnum | hsing
    · obtain ⟨W, hWmem, hWne, hZW⟩ := hnum_cover Z ⟨hZsp, hnum⟩
      exact ⟨W, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWmem, hWne⟩), hZW⟩
    · obtain ⟨W, hWmem, hWne, hZW⟩ := hsing_cover Z hZsp hsing
      exact ⟨W, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hWmem, hWne⟩), hZW⟩

/-! ## Section 7.2: Theorem 7.2 (Base-Codimension Density Criterion) -/

/-- Proof of Theorem 7.2(b): local sufficiency `(3) ⇒ (1)` without arithmetic comparison
or finiteness hypotheses (on a shrunk local neighborhood `N`). -/
theorem theorem_7_2_local_sufficiency_no_arith_proof {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T)
    (hZ : ∃ Z, P.IsStrictSpecial Z ∧ V.e Z = V.e B.topSubvar) :
    T.IsZariskiDense T.InFullHodgeLocus := by
  rcases hZ with ⟨Z, hZsp, hZe⟩
  intro A
  obtain ⟨N, badImg, sol, hAvoid, hDrop⟩ := L.incidence_of_eq_defect Z hZsp hZe A
  obtain ⟨g, hRat, hgN, hNotBad⟩ := L.rational_in_nbhd_avoiding N badImg
  obtain ⟨W, hWd, hmemW⟩ := hDrop g hgN hRat
  obtain ⟨Wstar, hWW, hWstar_sp⟩ := exists_strictSpecial_of_d_lt P W hWd
  exact ⟨sol g hgN, ⟨Wstar, hWstar_sp, T.memSubvar_mono hWW hmemW⟩, hAvoid g hgN hNotBad⟩

/-- Proof of Theorem 7.2(a): full equivalence `(1) ⇔ (2) ⇔ (3)`. -/
theorem theorem_7_2_typical_density_equiv_proof {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite) :
    (T.IsZariskiDense T.InFullHodgeLocus ↔ T.IsZariskiDense (T.InTypicalHodgeLocus SingLoc)) ∧
    (T.IsZariskiDense T.InFullHodgeLocus ↔
      ∃ Z, P.IsStrictSpecial Z ∧ V.e Z = V.e B.topSubvar) := by
  have h12 : T.IsZariskiDense T.InFullHodgeLocus ↔
      T.IsZariskiDense (T.InTypicalHodgeLocus SingLoc) := by
    constructor
    · intro hfull A
      obtain ⟨F, hFprop, hFcov⟩ := exists_finite_atypical_cover_local P SingLoc hfinTop hfinSing
      obtain ⟨A_atyp, hA_atyp⟩ := T.finite_proper_union_closed F hFprop
      obtain ⟨x, ⟨Z, hZsp, hxZ⟩, hxNotU⟩ := hfull (T.union_properClosed A A_atyp)
      rw [T.memClosed_union] at hxNotU
      push Not at hxNotU
      have hZnotAtyp : ¬ P.IsAtypical SingLoc Z := by
        intro hAtyp
        obtain ⟨W, hWF, hZW⟩ := hFcov Z hAtyp
        exact hxNotU.2 (hA_atyp W hWF x (T.memSubvar_mono hZW hxZ))
      have hZtyp : P.IsTypical SingLoc Z := by
        refine ⟨hZsp, ?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          exact hZnotAtyp ⟨hZsp, Or.inl hlt⟩
        · intro hsing
          exact hZnotAtyp ⟨hZsp, Or.inr hsing⟩
      exact ⟨x, ⟨Z, hZtyp, hxZ⟩, hxNotU.1⟩
    · intro htyp A
      obtain ⟨x, ⟨Z, hZtyp, hxZ⟩, hxNotA⟩ := htyp A
      exact ⟨x, ⟨Z, hZtyp.1, hxZ⟩, hxNotA⟩
  have h13 : T.IsZariskiDense T.InFullHodgeLocus ↔
      ∃ Z, P.IsStrictSpecial Z ∧ V.e Z = V.e B.topSubvar := by
    constructor
    · intro hfull
      by_contra hnone
      push Not at hnone
      classical
      let F := hfinTop.toFinset.filter (fun W => W ≠ B.topSubvar)
      have hFprop : ∀ W ∈ F, W ≠ B.topSubvar := fun W hW => (Finset.mem_filter.mp hW).2
      obtain ⟨A, hA⟩ := T.finite_proper_union_closed F hFprop
      obtain ⟨x, ⟨Z, hZsp, hxZ⟩, hxNotA⟩ := hfull A
      have hZle : V.e Z ≤ V.e B.topSubvar := strictSpecial_e_le P hZsp (B.le_top Z)
      have hZlt : V.e Z < V.e B.topSubvar := lt_of_le_of_ne hZle (hnone Z hZsp)
      obtain ⟨W, hZW, hWle, hWmax⟩ :=
        exists_max_enlargement B (fun U => V.e U ≤ V.e Z) Z le_rfl
      have hWne : W ≠ B.topSubvar := by
        intro htop
        rw [htop] at hWle
        linarith
      have hWopt : V.IsEOptimum B.topInput W := by
        refine ⟨B.inInput_top W, ?_⟩
        intro U _ hWU
        by_contra hnot
        push Not at hnot
        exact hWmax U hWU (le_trans hnot hWle)
      have hWF : W ∈ F := Finset.mem_filter.mpr ⟨hfinTop.mem_toFinset.mpr hWopt, hWne⟩
      exact hxNotA (hA W hWF x (T.memSubvar_mono hZW hxZ))
    · exact theorem_7_2_local_sufficiency_no_arith_proof T L
  exact ⟨h12, h13⟩

/-- Proof of Theorem 7.2(c): complex-analytic density in the pure case. -/
theorem theorem_7_2_pure_analytic_density_proof {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (PA : PureAnalyticDensityData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite)
    (hZ : ∃ Z, P.IsStrictSpecial Z ∧ V.e Z = V.e B.topSubvar) :
    T.IsAnalyticDense T.InFullHodgeLocus ∧
    T.IsAnalyticDense (T.InTypicalHodgeLocus SingLoc) := by
  have hfull : T.IsAnalyticDense T.InFullHodgeLocus := by
    rcases hZ with ⟨Z, hZsp, hZe⟩
    intro U
    obtain ⟨O, sol, hInU, hDrop⟩ := PA.real_incidence_open Z hZsp hZe U
    obtain ⟨g, hRat, hgO⟩ := PA.rational_in_open O
    obtain ⟨W, hWd, hmemW⟩ := hDrop g hgO hRat
    obtain ⟨Wstar, hWW, hWstar_sp⟩ := exists_strictSpecial_of_d_lt P W hWd
    exact ⟨sol g hgO, ⟨Wstar, hWstar_sp, T.memSubvar_mono hWW hmemW⟩, hInU g hgO⟩
  have htyp : T.IsAnalyticDense (T.InTypicalHodgeLocus SingLoc) := by
    intro U
    obtain ⟨F, hFprop, hFcov⟩ := exists_finite_atypical_cover_local P SingLoc hfinTop hfinSing
    obtain ⟨A_atyp, hA_atyp⟩ := T.finite_proper_union_closed F hFprop
    obtain ⟨U', hU'⟩ := T.open_diff_closed_nonempty U A_atyp
    obtain ⟨x, ⟨Z, hZsp, hxZ⟩, hxU'⟩ := hfull U'
    obtain ⟨hxU, hxNotAtyp⟩ := hU' x hxU'
    have hZnotAtyp : ¬ P.IsAtypical SingLoc Z := by
      intro hAtyp
      obtain ⟨W, hWF, hZW⟩ := hFcov Z hAtyp
      exact hxNotAtyp (hA_atyp W hWF x (T.memSubvar_mono hZW hxZ))
    have hZtyp : P.IsTypical SingLoc Z := by
      refine ⟨hZsp, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hZnotAtyp ⟨hZsp, Or.inl hlt⟩
      · intro hsing
        exact hZnotAtyp ⟨hZsp, Or.inr hsing⟩
    exact ⟨x, ⟨Z, hZtyp, hxZ⟩, hxU⟩
  exact ⟨hfull, htyp⟩

/-! ## Section 7.2: Corollary 7.3 (Two Repaired Sufficient Conditions for Density) -/

/-- Proof of Corollary 7.3(a): equidimensional period fibers over the image. -/
theorem corollary_7_3_equidimensional_proof {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite)
    (Z : B.Subvar) (hTyp : P.IsTypical SingLoc Z)
    (hEquidim : (B.dim Z : ℤ) - (P.r Z : ℤ) ≤ (B.dim B.topSubvar : ℤ) - (P.r B.topSubvar : ℤ)) :
    V.e Z = V.e B.topSubvar ∧
    T.IsZariskiDense T.InFullHodgeLocus ∧
    T.IsZariskiDense (T.InTypicalHodgeLocus SingLoc) := by
  have he_le : V.e Z ≤ V.e B.topSubvar := strictSpecial_e_le P hTyp.1 (B.le_top Z)
  have he_ge : V.e B.topSubvar ≤ V.e Z := by
    have hdelta : P.delta B.topSubvar ≤ P.delta Z := hTyp.2.1
    unfold PeriodMapSystem.delta at hdelta
    unfold DefectSystem.e
    linarith
  have he_eq : V.e Z = V.e B.topSubvar := le_antisymm he_le he_ge
  have ⟨h12, h13⟩ := theorem_7_2_typical_density_equiv_proof T L SingLoc hfinTop hfinSing
  have hfull : T.IsZariskiDense T.InFullHodgeLocus := h13.mpr ⟨Z, hTyp.1, he_eq⟩
  exact ⟨he_eq, hfull, h12.mp hfull⟩

/-- Proof of Corollary 7.3(b): smooth period-image intersection component of expected dimension. -/
theorem corollary_7_3_image_intersection_component_proof {B : SubvarietySpace} {V : DefectSystem B}
    {P : PeriodMapSystem B V} (T : DensityTopologyData B V P)
    (L : LocalSliceSufficiencyData B V P T)
    (IS : ImageIntersectionSliceData B V P T) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite)
    (Z : B.Subvar) (hSp : P.IsStrictSpecial Z) (hComp : IS.IsExpectedImageComponent Z) :
    T.IsZariskiDense T.InFullHodgeLocus ∧
    T.IsZariskiDense (T.InTypicalHodgeLocus SingLoc) ∧
    (∃ W, P.IsStrictSpecial W ∧ V.e W = V.e B.topSubvar) := by
  have hfull : T.IsZariskiDense T.InFullHodgeLocus := by
    intro A
    obtain ⟨N, badImg, sol, hAvoid, hDrop⟩ := IS.image_incidence Z hSp hComp A
    obtain ⟨g, hRat, hgN, hNotBad⟩ := IS.rational_in_nbhd_avoiding N badImg
    obtain ⟨W, hWd, hmemW⟩ := hDrop g hgN hRat
    obtain ⟨Wstar, hWW, hWstar_sp⟩ := exists_strictSpecial_of_d_lt P W hWd
    exact ⟨sol g hgN, ⟨Wstar, hWstar_sp, T.memSubvar_mono hWW hmemW⟩, hAvoid g hgN hNotBad⟩
  have ⟨h12, h13⟩ := theorem_7_2_typical_density_equiv_proof T L SingLoc hfinTop hfinSing
  exact ⟨hfull, h12.mp hfull, h13.mp hfull⟩

end MixedHodgeZP
