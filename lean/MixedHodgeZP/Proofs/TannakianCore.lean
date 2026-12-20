-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import MixedHodgeZP.Defs.HodgeCore

/-!
# Proofs for Section 1.2: Tannakian Convention and Rank-2 Counterexample

Proves:
- `sec_1_2_tannakian_criterion_proof`: `D.P = D.M ↔ D.preservesWeight D.P` via Chevalley
  line preservation, weight-compensating `P`-lines, weight-zero fixation, and tensor
  cancellation.
- `sec_1_2_rank2_counterexample_proof`: for any real irrational `α`, explicit conjugation
  `conjDiagC α = !![1, -2α; 0, -1]`, irrational-annihilator separation showing any `ℚ`-subspace
  whose `ℂ`-span contains `conjDiagC α` contains both `diagGenQ` and `upperRootQ`, and an
  explicit `SL_2(ℚ)` Weyl matrix failing to preserve `W_{-2} = ℚ e_1`.
-/

@[expose] public section

namespace MixedHodgeZP

open Matrix

/-- Proof of Section 1.2 (Tannakian criterion): `P = M ↔ P preserves W_*`. -/
theorem sec_1_2_tannakian_criterion_proof (D : TannakianCriterionData) :
    D.P = D.M ↔ D.preservesWeight D.P := by
  constructor
  · intro hPM
    rw [hPM]
    exact D.M_preservesWeight
  · intro hW
    refine le_antisymm ?_ D.M_le_P
    rw [D.le_M_iff_preserves_chevalley D.P]
    obtain ⟨n, B, hn, hPB, hwt⟩ := D.weight_compensating_line hW D.chevalleyLine
    have hwt0 : D.lineWeight (D.tensorLine (D.powLine n D.chevalleyLine) B) = 0 := by
      rw [D.lineWeight_tensor, D.lineWeight_pow, hwt]
    have hPAB : D.preservesLine D.P (D.tensorLine (D.powLine n D.chevalleyLine) B) :=
      D.P_preserves_weight_zero _ hwt0
    have hPpow : D.preservesLine D.P (D.powLine n D.chevalleyLine) :=
      D.preserves_of_tensor D.P (D.powLine n D.chevalleyLine) B hPB hPAB
    exact D.preserves_of_pow D.P n D.chevalleyLine hn hPpow

/-- Helper: $\mathbb{C}$-linear extension of a $\mathbb{Q}$-linear functional on $M_2(\mathbb{Q})$. -/
private noncomputable def extendMatFunctional (φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun M :=
    ∑ i : Fin 2, ∑ j : Fin 2,
      M i j * (φ (Matrix.single i j (1 : ℚ)) : ℂ)
  map_add' M N := by
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private lemma extendMatFunctional_map (φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) :
    extendMatFunctional φ (A.map (algebraMap ℚ ℂ)) = (φ A : ℂ) := by
  have hA : A = ∑ i : Fin 2, ∑ j : Fin 2, A i j • Matrix.single i j (1 : ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.single]
  conv_rhs => rw [hA]
  simp only [extendMatFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.map_apply, eq_ratCast, map_sum, map_smul, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]

private lemma conjDiagC_eq (α : ℝ) :
    conjDiagC α = !![1, -2 * (α : ℂ); 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [conjDiagC, upperUnipC, upperUnipInvC, diagGenQ, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]; try ring)

private lemma conjDiagC_decomp (α : ℝ) :
    conjDiagC α =
      diagGenQ.map (algebraMap ℚ ℂ) + (-2 * (α : ℂ)) • upperRootQ.map (algebraMap ℚ ℂ) := by
  rw [conjDiagC_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagGenQ, upperRootQ]

/-- Proof of Section 1.2 (rank-2 Borel vs `SL_2` counterexample). -/
theorem sec_1_2_rank2_counterexample_proof (α : ℝ) (hα : Irrational α) :
    conjDiagC α = !![1, -2 * (α : ℂ); 0, -1] ∧
    (∀ L : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      InComplexSpan L (conjDiagC α) → diagGenQ ∈ L ∧ upperRootQ ∈ L) ∧
    (∃ g : Matrix.SpecialLinearGroup (Fin 2) ℚ, ¬ sl2PreservesWeightLine g) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℚ,
      (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 → sl2PreservesWeightLine g) := by
  refine ⟨conjDiagC_eq α, ?_, ?_, ?_⟩
  · intro L hmem
    have hvanish : ∀ φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ,
        (∀ X ∈ L, φ X = 0) → φ diagGenQ = 0 ∧ φ upperRootQ = 0 := by
      intro φ hφ
      rcases hmem with ⟨n, c, A, hAL, hEq⟩
      have hzero : extendMatFunctional φ (conjDiagC α) = 0 := by
        rw [hEq, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, extendMatFunctional_map, hφ (A i) (hAL i), Rat.cast_zero, smul_zero]
      rw [conjDiagC_decomp, map_add, map_smul,
        extendMatFunctional_map, extendMatFunctional_map] at hzero
      have hre : ((φ diagGenQ : ℚ) : ℝ) + (-2 * α) * ((φ upperRootQ : ℚ) : ℝ) = 0 := by
        have := congrArg Complex.re hzero
        simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ratCast_re, Complex.ratCast_im] using this
      have hE : φ upperRootQ = 0 := by
        by_contra hne
        have hne' : (2 * (φ upperRootQ : ℝ)) ≠ 0 :=
          mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hne)
        have hq : ((φ diagGenQ / (2 * φ upperRootQ) : ℚ) : ℝ) = α := by
          push_cast
          field_simp [hne']
          linarith
        exact hα ⟨φ diagGenQ / (2 * φ upperRootQ), hq⟩
      have hH : φ diagGenQ = 0 := by
        rw [hE, Rat.cast_zero, mul_zero, add_zero] at hre
        exact Rat.cast_injective (α := ℝ) (by simpa using hre)
      exact ⟨hH, hE⟩
    have mem_of_ker : ∀ v : Matrix (Fin 2) (Fin 2) ℚ,
        (∀ φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ, (∀ X ∈ L, φ X = 0) → φ v = 0) → v ∈ L := by
      intro v hv
      by_contra hvL
      let q := Submodule.mkQ L
      have hqv : q v ≠ 0 := by
        intro h0
        exact hvL ((Submodule.Quotient.mk_eq_zero L).mp h0)
      let b := Module.Basis.ofVectorSpace ℚ (Matrix (Fin 2) (Fin 2) ℚ ⧸ L)
      have hex : ∃ i, b.repr (q v) i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hqv
        apply b.repr.injective
        ext i
        simpa using hall i
      rcases hex with ⟨i, hi⟩
      let φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
        (Finsupp.lapply i).comp (b.repr.toLinearMap.comp q)
      have hφL : ∀ X ∈ L, φ X = 0 := by
        intro X hX
        have h0 : q X = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hX
        simp [φ, h0]
      exact hi (hv φ hφL)
    exact ⟨mem_of_ker diagGenQ (fun φ hφ => (hvanish φ hφ).1),
           mem_of_ker upperRootQ (fun φ hφ => (hvanish φ hφ).2)⟩
  · refine ⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, ?_⟩
    simp [sl2PreservesWeightLine]
  · intro g hg
    exact hg

end MixedHodgeZP
