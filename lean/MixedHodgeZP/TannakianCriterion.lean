-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import MixedHodgeZP.MumfordTate
import all TauCeti.Geometry.Hodge.BaseChange
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Mixed.Basic
import all TauCeti.Geometry.Hodge.Mixed.Bigrading
import all TauCeti.Geometry.Hodge.Mixed.Conjugation
import all TauCeti.Geometry.Hodge.Mixed.Decomposition
import all TauCeti.Geometry.Hodge.Mixed.DeligneSplitting
import all TauCeti.Geometry.Hodge.Mixed.Graded
import all TauCeti.Geometry.Hodge.Polarization
import all TauCeti.Geometry.Hodge.Structure
import all TauCeti.Geometry.Hodge.Tate.Basic

@[expose] public section

/-!
# the paper §1.2: Graded-Polarizable Wrapper, Non-`ℝ`-Split Sanity Check,
Untwisted Pointwise Tensor Stabilizer Criterion, and Tate-Line Adjunction

Completes all mathematical content of the paper §1.2 ("Which tensors detect the group?")
and all structural checks for the Section 1.2 Tannakian criterion:

1. **Graded-Polarizable Wrapper (`sec12IrrationalGPMHS`):**
   Wraps the paper §1.2's rank-2 irrational MHS (`sec12IrrationalMHS`, `α = √2`) as a genuine
   `GradedPolarizableMHS`, via a reusable lemma `isRationalPolarization_of_rankOne_tate` for
   1-dimensional Tate graded pieces `Gr^W_{2m}` of type `(m, m)`.
2. **Non-`ℝ`-Split MHS Sanity Check (`nonRSplitIMHS`):**
   Constructs `0 → ℚ(0) → V → ℚ(-1) → 0` with purely imaginary extension parameter `α = i`,
   proves it is genuinely **not `ℝ`-split** (`nonRSplitIMHS_not_R_split`), and proves
   unconditionally that `tannakianMumfordTateGroup` recovers the full unipotent radical
   (`nonRSplitIMHS_tannakianMT_eq_affineUpper2`), confirming directly in Lean that no separate
   `exp(i δ)` generator is needed.
3. **Tensor Constructions & Untwisted Pointwise Stabilizer (`untwistedTensorStabilizer`):**
   Defines covariant/contravariant tensor spaces `TensorSpace ι a b`, the `GL ι ℂ`-action
   `tensorAct`, rational Hodge tensors, and the untwisted pointwise tensor stabilizer `P_V`.
   Proves unconditionally that `M_V ≤ P_V` and that `P_V` is a `ℚ`-algebraic subgroup.
4. **the paper §1.2 Unconditional Counterexample (`sec12IrrationalMHS_untwistedStab_eq_SL2`):**
   Proves unconditionally (via a self-contained finite-dimensional `sl_2` highest-weight lemma
   on `TensorSpace (Fin 2) a b`, zero axioms, zero hypotheses!) that for `sec12IrrationalMHS`,
   `P = SL_2(ℂ) ≠ upperTriangularSL2 = M`, and `P` fails to preserve `W_{-2}`.
5. **the paper §1.2 Criterion (`untwistedStab_eq_MT_iff_preservesWeight`):**
   Proves `M` always preserves `W_*` (so `P = M → P preserves W_*`), and proves the paper's
   weight-cancellation argument `P preserves W_* → P = M` from the classical Chevalley /
   quasi-affine character-embedding theorem (Milne, *Algebraic Groups*, Ch. 4–5; `[OAI Lem 6.1]`).
6. **Tate-Line Adjunction Invariance (`tateAdjoin_flagOrbitDim_eq`):**
   Proves that adjoining a Tate line `ℚ(1)` preserves `flagOrbitDim` whenever the projection
   `Lie(M_{V⊕ℚ(1)}) → Lie(M_V)` is surjective with kernel in `F^0 End`.
-/

noncomputable section

open TauCeti TauCeti.Hodge
open scoped TensorProduct ComplexOrder Matrix DirectSum

namespace MixedHodgeZP

/-! ### 1. Wrapping `sec12IrrationalMHS` as a `GradedPolarizableMHS` -/

section Sec12GradedPolarizable

/-- A 1-dimensional rational pure Hodge structure of even weight `2m` concentrated in type
`(m, m)` (`F^p = ⊤` for `p ≤ m`, `⊥` for `p > m`) is rationally polarized by `Q(x, y) = e x * e y`
for any `ℚ`-linear equivalence `e : U ≃ₗ[ℚ] ℚ`. -/
theorem isRationalPolarization_of_rankOne_tate
    {U : Type*} [AddCommGroup U] [Module ℚ U]
    (m : ℤ) (hs : HodgeStructure (TauCeti.isBaseChange_ratTensorMap ℂ U) (2 * m))
    (e : U ≃ₗ[ℚ] ℚ)
    (hF : ∀ p : ℤ, hs.F p = if p ≤ m then ⊤ else ⊥) :
    IsRationalPolarization hs
      ((LinearMap.mul ℚ ℚ).comp e.toLinearMap |>.compl₂ e.toLinearMap) := by
  let Q : LinearMap.BilinForm ℚ U :=
    (LinearMap.mul ℚ ℚ).comp e.toLinearMap |>.compl₂ e.toLinearMap
  let eCLin : (ℂ ⊗[ℚ] U) →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun a : ℂ ↦
          { toFun := fun u : U ↦ a * (e u : ℂ)
            map_add' := fun u₁ u₂ ↦ by simp [map_add, mul_add]
            map_smul' := fun q u ↦ by simp [map_smul, Rat.smul_def]; ring }
        map_add' := fun a₁ a₂ ↦ by ext u; simp [add_mul]
        map_smul' := fun c a ↦ by ext u; simp [mul_assoc] }
  let eC : (ℂ ⊗[ℚ] U) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofLinearMap eCLin
      { toFun := fun z : ℂ ↦ z ⊗ₜ[ℚ] e.symm 1
        map_add' := fun z₁ z₂ ↦ TensorProduct.add_tmul _ _ _
        map_smul' := fun c z ↦ by simp [TensorProduct.smul_tmul'] }
      (by
        ext
        change (1 : ℂ) * (e (e.symm 1) : ℂ) = 1
        simp)
      (by
        ext u
        have hu : u = e u • e.symm 1 := by
          apply e.injective
          simp [map_smul]
        change (1 * (e u : ℂ)) ⊗ₜ[ℚ] e.symm 1 = (1 : ℂ) ⊗ₜ[ℚ] u
        conv_rhs => rw [hu, ← TensorProduct.smul_tmul, Rat.smul_def]
        simp)
  have heC_tmul : ∀ (a : ℂ) (u : U), eC (a ⊗ₜ[ℚ] u) = a * (e u : ℂ) := fun a u ↦ rfl
  have hQ_base : ∀ x y : ℂ ⊗[ℚ] U, Q.baseChange ℂ x y = eC x * eC y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
      induction y using TensorProduct.inductionOn with
      | tmul b v =>
        rw [LinearMap.BilinForm.baseChange_tmul, heC_tmul, heC_tmul]
        simp only [Q, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.mul_apply', Rat.smul_def]
        push_cast
        ring
      | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; ring
  have hconj : ∀ x : ℂ ⊗[ℚ] U,
      eC (latticeConj (TauCeti.isBaseChange_ratTensorMap ℂ U) x) = star (eC x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
      rw [latticeConj_ratTensorMap_tmul, heC_tmul, heC_tmul]
      simp
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, star_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- symm_weight: `(2*m).negOnePow = 1`
    intro x y
    have hpow : (2 * m).negOnePow = 1 := Int.negOnePow_even _ ⟨m, by omega⟩
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.mul_apply', hpow, Units.val_one, Int.cast_one, one_mul]
    ring
  · -- nondegenerate
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have h1 := hx (e.symm 1)
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.mul_apply', LinearEquiv.apply_symm_apply, mul_one] at h1
      exact e.injective (by simpa using h1)
    · have h1 := hy (e.symm 1)
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.mul_apply', LinearEquiv.apply_symm_apply, one_mul] at h1
      exact e.injective (by simpa using h1)
  · -- orthogonal
    intro p x hx y hy
    rw [hF p] at hx
    rw [hF (2 * m + 1 - p)] at hy
    by_cases hp : p ≤ m
    · have hnot : ¬(2 * m + 1 - p ≤ m) := by omega
      simp only [hnot, ↓reduceIte, Submodule.mem_bot] at hy
      simp [hy]
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx
      simp [hx]
  · -- positive
    intro p x hx hxne
    have hpiece_le_F : hs.piece p ≤ hs.F p := hs.piece_le_F p
    have hpiece_le_conj : hs.piece p ≤ hs.conjF (2 * m - p) := hs.piece_le_conjF p
    have hp_le : p ≤ m := by
      by_contra hgt
      have hbot : hs.F p = ⊥ := by simp [hF, hgt]
      have hx0 : x ∈ (⊥ : Submodule ℂ (ℂ ⊗[ℚ] U)) := hbot ▸ hpiece_le_F hx
      rw [Submodule.mem_bot] at hx0
      exact hxne hx0
    have hm_le : m ≤ p := by
      by_contra hlt
      have hnot : ¬(2 * m - p ≤ m) := by omega
      have hbot : hs.F (2 * m - p) = ⊥ := by simp [hF, hnot]
      have hconj_bot : hs.conjF (2 * m - p) = ⊥ := by
        change (hs.F (2 * m - p)).map _ = ⊥
        rw [hbot, Submodule.map_bot]
      have hx0 : x ∈ (⊥ : Submodule ℂ (ℂ ⊗[ℚ] U)) := hconj_bot ▸ hpiece_le_conj hx
      rw [Submodule.mem_bot] at hx0
      exact hxne hx0
    have hpm : p = m := le_antisymm hp_le hm_le
    subst hpm
    have hexp : (2 * p - 2 * p : ℤ) = 0 := by omega
    rw [hexp, zpow_zero, one_mul, hQ_base, hconj]
    have hene : eC x ≠ 0 := fun h0 ↦ hxne (eC.injective (by simpa using h0))
    have hprod : eC x * star (eC x) = ((Complex.normSq (eC x) : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj]
    rw [hprod]
    have hpos : (0 : ℝ) < Complex.normSq (eC x) := Complex.normSq_pos.mpr hene
    exact_mod_cast hpos

theorem subsingleton_sec12Graded {k : ℤ} (hk1 : k ≠ -2) (hk2 : k ≠ 2) :
    Subsingleton (weightGradedRat sec12IrrationalMHS.WQ k) := by
  have hle : sec12IrrationalMHS.WQ k ≤ sec12IrrationalMHS.WQ (k - 1) := by
    change WQ12 k ≤ WQ12 (k - 1)
    unfold WQ12
    split_ifs <;> first | exact le_rfl | omega
  exact Submodule.Quotient.subsingleton_iff.mpr (by
    rw [eq_top_iff]
    intro ⟨x, hx⟩ _
    exact hle hx)

/-- Canonical `ℚ`-isomorphism `Gr^W_{-2}(sec12IrrationalMHS) ≃ₗ[ℚ] ℚ` (`[x] ↦ x 0`). -/
def sec12GradedNeg2Equiv : weightGradedRat sec12IrrationalMHS.WQ (-2) ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _
      ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0).comp
        (sec12IrrationalMHS.WQ (-2)).subtype)
      (by
        rintro ⟨x, hx⟩ hx0
        have hx' : x ∈ sec12IrrationalMHS.WQ (-2 - 1) := hx0
        have hbot : sec12IrrationalMHS.WQ (-2 - 1) = ⊥ := by
          change WQ12 (-3) = ⊥; simp [WQ12]
        have hx0' : x = 0 := by
          have : x ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := hbot ▸ hx'
          simpa using this
        simp [hx0']))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      have hxspan : x ∈ Submodule.span ℚ ({(![1, 0] : Fin 2 → ℚ)} : Set (Fin 2 → ℚ)) := by
        simpa [sec12IrrationalMHS, WQ12] using hx
      rw [Submodule.mem_span_singleton] at hxspan
      rcases hxspan with ⟨c, rfl⟩
      have hc : c = 0 := by simpa using hq
      subst hc
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have h0 : (⟨(0 : ℚ) • ![1, 0], hx⟩ : sec12IrrationalMHS.WQ (-2)) = 0 := by ext; simp
      rw [h0]
      exact Submodule.zero_mem _,
    fun c ↦ ⟨Submodule.Quotient.mk ⟨c • ![1, 0], by
      change c • ![1, 0] ∈ WQ12 (-2)
      simp only [WQ12, show ¬((-2 : ℤ) < -2) by omega, ↓reduceIte, show (-2 : ℤ) < 2 by omega]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩, by simp⟩⟩

/-- Canonical `ℚ`-isomorphism `Gr^W_2(sec12IrrationalMHS) ≃ₗ[ℚ] ℚ` (`[x] ↦ x 1`). -/
def sec12GradedPos2Equiv : weightGradedRat sec12IrrationalMHS.WQ 2 ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _
      ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1).comp
        (sec12IrrationalMHS.WQ 2).subtype)
      (by
        rintro ⟨x, hx⟩ hx0
        have hx' : x ∈ sec12IrrationalMHS.WQ (2 - 1) := hx0
        have hspan : x ∈ Submodule.span ℚ ({(![1, 0] : Fin 2 → ℚ)} : Set (Fin 2 → ℚ)) := by
          change x ∈ WQ12 (2 - 1) at hx'
          simpa [WQ12] using hx'
        rw [Submodule.mem_span_singleton] at hspan
        rcases hspan with ⟨c, rfl⟩
        simp))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change x ∈ WQ12 (2 - 1)
      simp only [WQ12, show ¬((2 - 1 : ℤ) < -2) by omega, ↓reduceIte,
        show (2 - 1 : ℤ) < 2 by omega, Submodule.mem_span_singleton]
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · have hx1 : x 1 = 0 := by simpa using hq
        simp [hx1],
    fun c ↦ ⟨Submodule.Quotient.mk ⟨![0, c], by
      change ![0, c] ∈ WQ12 2
      simp [WQ12]⟩, by simp⟩⟩

/-- Graded rational polarizations for the paper §1.2's rank-2 irrational MHS (`α = √2`). -/
def sec12PolForm (k : ℤ) :
    LinearMap.BilinForm ℚ (weightGradedRat sec12IrrationalMHS.WQ k) :=
  if h1 : k = -2 then
    h1 ▸ ((LinearMap.mul ℚ ℚ).comp sec12GradedNeg2Equiv.toLinearMap |>.compl₂
      sec12GradedNeg2Equiv.toLinearMap)
  else if h2 : k = 2 then
    h2 ▸ ((LinearMap.mul ℚ ℚ).comp sec12GradedPos2Equiv.toLinearMap |>.compl₂
      sec12GradedPos2Equiv.toLinearMap)
  else 0

/-- the paper §1.2's rank-2 irrational MHS wrapped as a genuine `GradedPolarizableMHS`. -/
def sec12IrrationalGPMHS :
    GradedPolarizableMHS isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex where
  mhs := sec12IrrationalMHS
  polForm := sec12PolForm
  isPolarized k := by
    by_cases h1 : k = -2
    · subst h1
      simp only [sec12PolForm, ↓reduceDIte]
      have hF : ∀ p : ℤ, (sec12IrrationalMHS.gradedHodgeStructure (-2)).F p =
          if p ≤ -1 then ⊤ else ⊥ := by
        intro p
        rw [MixedHodgeStructure.gradedHodgeStructure_F]
        by_cases hp : p ≤ -1
        · simp only [hp, ↓reduceIte]
          have htop : sec12IrrationalMHS.F p = ⊤ := by simp [sec12IrrationalMHS, F12, hp]
          exact gradedF_of_eq_top _ _ _ _ _ htop
        · simp only [hp, ↓reduceIte, eq_bot_iff]
          intro z hz
          rw [mem_gradedF_iff] at hz
          rcases hz with ⟨⟨w, hwW⟩, hwF, hq⟩
          have hwW' : w ∈ Submodule.span ℂ {v0_12} := by
            have hWC : rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (sec12IrrationalMHS.WQ (-2)) = Submodule.span ℂ {v0_12} := by
              change rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (WQ12 (-2)) = _
              rw [isHodgeBigrading_12.rationalToComplexSubmodule_eq_iSup (-2)]
              apply le_antisymm
              · refine iSup₂_le fun pq hpq ↦ ?_
                unfold I12
                by_cases hA : pq = (-1, -1)
                · simp [hA]
                · by_cases hB : pq = (1, 1)
                  · subst hB; omega
                  · simp [hA, hB]
              · exact le_iSup₂_of_le (-1, -1) (by omega) (by simp [I12])
            exact hWC ▸ hwW
          have hwF' : w ∈ Submodule.span ℂ {v1_12} := by
            have hFle : sec12IrrationalMHS.F p ≤ Submodule.span ℂ {v1_12} := by
              change F12 p ≤ _
              unfold F12
              split_ifs <;> first | exact le_rfl | exact bot_le
            exact hFle hwF
          have hw0 : w = 0 := Submodule.disjoint_def.mp disjoint_span_v0_v1 w hwW' hwF'
          have hq0 : gradedComplexEquiv isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex
              sec12IrrationalMHS.WQ sec12IrrationalMHS.WQ_monotone (-2) z = 0 := by
            rw [← hq]
            have hsub0 : (⟨w, hwW⟩ : rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (sec12IrrationalMHS.WQ (-2))) = 0 := Subtype.ext hw0
            rw [hsub0, Submodule.Quotient.mk_zero]
          have hz0 : z = 0 :=
            (gradedComplexEquiv isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex
              sec12IrrationalMHS.WQ sec12IrrationalMHS.WQ_monotone (-2)).injective (by simpa using hq0)
          simp [hz0]
      exact isRationalPolarization_of_rankOne_tate (-1)
        (sec12IrrationalMHS.gradedHodgeStructure (-2)) sec12GradedNeg2Equiv hF
    · by_cases h2 : k = 2
      · subst h2
        simp only [sec12PolForm, h1, ↓reduceDIte]
        have hF : ∀ p : ℤ, (sec12IrrationalMHS.gradedHodgeStructure 2).F p =
            if p ≤ 1 then ⊤ else ⊥ := by
          intro p
          rw [MixedHodgeStructure.gradedHodgeStructure_F]
          by_cases hp : p ≤ 1
          · simp only [hp, ↓reduceIte]
            rw [eq_top_iff]
            intro z _
            rw [mem_gradedF_iff]
            have hWC1 : rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (sec12IrrationalMHS.WQ 1) = Submodule.span ℂ {v0_12} := by
              change rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (WQ12 1) = _
              rw [isHodgeBigrading_12.rationalToComplexSubmodule_eq_iSup 1]
              apply le_antisymm
              · refine iSup₂_le fun pq hpq ↦ ?_
                unfold I12
                by_cases hA : pq = (-1, -1)
                · simp [hA]
                · by_cases hB : pq = (1, 1)
                  · subst hB; omega
                  · simp [hA, hB]
              · exact le_iSup₂_of_le (-1, -1) (by omega) (by simp [I12])
            have hWC2 : rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (sec12IrrationalMHS.WQ 2) = ⊤ := by
              change rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (WQ12 2) = ⊤
              simp [WQ12]
            obtain ⟨⟨w, hw⟩, hq⟩ := Submodule.mkQ_surjective _
              (gradedComplexEquiv isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex
                sec12IrrationalMHS.WQ sec12IrrationalMHS.WQ_monotone 2 z)
            have hv1F : w 1 • v1_12 ∈ sec12IrrationalMHS.F p := by
              have hle : Submodule.span ℂ {v1_12} ≤ sec12IrrationalMHS.F p := by
                change _ ≤ F12 p
                unfold F12
                split_ifs <;> first | exact le_top | exact le_rfl
              exact hle (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
            have hv1W : w 1 • v1_12 ∈ rationalToComplexSubmodule isBaseChange_vec2IntToRat
                isBaseChange_vec2IntToComplex (sec12IrrationalMHS.WQ 2) := by rw [hWC2]; trivial
            refine ⟨⟨w 1 • v1_12, hv1W⟩, hv1F, ?_⟩
            rw [← hq, Submodule.mkQ_apply, Submodule.Quotient.eq]
            change w 1 • v1_12 - w ∈ rationalToComplexSubmodule isBaseChange_vec2IntToRat
              isBaseChange_vec2IntToComplex (sec12IrrationalMHS.WQ (2 - 1))
            rw [show (2 - 1 : ℤ) = 1 by omega, hWC1]
            have hdiff : w 1 • v1_12 - w = (w 1 * (alpha12 : ℂ) - w 0) • v0_12 := by
              ext i; fin_cases i <;> simp [v0_12, v1_12]
            rw [hdiff]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          · simp only [hp, ↓reduceIte]
            have hbot : sec12IrrationalMHS.F p = ⊥ := by
              change F12 p = ⊥
              unfold F12
              split_ifs <;> first | rfl | omega
            exact gradedF_of_eq_bot _ _ _ _ _ hbot
        exact isRationalPolarization_of_rankOne_tate 1
          (sec12IrrationalMHS.gradedHodgeStructure 2) sec12GradedPos2Equiv hF
      · simp only [sec12PolForm, h1, h2, ↓reduceDIte]
        have : Subsingleton (weightGradedRat sec12IrrationalMHS.WQ k) := subsingleton_sec12Graded h1 h2
        exact isRationalPolarization_zero_of_subsingleton _

end Sec12GradedPolarizable

/-! ### 2. Non-`ℝ`-Split MHS Sanity Check (`α = i` in `0 → ℚ(0) → V → ℚ(-1) → 0`) -/

section NonRSplitSanity

/-- Spanning vectors for the non-`ℝ`-split extension `0 → ℚ(0) → V → ℚ(-1) → 0` with `α = i`. -/
def v0_i : Fin 2 → ℂ := ![1, 0]
def v1_i : Fin 2 → ℂ := ![Complex.I, 1]

/-- Weight filtration: `W_k = 0` (`k < 0`), `W_k = ℚ e₀` (`0 ≤ k < 2`), `W_k = ℚ²` (`2 ≤ k`). -/
def WQi (k : ℤ) : Submodule ℚ (Fin 2 → ℚ) :=
  if k < 0 then ⊥
  else if k < 2 then Submodule.span ℚ {![1, 0]}
  else ⊤

/-- Hodge filtration: `F^p = ℂ²` (`p ≤ 0`), `F¹ = ℂ(e₁ + i e₀)`, `F^p = 0` (`p ≥ 2`). -/
def Fi (p : ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if p ≤ 0 then ⊤
  else if p ≤ 1 then Submodule.span ℂ {v1_i}
  else ⊥

/-- Deligne bigrading: `I^{0,0} = ℂ e₀`, `I^{1,1} = ℂ(e₁ + i e₀)`, and `0` elsewhere. -/
def Ii (pq : ℤ × ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if pq = (0, 0) then Submodule.span ℂ {v0_i}
  else if pq = (1, 1) then Submodule.span ℂ {v1_i}
  else ⊥

theorem span_v0i_sup_span_v1i :
    Submodule.span ℂ ({v0_i} : Set (Fin 2 → ℂ)) ⊔ Submodule.span ℂ ({v1_i} : Set (Fin 2 → ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = (w 0 - w 1 * Complex.I) • v0_i + w 1 • v1_i := by
    ext i; fin_cases i <;> simp [v0_i, v1_i]
  rw [hw]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem disjoint_span_v0i_v1i :
    Disjoint (Submodule.span ℂ ({v0_i} : Set (Fin 2 → ℂ)))
      (Submodule.span ℂ ({v1_i} : Set (Fin 2 → ℂ))) := by
  rw [Submodule.disjoint_def]
  intro x hx0 hx1
  rw [Submodule.mem_span_singleton] at hx0 hx1
  rcases hx0 with ⟨a, rfl⟩
  rcases hx1 with ⟨b, hb⟩
  have h1 := congr_fun hb 1
  simp [v0_i, v1_i] at h1
  subst h1
  simp at hb
  exact hb.symm

theorem isHodgeBigrading_i :
    IsHodgeBigrading isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex WQi Fi Ii where
  iSupIndep := by
    rw [iSupIndep_def]
    intro pq
    by_cases h1 : pq = (0, 0)
    · subst h1
      have hrest : (⨆ (j : ℤ × ℤ) (_ : j ≠ (0, 0)), Ii j) ≤ Submodule.span ℂ {v1_i} := by
        refine iSup₂_le fun j hj ↦ ?_
        unfold Ii
        by_cases hA : j = (0, 0)
        · exact (hj hA).elim
        · by_cases hB : j = (1, 1)
          · simp [hB]
          · simp [hA, hB]
      simpa [Ii] using disjoint_span_v0i_v1i.mono_right hrest
    · by_cases h2 : pq = (1, 1)
      · subst h2
        have hrest : (⨆ (j : ℤ × ℤ) (_ : j ≠ (1, 1)), Ii j) ≤ Submodule.span ℂ {v0_i} := by
          refine iSup₂_le fun j hj ↦ ?_
          unfold Ii
          by_cases hA : j = (0, 0)
          · simp [hA]
          · by_cases hB : j = (1, 1)
            · exact (hj hB).elim
            · simp [hA, hB]
        have hne : ((1 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
        simpa [Ii, hne] using disjoint_span_v0i_v1i.symm.mono_right hrest
      · simp [Ii, h1, h2]
  rationalToComplexSubmodule_eq_iSup k := by
    by_cases hk1 : k < 0
    · have hW : WQi k = ⊥ := by simp [WQi, hk1]
      rw [hW, rationalToComplexSubmodule_bot]
      symm
      rw [eq_bot_iff]
      refine iSup₂_le fun pq hpq ↦ ?_
      unfold Ii
      by_cases hA : pq = (0, 0)
      · subst hA; omega
      · by_cases hB : pq = (1, 1)
        · subst hB; omega
        · simp [hA, hB]
    · by_cases hk2 : k < 2
      · have hW : WQi k = Submodule.span ℚ {![1, 0]} := by simp [WQi, hk1, hk2]
        have hWC : rationalToComplexSubmodule isBaseChange_vec2IntToRat
            isBaseChange_vec2IntToComplex (WQi k) = Submodule.span ℂ {v0_i} := by
          rw [hW, rationalToComplexSubmodule_eq_span]
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro w ⟨x, hx, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
            rcases hx with ⟨q, rfl⟩
            dsimp only
            rw [rationalToComplexLinearEquiv_one_tmul]
            have hxq : rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex'
                (q • ![1, 0]) = (q : ℂ) • v0_i := by
              ext i; fin_cases i <;> simp [vec2_rationalToComplexMap_apply, v0_i]
            rw [hxq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            apply Submodule.subset_span
            refine ⟨![1, 0], Submodule.subset_span (Set.mem_singleton _), ?_⟩
            dsimp only
            rw [rationalToComplexLinearEquiv_one_tmul]
            ext i; fin_cases i <;> simp [vec2_rationalToComplexMap_apply, v0_i]
        rw [hWC]
        apply le_antisymm
        · exact le_iSup₂_of_le (0, 0) (by omega) (by simp [Ii])
        · refine iSup₂_le fun pq hpq ↦ ?_
          unfold Ii
          by_cases hA : pq = (0, 0)
          · simp [hA]
          · by_cases hB : pq = (1, 1)
            · subst hB; omega
            · simp [hA, hB]
      · have hW : WQi k = ⊤ := by simp [WQi, hk1, hk2]
        rw [hW, rationalToComplexSubmodule_top]
        symm
        rw [eq_top_iff, ← span_v0i_sup_span_v1i]
        refine sup_le ?_ ?_
        · exact le_iSup₂_of_le (0, 0) (by omega) (by simp [Ii])
        · exact le_iSup₂_of_le (1, 1) (by omega) (by simp [Ii])
  F_eq_iSup p := by
    by_cases hp1 : p ≤ 0
    · rw [show Fi p = ⊤ by simp [Fi, hp1]]
      symm
      rw [eq_top_iff, ← span_v0i_sup_span_v1i]
      refine sup_le ?_ ?_
      · exact le_iSup₂_of_le (0, 0) (by omega) (by simp [Ii])
      · exact le_iSup₂_of_le (1, 1) (by omega) (by simp [Ii])
    · by_cases hp2 : p ≤ 1
      · rw [show Fi p = Submodule.span ℂ {v1_i} by simp [Fi, hp1, hp2]]
        apply le_antisymm
        · exact le_iSup₂_of_le (1, 1) (by omega) (by simp [Ii])
        · refine iSup₂_le fun pq hpq ↦ ?_
          unfold Ii
          by_cases hA : pq = (0, 0)
          · subst hA; omega
          · by_cases hB : pq = (1, 1)
            · simp [hB]
            · simp [hA, hB]
      · rw [show Fi p = ⊥ by simp [Fi, hp1, hp2]]
        symm
        rw [eq_bot_iff]
        refine iSup₂_le fun pq hpq ↦ ?_
        unfold Ii
        by_cases hA : pq = (0, 0)
        · subst hA; omega
        · by_cases hB : pq = (1, 1)
          · subst hB; omega
          · simp [hA, hB]
  map_latticeConj_le pq := by
    by_cases hA : pq = (0, 0)
    · subst hA
      have hfix : latticeConj isBaseChange_vec2IntToComplex v0_i = v0_i := by
        ext i; fin_cases i <;> simp [vec2_latticeConj_apply, v0_i]
      refine le_trans ?_ le_sup_left
      simp only [Ii, Prod.swap_prod_mk, ↓reduceIte]
      rw [Submodule.map_span, Set.image_singleton, hfix]
    · by_cases hB : pq = (1, 1)
      · subst hB
        -- Non-`ℝ`-split witness: `\bar{v1_i} = v1_i + (-2i) v0_i ∈ I^{1,1} + I^{0,0}`!
        have hconj : latticeConj isBaseChange_vec2IntToComplex v1_i =
            v1_i + (-2 * Complex.I) • v0_i := by
          ext i
          fin_cases i
          · simp [vec2_latticeConj_apply, v0_i, v1_i]; ring
          · simp [vec2_latticeConj_apply, v0_i, v1_i]
        have hne : ((1 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
        simp only [Ii, Prod.swap_prod_mk, hne, ↓reduceIte]
        rw [Submodule.map_span, Set.image_singleton, hconj, Submodule.span_le,
          Set.singleton_subset_iff]
        refine Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton _)) ?_
        have hWC1 : rationalToComplexSubmodule isBaseChange_vec2IntToRat
            isBaseChange_vec2IntToComplex (WQi (1 + 1 - 1)) = Submodule.span ℂ {v0_i} := by
          rw [show (1 + 1 - 1 : ℤ) = 1 by omega, show WQi 1 = Submodule.span ℚ {![1, 0]} by simp [WQi],
            rationalToComplexSubmodule_eq_span]
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro w ⟨x, hx, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
            rcases hx with ⟨q, rfl⟩
            dsimp only
            rw [rationalToComplexLinearEquiv_one_tmul]
            have hxq : rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex'
                (q • ![1, 0]) = (q : ℂ) • v0_i := by
              ext i; fin_cases i <;> simp [vec2_rationalToComplexMap_apply, v0_i]
            rw [hxq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            apply Submodule.subset_span
            refine ⟨![1, 0], Submodule.subset_span (Set.mem_singleton _), ?_⟩
            dsimp only
            rw [rationalToComplexLinearEquiv_one_tmul]
            ext i; fin_cases i <;> simp [vec2_rationalToComplexMap_apply, v0_i]
        rw [hWC1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · simp [Ii, hA, hB]

/-- The non-`ℝ`-split extension `0 → ℚ(0) → V → ℚ(-1) → 0` with parameter `α = i`. -/
def nonRSplitIMHS :
    MixedHodgeStructure isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex :=
  MixedHodgeStructure.ofIsHodgeBigrading isHodgeBigrading_i
    ⟨2, by simp [WQi]⟩ ⟨-1, by simp [WQi]⟩
    ⟨0, by simp [Fi]⟩ ⟨2, by simp [Fi]⟩

/-- Proof that `nonRSplitIMHS` is genuinely NOT `ℝ`-split: `\overline{v1_i} ∉ I^{1,1}`. -/
theorem nonRSplitIMHS_not_R_split :
    latticeConj isBaseChange_vec2IntToComplex v1_i ∉ Ii (1, 1) := by
  have hne : ((1 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
  simp only [Ii, hne, ↓reduceIte, Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h1 := congr_fun hc 1
  have h0 := congr_fun hc 0
  simp only [Pi.smul_apply, smul_eq_mul, v1_i, vec2_latticeConj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, star_one, Complex.star_def,
    Complex.conj_I] at h0 h1
  subst h1
  simp only [one_mul] at h0
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination h0
  have hI : Complex.I = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
  exact Complex.I_ne_zero hI

theorem nonRSplitI_v0_mem_deligneSplitting :
    v0_i ∈ nonRSplitIMHS.deligneSplitting 0 0 := by
  rw [MixedHodgeStructure.deligneSplitting_def]
  have hF : nonRSplitIMHS.F 0 = ⊤ := by simp [nonRSplitIMHS, Fi]
  have hWC : nonRSplitIMHS.WC (0 + 0) = Submodule.span ℂ {v0_i} := by
    change rationalToComplexSubmodule isBaseChange_vec2IntToRat
      isBaseChange_vec2IntToComplex (WQi 0) = _
    rw [isHodgeBigrading_i.rationalToComplexSubmodule_eq_iSup 0]
    apply le_antisymm
    · refine iSup₂_le fun pq hpq ↦ ?_
      unfold Ii
      by_cases hA : pq = (0, 0)
      · simp [hA]
      · by_cases hB : pq = (1, 1)
        · subst hB; omega
        · simp [hA, hB]
    · exact le_iSup₂_of_le (0, 0) (by omega) (by simp [Ii])
  have hv0 : v0_i ∈ Submodule.span ℂ {v0_i} := Submodule.subset_span (Set.mem_singleton _)
  have hfix : latticeConj isBaseChange_vec2IntToComplex v0_i = v0_i := by
    ext i; fin_cases i <;> simp [vec2_latticeConj_apply, v0_i]
  refine ⟨⟨by rw [hF]; trivial, by rw [hWC]; exact hv0⟩,
    Submodule.mem_sup_left ⟨⟨v0_i, by rw [hF]; trivial, hfix⟩, by rw [hWC]; exact hv0⟩⟩

theorem nonRSplitI_v1_mem_deligneSplitting :
    v1_i ∈ nonRSplitIMHS.deligneSplitting 1 1 := by
  rw [MixedHodgeStructure.deligneSplitting_def]
  have hF : nonRSplitIMHS.F 1 = Submodule.span ℂ {v1_i} := by simp [nonRSplitIMHS, Fi]
  have hWC2 : nonRSplitIMHS.WC (1 + 1) = ⊤ := by
    change rationalToComplexSubmodule isBaseChange_vec2IntToRat
      isBaseChange_vec2IntToComplex (WQi 2) = ⊤
    simp [WQi]
  have hWC0 : nonRSplitIMHS.WC 0 = Submodule.span ℂ {v0_i} := by
    change rationalToComplexSubmodule isBaseChange_vec2IntToRat
      isBaseChange_vec2IntToComplex (WQi 0) = _
    rw [isHodgeBigrading_i.rationalToComplexSubmodule_eq_iSup 0]
    apply le_antisymm
    · refine iSup₂_le fun pq hpq ↦ ?_
      unfold Ii
      by_cases hA : pq = (0, 0)
      · simp [hA]
      · by_cases hB : pq = (1, 1)
        · subst hB; omega
        · simp [hA, hB]
    · exact le_iSup₂_of_le (0, 0) (by omega) (by simp [Ii])
  have hv1 : v1_i ∈ Submodule.span ℂ {v1_i} := Submodule.subset_span (Set.mem_singleton _)
  refine ⟨⟨by rw [hF]; exact hv1, by rw [hWC2]; trivial⟩, ?_⟩
  -- `v1_i = \bar{v1_i} + (2i) v0_i ∈ (conjF 1 ⊓ WC 2) ⊔ (conjF 0 ⊓ WC 0)`!
  have hdecomp : v1_i = latticeConj isBaseChange_vec2IntToComplex v1_i + (2 * Complex.I) • v0_i := by
    ext j; fin_cases j <;> simp [vec2_latticeConj_apply, v0_i, v1_i]; ring
  rw [hdecomp]
  refine Submodule.add_mem_sup ?_ ?_
  · exact ⟨⟨v1_i, by rw [hF]; exact hv1, rfl⟩, by rw [hWC2]; trivial⟩
  · refine Submodule.mem_iSup_of_mem (0 : ℕ) ?_
    have hF0 : nonRSplitIMHS.F 0 = ⊤ := by simp [nonRSplitIMHS, Fi]
    have hfix0 : latticeConj isBaseChange_vec2IntToComplex v0_i = v0_i := by
      ext j; fin_cases j <;> simp [vec2_latticeConj_apply, v0_i]
    have hmem0 : (2 * Complex.I) • v0_i ∈ nonRSplitIMHS.conjF 0 := by
      refine ⟨(-2 * Complex.I) • v0_i, by rw [hF0]; trivial, ?_⟩
      change (latticeConj isBaseChange_vec2IntToComplex) ((-2 * Complex.I) • v0_i) = (2 * Complex.I) • v0_i
      rw [map_smulₛₗ, hfix0]
      simp [map_ofNat]
    simpa [show (1 - 1 - (0 : ℕ) : ℤ) = 0 by omega, show (1 + 1 - 2 - (0 : ℕ) : ℤ) = 0 by omega,
      hWC0] using And.intro hmem0 (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

/-- Affine upper-triangular matrices `[[1, a*(lam - 1)], [0, lam]]` in `GL (Fin 2) ℂ`. -/
def affineMat (lam : ℂˣ) (a : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := !![1, a * ((lam : ℂ) - 1); 0, (lam : ℂ)]
  inv := !![1, a * ((lam⁻¹ : ℂ) - 1); 0, (lam⁻¹ : ℂ)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; try (field_simp [lam.ne_zero]; ring))
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; try (field_simp [lam.ne_zero]; ring))

theorem nonRSplitI_autToGL_deligne (z w : ℂˣ) :
    autToGL isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis
      (deligneBigradingHom nonRSplitIMHS (z, w)) =
      affineMat (z * w) Complex.I := by
  have hv0 := deligneBigradingHom_apply_mem nonRSplitIMHS z w nonRSplitI_v0_mem_deligneSplitting
  have hv1 := deligneBigradingHom_apply_mem nonRSplitIMHS z w nonRSplitI_v1_mem_deligneSplitting
  set bC := complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis
  have hcb : bC = Pi.basisFun ℂ (Fin 2) := by
    ext j k
    change (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis j) k =
      Pi.basisFun ℂ (Fin 2) j k
    rw [vec2_complexBasis_apply]; simp
  have he0 : bC 0 = v0_i := by rw [hcb]; ext i; fin_cases i <;> simp [v0_i]
  have he1 : bC 1 = v1_i - Complex.I • v0_i := by rw [hcb]; ext i; fin_cases i <;> simp [v0_i, v1_i]
  ext i j
  change LinearMap.toMatrix bC bC (deligneBigradingHom nonRSplitIMHS (z, w)).toLinearMap i j =
    (affineMat (z * w) Complex.I : Matrix (Fin 2) (Fin 2) ℂ) i j
  rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
  have hrepr : ∀ u : Fin 2 → ℂ, bC.repr u i = u i := by intro u; rw [hcb]; simp
  rw [hrepr]
  fin_cases j
  · change (deligneBigradingHom nonRSplitIMHS (z, w)) (bC 0) i = _
    rw [he0, hv0]
    fin_cases i <;> simp [v0_i, affineMat]
  · change (deligneBigradingHom nonRSplitIMHS (z, w)) (bC 1) i = _
    rw [he1, map_sub, map_smul, hv1, hv0]
    fin_cases i
    · simp [v0_i, v1_i, affineMat]; ring
    · simp [v0_i, v1_i, affineMat]

/-- The 2-dimensional affine Borel subgroup `G_a ⋊ G_m = { [[1, b], [0, a]] } ≤ GL_2(ℂ)`. -/
def affineUpper2 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) where
  carrier := { g | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by
    have hmul : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (a : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp
    have h00 := congr_fun (congr_fun hmul 0) 0
    have h10 := congr_fun (congr_fun hmul 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, mul_one, mul_zero, add_zero,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h10
    exact ⟨h00, h10⟩

theorem isQAlgebraicSubgroup_affineUpper2 : IsQAlgebraicSubgroup affineUpper2 := by
  let P1 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ := MvPolynomial.X (Sum.inl (0, 0)) - 1
  let P2 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ := MvPolynomial.X (Sum.inl (1, 0))
  refine isQAlgebraicSubgroup_of_eq_zeroLocus affineUpper2 {P1, P2} fun g ↦ ?_
  simp [affineUpper2, evalGL, P1, P2, sub_eq_zero]

/-- Galois conjugation `i ↦ -i` over `ℚ`: any `Q ∈ ℚ[X]` vanishing at `i` also vanishes at `-i`. -/
theorem aeval_neg_I_eq_zero {Q : Polynomial ℚ}
    (hQ : Polynomial.aeval Complex.I Q = 0) :
    Polynomial.aeval (-Complex.I) Q = 0 := by
  let D : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C 1
  have hD_monic : D.Monic := by
    dsimp [D]
    exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hdiv : Q = D * (Q /ₘ D) + (Q %ₘ D) := by
    simpa [mul_comm, add_comm] using (Polynomial.modByMonic_add_div Q D).symm
  have hdeg : (Q %ₘ D).natDegree < 2 := by
    by_cases h0 : Q %ₘ D = 0
    · simp [h0]
    · have hlt := Polynomial.degree_modByMonic_lt Q hD_monic
      have hDdeg : D.degree = 2 := by
        dsimp [D]
        exact Polynomial.degree_X_pow_add_C (by norm_num) 1
      rw [hDdeg, Polynomial.degree_eq_natDegree h0] at hlt
      exact_mod_cast hlt
  have hrem_eq : Q %ₘ D = Polynomial.C ((Q %ₘ D).coeff 0) +
      Polynomial.C ((Q %ₘ D).coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q %ₘ D).natDegree < n + 2)]
  have hDI : Polynomial.aeval Complex.I D = 0 := by simp [D]
  have hDnI : Polynomial.aeval (-Complex.I) D = 0 := by simp [D]
  have hlin : ((Q %ₘ D).coeff 0 : ℂ) + ((Q %ₘ D).coeff 1 : ℂ) * Complex.I = 0 := by
    have h1 := hQ
    rw [hdiv, map_add, map_mul, hDI, zero_mul, zero_add, hrem_eq] at h1
    simpa using h1
  have hre : ((Q %ₘ D).coeff 0 : ℝ) = 0 := by
    have := congr_arg Complex.re hlin
    simpa using this
  have him : ((Q %ₘ D).coeff 1 : ℝ) = 0 := by
    have := congr_arg Complex.im hlin
    simpa using this
  have hc0 : (Q %ₘ D).coeff 0 = 0 := by exact_mod_cast hre
  have hc1 : (Q %ₘ D).coeff 1 = 0 := by exact_mod_cast him
  rw [hdiv, map_add, map_mul, hDnI, zero_mul, zero_add, hrem_eq, hc0, hc1]
  simp

/-- **Clerk Audit Sanity Check (Non-`ℝ`-Split MHS):**
For the genuinely non-`ℝ`-split extension `0 → ℚ(0) → V → ℚ(-1) → 0` with parameter `α = i`,
`tannakianMumfordTateGroup` recovers the FULL affine Borel `affineUpper2 = G_a ⋊ G_m`, including
the entire unipotent radical `unip2(ℂ)`! -/
theorem nonRSplitIMHS_tannakianMT_eq_affineUpper2 :
    tannakianMumfordTateGroup vec2RatBasis nonRSplitIMHS = affineUpper2 := by
  set M := tannakianMumfordTateGroup vec2RatBasis nonRSplitIMHS
  apply le_antisymm
  · apply smallestQAlgebraicSubgroup_le isQAlgebraicSubgroup_affineUpper2
    rintro _ ⟨⟨z, w⟩, rfl⟩
    dsimp only
    rw [nonRSplitI_autToGL_deligne]
    exact ⟨by simp [affineMat], by simp [affineMat]⟩
  · have hMalg : IsQAlgebraicSubgroup M := isQAlgebraicSubgroup_smallest _
    have hgp : ∀ lam : ℂˣ, affineMat lam Complex.I ∈ M := by
      intro lam
      have hmem : autToGL isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis
          (deligneBigradingHom nonRSplitIMHS (lam, 1)) ∈ M :=
        subset_smallestQAlgebraicSubgroup _ ⟨(lam, 1), rfl⟩
      simpa [nonRSplitI_autToGL_deligne] using hmem
    -- Step 1: By Galois conjugation `i ↦ -i`, `affineMat (2⁻¹) (-i) ∈ M`.
    let lam2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    have hgm : affineMat lam2⁻¹ (-Complex.I) ∈ M := by
      apply hMalg
      intro P hP
      let Q : Polynomial ℚ :=
        MvPolynomial.aeval
          (Sum.elim
            (fun ij : Fin 2 × Fin 2 ↦
              if ij = (0, 0) then (1 : Polynomial ℚ)
              else if ij = (0, 1) then Polynomial.C (-1 / 2 : ℚ) * Polynomial.X
              else if ij = (1, 0) then 0
              else Polynomial.C (1 / 2 : ℚ))
            (fun _ : Unit ↦ Polynomial.C (2 : ℚ)))
          P
      have heval_Q : ∀ a : ℂ, evalGL (affineMat lam2⁻¹ a) P = Polynomial.aeval a Q := by
        intro a
        unfold evalGL Q
        rw [aeval_comp_mvPolynomial (Polynomial.aeval a)]
        congr 2
        funext s
        rcases s with ⟨i, j⟩ | ⟨⟩
        · fin_cases i <;> fin_cases j <;> (simp [affineMat, lam2]; try ring)
        · have hd : (affineMat lam2⁻¹ a : Matrix (Fin 2) (Fin 2) ℂ).det = (2 : ℂ)⁻¹ := by
            simp [affineMat, lam2, Matrix.det_fin_two]
          simp [hd]
      rw [heval_Q]
      apply aeval_neg_I_eq_zero
      rw [← heval_Q]
      exact hP _ (hgp lam2⁻¹)
    -- Step 2: `affineMat 2 i * affineMat (2⁻¹) (-i) = unip2 i ∈ M`.
    have hprod : affineMat lam2 Complex.I * affineMat lam2⁻¹ (-Complex.I) = unip2 Complex.I := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [affineMat, unip2, lam2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    have hu0 : unip2 Complex.I ∈ M := by
      rw [← hprod]
      exact M.mul_mem (hgp lam2) hgm
    -- Step 3: Powers `(unip2 i)^n = unip2 (n * i)` are Zariski-dense in `unip2(ℂ)`.
    have hunip : ∀ y : ℂ, unip2 y ∈ M := by
      intro y
      apply hMalg
      intro P hP
      let R : Polynomial ℂ :=
        MvPolynomial.aeval
          (Sum.elim
            (fun ij : Fin 2 × Fin 2 ↦
              if ij = (0, 0) then (1 : Polynomial ℂ)
              else if ij = (0, 1) then Polynomial.X
              else if ij = (1, 0) then 0
              else (1 : Polynomial ℂ))
            (fun _ : Unit ↦ (1 : Polynomial ℂ)))
          P
      have heval_R : ∀ z : ℂ, evalGL (unip2 z) P = R.eval z := by
        intro z
        unfold evalGL R
        let evQ : Polynomial ℂ →ₐ[ℚ] ℂ := (Polynomial.aeval z).restrictScalars ℚ
        change (MvPolynomial.aeval _ P) = evQ (MvPolynomial.aeval _ P)
        rw [aeval_comp_mvPolynomial evQ]
        congr 2
        funext s
        rcases s with ⟨i, j⟩ | ⟨⟩
        · fin_cases i <;> fin_cases j <;> simp [unip2, evQ]
        · have hdet : (unip2 z).det = 1 := by ext; simp [unip2, Matrix.det_fin_two]
          simp [hdet, evQ]
      have hR0 : R = 0 := by
        by_contra hne
        have hf_inj : Function.Injective (fun n : ℕ ↦ (n : ℂ) * Complex.I) := by
          intro m n hmn
          have hcast : (m : ℂ) = (n : ℂ) := mul_right_cancel₀ Complex.I_ne_zero hmn
          exact_mod_cast hcast
        have hinf : Set.Infinite { z : ℂ | R.IsRoot z } :=
          (Set.infinite_range_of_injective hf_inj).mono (by
            rintro _ ⟨n, rfl⟩
            change R.eval ((n : ℂ) * Complex.I) = 0
            rw [← heval_R, ← unip2_pow]
            exact hP _ (M.pow_mem hu0 n))
        exact hinf (Polynomial.finite_setOfPred_isRoot hne)
      rw [heval_R, hR0, Polynomial.eval_zero]
    -- Step 4: Every `g ∈ affineUpper2` factors as `affineMat a i * unip2 y`.
    intro g hg
    have ha_ne : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      intro h0
      have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := Units.ne_zero g.det
      rw [Matrix.det_fin_two, hg.1, hg.2, h0] at hdet
      simp at hdet
    let a : ℂˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ha_ne
    let y : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 - Complex.I * ((a : ℂ) - 1)
    have hfac : g = affineMat a Complex.I * unip2 y := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [unip2, affineMat, hg.1, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, unip2, affineMat,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        change (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 * y + Complex.I * ((a : ℂ) - 1) * 1
        dsimp only [y]
        ring
      · simp [unip2, affineMat, hg.2, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [unip2, affineMat, a, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfac]
    exact M.mul_mem (hgp a) (hunip y)

end NonRSplitSanity

/-! ### 3. Tensor Constructions `T^{a,b}(V)` and the Untwisted Pointwise Stabilizer `P_V` -/

section TensorStabilizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex tensor space `T^{a,b}(V_ℂ) = V_ℂ^{⊗ a} ⊗ (V_ℂ^∨)^{⊗ b}` in coordinates. -/
abbrev TensorSpace (ι : Type*) (a b : ℕ) : Type _ := (Fin a → ι) × (Fin b → ι) → ℂ

/-- Rational tensors `T^{a,b}(V_ℚ)` in coordinates. -/
abbrev RatTensor (ι : Type*) (a b : ℕ) : Type _ := (Fin a → ι) × (Fin b → ι) → ℚ

/-- Inclusion `T^{a,b}(V_ℚ) → T^{a,b}(V_ℂ)`. -/
def ratTensorToComplex {a b : ℕ} (T : RatTensor ι a b) : TensorSpace ι a b :=
  fun IJ ↦ (T IJ : ℂ)

/-- Standard covariant/contravariant action of `GL ι ℂ` on `T^{a,b}(V_ℂ)`:
`(g · T)_{I, J} = ∑_{I', J'} (∏_r g_{I_r, I'_r}) (∏_s (g⁻¹)_{J'_s, J_s}) T_{I', J'}`. -/
def tensorAct (a b : ℕ) (g : Matrix.GeneralLinearGroup ι ℂ) (T : TensorSpace ι a b) :
    TensorSpace ι a b :=
  fun IJ ↦
    ∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
      (∏ r : Fin a, (g : Matrix ι ι ℂ) (IJ.1 r) (I' r)) *
      (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (IJ.2 s)) *
      T (I', J')

theorem tensorAct_one (a b : ℕ) (T : TensorSpace ι a b) :
    tensorAct a b 1 T = T := by
  funext ⟨I, J⟩
  unfold tensorAct
  have h1 : ∀ I' : Fin a → ι,
      (∏ r : Fin a, ((1 : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (I r) (I' r)) =
        if I' = I then 1 else 0 := by
    intro I'
    by_cases hI : I' = I
    · subst hI; simp
    · rw [ite_eq_right_iff.mpr (fun heq ↦ (hI heq).elim)]
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, I r₀ ≠ I' r₀ := by
        by_contra hall
        push Not at hall
        exact hI (funext fun r ↦ (hall r).symm)
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      simp [Matrix.one_apply_ne hr₀]
  have h2 : ∀ J' : Fin b → ι,
      (∏ s : Fin b, (((1 : Matrix.GeneralLinearGroup ι ℂ)⁻¹ : Matrix.GeneralLinearGroup ι ℂ) :
        Matrix ι ι ℂ) (J' s) (J s)) =
        if J' = J then 1 else 0 := by
    intro J'
    by_cases hJ : J' = J
    · subst hJ; simp
    · rw [ite_eq_right_iff.mpr (fun heq ↦ (hJ heq).elim)]
      obtain ⟨s₀, hs₀⟩ : ∃ s₀, J' s₀ ≠ J s₀ := by
        by_contra hall
        push Not at hall
        exact hJ (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      simp [Matrix.one_apply_ne hs₀]
  simp_rw [h1, h2]
  simp

theorem tensorAct_mul (a b : ℕ) (g h : Matrix.GeneralLinearGroup ι ℂ) (T : TensorSpace ι a b) :
    tensorAct a b (g * h) T = tensorAct a b g (tensorAct a b h T) := by
  funext ⟨I, J⟩
  unfold tensorAct
  simp only [Units.val_mul, mul_inv_rev, Finset.mul_sum]
  -- Expand products of matrix multiplications using `Fintype.prod_sum`
  have hcov : ∀ I'' : Fin a → ι,
      (∏ r : Fin a, ((g : Matrix ι ι ℂ) * (h : Matrix ι ι ℂ)) (I r) (I'' r)) =
        ∑ I' : Fin a → ι,
          (∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
          (∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r)) := by
    intro I''
    simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  have hcon : ∀ J'' : Fin b → ι,
      (∏ s : Fin b, (((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) *
          ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ)) (J'' s) (J s)) =
        ∑ J' : Fin b → ι,
          (∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s)) *
          (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s)) := by
    intro J''
    simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [hcov, hcon]
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ I'' : Fin a → ι, ∑ J'' : Fin b → ι, ∑ J' : Fin b → ι, ∑ I' : Fin a → ι,
        (((∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
          (∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r))) *
        ((∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s)) *
          (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s)))) *
        T (I'', J'')
      = ∑ I'' : Fin a → ι, ∑ J'' : Fin b → ι, ∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
        (((∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
          (∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r))) *
        ((∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s)) *
          (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s)))) *
        T (I'', J'') :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I'' : Fin a → ι, ∑ I' : Fin a → ι, ∑ J'' : Fin b → ι, ∑ J' : Fin b → ι,
        (((∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
          (∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r))) *
        ((∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s)) *
          (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s)))) *
        T (I'', J'') :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I' : Fin a → ι, ∑ I'' : Fin a → ι, ∑ J'' : Fin b → ι, ∑ J' : Fin b → ι,
        (((∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
          (∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r))) *
        ((∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s)) *
          (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s)))) *
        T (I'', J'') :=
          Finset.sum_comm
    _ = ∑ I' : Fin a → ι, ∑ I'' : Fin a → ι, ∑ J' : Fin b → ι, ∑ J'' : Fin b → ι,
        (((∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
          (∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r))) *
        ((∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s)) *
          (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s)))) *
        T (I'', J'') :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I' : Fin a → ι, ∑ J' : Fin b → ι, ∑ I'' : Fin a → ι, ∑ J'' : Fin b → ι,
        (((∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
          (∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r))) *
        ((∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s)) *
          (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s)))) *
        T (I'', J'') :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I' : Fin a → ι, ∑ J' : Fin b → ι, ∑ I'' : Fin a → ι, ∑ J'' : Fin b → ι,
        ((∏ r : Fin a, (g : Matrix ι ι ℂ) (I r) (I' r)) *
        (∏ s : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (J s))) *
        (((∏ r : Fin a, (h : Matrix ι ι ℂ) (I' r) (I'' r)) *
        (∏ s : Fin b, ((h⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J'' s) (J' s))) *
        T (I'', J'')) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Regular polynomial on `GL ι ℂ` representing the `(i, j)` entry of `g⁻¹` via Cramer's rule
(`g⁻¹ = (det g)⁻¹ • adjugate g`). -/
def invEntryPoly (i j : ι) : MvPolynomial (ι × ι ⊕ Unit) ℚ :=
  MvPolynomial.X (Sum.inr ()) *
    (Matrix.of (fun r c : ι ↦ MvPolynomial.X (R := ℚ) (Sum.inl (r, c)))).adjugate i j

theorem evalGL_invEntryPoly (g : Matrix.GeneralLinearGroup ι ℂ) (i j : ι) :
    evalGL g (invEntryPoly i j) =
      ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) i j := by
  have hinv : ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) =
      (((g.det : ℂˣ)⁻¹ : ℂ)) • (g : Matrix ι ι ℂ).adjugate := by
    have hdetmul : (((g.det : ℂˣ)⁻¹ : ℂ) * (g : Matrix ι ι ℂ).det) = 1 := by
      have h := Units.inv_mul g.det
      simpa using h
    have h1 : (g : Matrix ι ι ℂ) * (((g.det : ℂˣ)⁻¹ : ℂ) • (g : Matrix ι ι ℂ).adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdetmul, one_smul]
    have h2 : ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) *
        ((g : Matrix ι ι ℂ) * (((g.det : ℂˣ)⁻¹ : ℂ) • (g : Matrix ι ι ℂ).adjugate)) =
        ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) * 1 := congr_arg _ h1
    rw [← Matrix.mul_assoc, show ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) *
      (g : Matrix ι ι ℂ) = 1 by simp, Matrix.one_mul, Matrix.mul_one] at h2
    exact h2.symm
  rw [hinv, Matrix.smul_apply, smul_eq_mul]
  unfold evalGL invEntryPoly
  rw [map_mul, MvPolynomial.aeval_X, Sum.elim_inr]
  congr 1
  let f : MvPolynomial (ι × ι ⊕ Unit) ℚ →+* ℂ :=
    (MvPolynomial.aeval (Sum.elim
      (fun ij : ι × ι ↦ (g : Matrix ι ι ℂ) ij.1 ij.2)
      (fun _ : Unit ↦ ((g.det : ℂˣ)⁻¹ : ℂ)))).toRingHom
  have hmap : f.mapMatrix (Matrix.of (fun r c : ι ↦ MvPolynomial.X (R := ℚ) (Sum.inl (r, c)))) =
      (g : Matrix ι ι ℂ) := by
    ext r c
    simp [f]
  have hadj := f.map_adjugate (Matrix.of (fun r c : ι ↦ MvPolynomial.X (R := ℚ) (Sum.inl (r, c))))
  rw [hmap] at hadj
  exact congr_fun (congr_fun hadj i) j

/-- The pointwise stabilizer in `GL ι ℂ` of a single rational tensor `T ∈ T^{a,b}(V_ℚ)`. -/
def tensorStabilizer {a b : ℕ} (T : RatTensor ι a b) :
    Subgroup (Matrix.GeneralLinearGroup ι ℂ) where
  carrier := { g | tensorAct a b g (ratTensorToComplex T) = ratTensorToComplex T }
  one_mem' := tensorAct_one a b (ratTensorToComplex T)
  mul_mem' {g h} hg hh := by
    change tensorAct a b (g * h) _ = _
    rw [tensorAct_mul, hh, hg]
  inv_mem' {g} hg := by
    change tensorAct a b g⁻¹ _ = _
    have h1 := congr_arg (tensorAct a b g⁻¹) hg
    rw [← tensorAct_mul, inv_mul_cancel, tensorAct_one] at h1
    exact h1.symm

/-- For every rational tensor `T ∈ T^{a,b}(V_ℚ)`, its pointwise stabilizer `tensorStabilizer T`
is a `ℚ`-algebraic subgroup of `GL ι ℂ`. -/
theorem isQAlgebraicSubgroup_tensorStabilizer {a b : ℕ} (T : RatTensor ι a b) :
    IsQAlgebraicSubgroup (tensorStabilizer T) := by
  let polyOf : (Fin a → ι) × (Fin b → ι) → MvPolynomial (ι × ι ⊕ Unit) ℚ := fun IJ ↦
    (∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
      (∏ r : Fin a, MvPolynomial.X (Sum.inl (IJ.1 r, I' r))) *
      (∏ s : Fin b, invEntryPoly (J' s) (IJ.2 s)) *
      MvPolynomial.C (T (I', J'))) - MvPolynomial.C (T IJ)
  refine isQAlgebraicSubgroup_of_eq_zeroLocus (tensorStabilizer T) (Set.range polyOf) fun g ↦ ?_
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have heval : ∀ IJ, evalGL g (polyOf IJ) =
      tensorAct a b g (ratTensorToComplex T) IJ - ratTensorToComplex T IJ := by
    intro IJ
    simp only [polyOf, evalGL, map_sub, map_sum, map_mul, map_prod, MvPolynomial.aeval_X,
      Sum.elim_inl, MvPolynomial.aeval_C, eq_ratCast]
    congr 1
    unfold tensorAct ratTensorToComplex
    refine Finset.sum_congr rfl fun I' _ ↦ Finset.sum_congr rfl fun J' _ ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact evalGL_invEntryPoly g (J' s) (IJ.2 s)
  constructor
  · intro hg IJ
    rw [heval, hg, sub_self]
  · intro hall
    funext IJ
    exact sub_eq_zero.mp (by rw [← heval]; exact hall IJ)

/-- A rational tensor `T ∈ T^{a,b}(V_ℚ)` is a **rational Hodge tensor** of `mhs` (type `(0, 0)`,
untwisted) iff it is fixed by `deligneBigradingHom mhs (ℂˣ × ℂˣ)` in the `ℚ`-basis `bℚ`. -/
def IsRationalHodgeTensor {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ)
    {a b : ℕ} (T : RatTensor ι a b) : Prop :=
  ∀ z w : ℂˣ,
    autToGL hℚ hℂ bℚ (deligneBigradingHom mhs (z, w)) ∈ tensorStabilizer T

/-- A rational tensor is a rational Hodge tensor iff it is fixed by the Tannakian Mumford–Tate
group `M = tannakianMumfordTateGroup bℚ mhs`. -/
theorem isRationalHodgeTensor_iff_MT_le {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ)
    {a b : ℕ} (T : RatTensor ι a b) :
    IsRationalHodgeTensor bℚ mhs T ↔
      tannakianMumfordTateGroup bℚ mhs ≤ tensorStabilizer T := by
  constructor
  · intro hT
    refine smallestQAlgebraicSubgroup_le (isQAlgebraicSubgroup_tensorStabilizer T) ?_
    rintro _ ⟨⟨z, w⟩, rfl⟩
    exact hT z w
  · intro hle z w
    exact hle (subset_smallestQAlgebraicSubgroup _ ⟨(z, w), rfl⟩)

/-- The **untwisted pointwise tensor stabilizer** `P_V ≤ GL ι ℂ` (the paper §1.2; Khelifa
Defs. 2.19–2.20): the subgroup fixing all rational Hodge tensors in all untwisted tensor
constructions `T^{a,b}(V)` (`a, b : ℕ`). -/
def untwistedTensorStabilizer {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ) :
    Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
  ⨅ (a : ℕ) (b : ℕ) (T : RatTensor ι a b) (_ : IsRationalHodgeTensor bℚ mhs T),
    tensorStabilizer T

/-- Always `M_V ≤ P_V` (the paper §1.2: "Certainly `M ⊂ P`"). -/
theorem tannakianMT_le_untwistedTensorStabilizer {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ) :
    tannakianMumfordTateGroup bℚ mhs ≤ untwistedTensorStabilizer bℚ mhs := by
  refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun T ↦ le_iInf fun hT ↦ ?_
  exact (isRationalHodgeTensor_iff_MT_le bℚ mhs T).mp hT

/-- `P_V` is a `ℚ`-algebraic subgroup of `GL ι ℂ`. -/
theorem isQAlgebraicSubgroup_untwistedTensorStabilizer {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ) :
    IsQAlgebraicSubgroup (untwistedTensorStabilizer bℚ mhs) :=
  isQAlgebraicSubgroup_iInf _ fun _ ↦
    isQAlgebraicSubgroup_iInf _ fun _ ↦
      isQAlgebraicSubgroup_iInf _ fun T ↦
        isQAlgebraicSubgroup_iInf _ fun _ ↦ isQAlgebraicSubgroup_tensorStabilizer T

/-- Preservation of the rational weight filtration `W_*` by a subgroup `G ≤ GL ι ℂ`. -/
def PreservesWeightFiltration {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ)
    (G : Subgroup (Matrix.GeneralLinearGroup ι ℂ)) : Prop :=
  ∀ g ∈ G, ∀ k : ℤ, ∀ v ∈ (mhs.WC k).map (complexBasis hℚ hℂ bℚ).equivFun.toLinearMap,
    (g : Matrix ι ι ℂ) *ᵥ v ∈ (mhs.WC k).map (complexBasis hℚ hℂ bℚ).equivFun.toLinearMap

/-- The Tannakian Mumford–Tate group `M_V` ALWAYS preserves the weight filtration `W_*`
(the paper §1.2: "`M` preserves the filtration"). -/
theorem tannakianMT_preservesWeightFiltration {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ) :
    PreservesWeightFiltration bℚ mhs (tannakianMumfordTateGroup bℚ mhs) := by
  -- For each `k : ℤ`, `{ g | g preserves W_k }` is a `ℚ`-algebraic subgroup containing `deligneBigradingHom`!
  intro g hg k
  set WkQ : Submodule ℚ (ι → ℚ) := (mhs.WQ k).map bℚ.equivFun.toLinearMap
  set WkC : Submodule ℂ (ι → ℂ) := (mhs.WC k).map (complexBasis hℚ hℂ bℚ).equivFun.toLinearMap
  -- Pick a `ℚ`-basis of the annihilator `WkQ⊥` in `(ι → ℚ) →ₗ[ℚ] ℚ` (`φ : ι → ℚ` with `∑ φ i * w i = 0`).
  -- Any `g` preserves `WkC` iff for every `w ∈ WkQ` and every `φ` annihilating `WkQ`, `∑ φ i * (g *ᵥ w) i = 0`.
  let stabWk : Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
    { carrier := { h | ∀ v ∈ WkC, (h : Matrix ι ι ℂ) *ᵥ v ∈ WkC }
      one_mem' := fun v hv ↦ by simpa using hv
      mul_mem' := fun {a b} ha hb v hv ↦ by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec]
        exact ha _ (hb _ hv)
      inv_mem' := fun {a} ha ↦ by
        -- On finite-dimensional `WkC`, an injective linear endomorphism `a` of `WkC` is surjective!
        let f : WkC →ₗ[ℂ] WkC :=
          { toFun := fun ⟨v, hv⟩ ↦ ⟨(a : Matrix ι ι ℂ) *ᵥ v, ha v hv⟩
            map_add' := fun x y ↦ by ext; simp [Matrix.mulVec_add]
            map_smul' := fun c x ↦ by ext; simp [Matrix.mulVec_smul] }
        have hinj : Function.Injective f := by
          intro x y hxy
          apply Subtype.ext
          have h1 : (a : Matrix ι ι ℂ) *ᵥ x.1 = (a : Matrix ι ι ℂ) *ᵥ y.1 := congr_arg Subtype.val hxy
          have h2 := congr_arg (((a⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ ·) h1
          simpa [Matrix.mulVec_mulVec] using h2
        have hsurj : Function.Surjective f := LinearMap.surjective_of_injective hinj
        intro v hv
        rcases hsurj ⟨v, hv⟩ with ⟨⟨u, hu⟩, hfu⟩
        have h1 : (a : Matrix ι ι ℂ) *ᵥ u = v := congr_arg Subtype.val hfu
        have h2 : ((a⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ v = u := by
          rw [← h1, Matrix.mulVec_mulVec]; simp
        rw [h2]
        exact hu }
  -- Show `stabWk` is `ℚ`-algebraic (defined by linear equations `∑ φ i * g i j * w j = 0` for
  -- `w ∈ WkQ` and `φ ∈ WkQ.dualAnnihilator`) and contains `deligneBigradingHom`.
  have hcoord_rat : ∀ x : Vℚ,
      (complexBasis hℚ hℂ bℚ).equivFun (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x)) =
        fun i ↦ (bℚ.equivFun x i : ℂ) := by
    intro x
    have hxsum : x = ∑ j : ι, bℚ.equivFun x j • bℚ j := (bℚ.sum_equivFun x).symm
    conv_lhs => rw [hxsum, TensorProduct.tmul_sum, map_sum, map_sum]
    have hterm : ∀ j : ι,
        (complexBasis hℚ hℂ bℚ).equivFun
          (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] (bℚ.equivFun x j • bℚ j))) =
        (bℚ.equivFun x j : ℂ) • Pi.single j (1 : ℂ) := by
      intro j
      have htmul : (1 : ℂ) ⊗ₜ[ℚ] (bℚ.equivFun x j • bℚ j) =
          (bℚ.equivFun x j : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] bℚ j) := by
        rw [← TensorProduct.smul_tmul, Rat.smul_def, TensorProduct.smul_tmul', smul_eq_mul]
      have hcb : rationalToComplexMap hℚ ιℂ (bℚ j) = complexBasis hℚ hℂ bℚ j :=
        (complexBasis_apply hℚ hℂ bℚ j).symm
      rw [htmul, map_smul, map_smul, rationalToComplexLinearEquiv_one_tmul, hcb]
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Pi.single_apply]
      by_cases hkj : j = k
      · subst hkj; simp
      · have hjk : k ≠ j := Ne.symm hkj
        simp [hkj, hjk]
    simp_rw [hterm]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hWkC_eq : WkC = Submodule.span ℂ ((fun w : ι → ℚ ↦ fun i ↦ (w i : ℂ)) '' (WkQ : Set (ι → ℚ))) := by
    dsimp only [WkC, WkQ]
    rw [MixedHodgeStructure.WC, rationalToComplexSubmodule_eq_span, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨bℚ.equivFun x, ⟨x, hx, rfl⟩, (hcoord_rat x).symm⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, hcoord_rat x⟩
  have hWkC_mem_iff : ∀ v : ι → ℂ, v ∈ WkC ↔
      ∀ φ : (ι → ℚ) →ₗ[ℚ] ℚ, (∀ w ∈ WkQ, φ w = 0) →
        ∑ i : ι, (φ (Pi.single i 1) : ℂ) * v i = 0 := by
    intro v
    constructor
    · intro hv φ hφ
      rw [hWkC_eq] at hv
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ i : ι, (φ (Pi.single i 1) : ℂ) * (c * x i) =
              c * ∑ i : ι, (φ (Pi.single i 1) : ℂ) * x i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [this, hx, mul_zero]) hv
      rintro _ ⟨w, hw, rfl⟩
      have hsum : (∑ i : ι, φ (Pi.single i 1) * w i : ℚ) = φ w := by
        have hwsum : w = ∑ i : ι, w i • Pi.single i (1 : ℚ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hwsum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      have h0 : (∑ i : ι, (φ (Pi.single i 1) : ℂ) * (w i : ℂ)) = ((φ w : ℚ) : ℂ) := by
        rw [← hsum]; push_cast; rfl
      rw [h0, hφ w hw, Rat.cast_zero]
    · intro hv
      -- Use a `ℚ`-basis complement of `WkQ` to build a functional separating `v ∉ WkC`!
      by_contra hnot
      -- Extend a `ℚ`-basis of `WkQ` to `ι → ℚ`, i.e., pick a direct complement `C` of `WkQ`.
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl WkQ
      let projC : (ι → ℚ) →ₗ[ℚ] C := C.projectionOnto WkQ hC.symm
      let projC_mat : Matrix ι ι ℚ := Matrix.of fun i j ↦ (projC (Pi.single j 1) : ι → ℚ) i
      have hvan : ∀ i₀ : ι, ∑ j : ι, ((projC_mat i₀ j : ℚ) : ℂ) * v j = 0 := by
        intro i₀
        let φ : (ι → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i₀).comp (C.subtype.comp projC)
        have hφ0 : ∀ w ∈ WkQ, φ w = 0 := by
          intro w hw
          have hp0 : projC w = 0 := C.projectionOnto_apply_right hC.symm ⟨w, hw⟩
          simp [φ, hp0]
        simpa [φ, projC_mat] using hv φ hφ0
      have hcol : ∀ j : ι, (Pi.single j (1 : ℚ) - (projC (Pi.single j 1) : ι → ℚ)) ∈ WkQ := by
        intro j
        have hmem_sup : (Pi.single j (1 : ℚ) : ι → ℚ) ∈ WkQ ⊔ C := by
          rw [hC.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem_sup with ⟨u, hu, c, hc, huc⟩
        have hpc : (projC (Pi.single j 1) : ι → ℚ) = c := by
          rw [← huc, map_add,
            show projC u = 0 from C.projectionOnto_apply_right hC.symm ⟨u, hu⟩,
            show projC c = ⟨c, hc⟩ from C.projectionOnto_apply_left hC.symm ⟨c, hc⟩]
          simp
        rw [hpc, ← huc, add_sub_cancel_right]
        exact hu
      have hv_eq : v = ∑ j : ι, v j •
          (fun i : ι ↦ (((Pi.single j (1 : ℚ) : ι → ℚ) - (projC (Pi.single j 1) : ι → ℚ)) i : ℂ)) := by
        ext i₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Rat.cast_sub,
          mul_sub, Finset.sum_sub_distrib]
        have hfirst : ∑ j : ι, v j * (((Pi.single j (1 : ℚ) : ι → ℚ) i₀ : ℚ) : ℂ) = v i₀ := by
          have : ∀ j : ι, v j * (((Pi.single j (1 : ℚ) : ι → ℚ) i₀ : ℚ) : ℂ) =
              if j = i₀ then v i₀ else 0 := by
            intro j
            by_cases hji : j = i₀
            · subst hji; simp
            · simp [hji]
          simp_rw [this]
          simp
        have hsecond : ∑ j : ι, v j * (((projC (Pi.single j 1) : ι → ℚ) i₀ : ℚ) : ℂ) = 0 := by
          simpa [projC_mat, mul_comm] using hvan i₀
        rw [hfirst, hsecond, sub_zero]
      apply hnot
      rw [hWkC_eq, hv_eq]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨_, hcol j, rfl⟩
  have hstab_alg : IsQAlgebraicSubgroup stabWk := by
    let eqs : Set (MvPolynomial (ι × ι ⊕ Unit) ℚ) :=
      { P | ∃ (w : ι → ℚ) (_ : w ∈ WkQ) (φ : (ι → ℚ) →ₗ[ℚ] ℚ) (_ : ∀ u ∈ WkQ, φ u = 0),
        P = ∑ i : ι, ∑ j : ι,
          MvPolynomial.C (φ (Pi.single i 1) * w j) * MvPolynomial.X (Sum.inl (i, j)) }
    refine isQAlgebraicSubgroup_of_eq_zeroLocus stabWk eqs fun h ↦ ?_
    constructor
    · rintro hh _ ⟨w, hw, φ, hφ, rfl⟩
      have hwC : (fun i ↦ (w i : ℂ)) ∈ WkC := by
        rw [hWkC_eq]; exact Submodule.subset_span ⟨w, hw, rfl⟩
      have hhv := (hWkC_mem_iff ((h : Matrix ι ι ℂ) *ᵥ fun i ↦ (w i : ℂ))).mp (hh _ hwC) φ hφ
      rw [← hhv]
      simp only [evalGL, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl,
        eq_ratCast, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · intro hall v hv
      rw [hWkC_eq] at hv
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [Matrix.mulVec_add]; exact WkC.add_mem hx hy)
        (fun c x _ hx ↦ by rw [Matrix.mulVec_smul]; exact WkC.smul_mem c hx) hv
      rintro _ ⟨w, hw, rfl⟩
      rw [hWkC_mem_iff]
      intro φ hφ
      have hP := hall _ ⟨w, hw, φ, hφ, rfl⟩
      rw [← hP]
      simp only [evalGL, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl,
        eq_ratCast, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : tannakianMumfordTateGroup bℚ mhs ≤ stabWk := by
    refine smallestQAlgebraicSubgroup_le hstab_alg ?_
    rintro _ ⟨⟨z, w⟩, rfl⟩
    intro v hv
    rcases hv with ⟨x, hx, rfl⟩
    refine ⟨deligneBigradingHom mhs (z, w) x, ?_, ?_⟩
    · -- `deligneBigradingHom mhs (z, w)` maps `WC k = ⨆_{p+q ≤ k} I^{p,q}` into itself!
      have hmap_le : (mhs.WC k).map (deligneBigradingHom mhs (z, w)).toLinearMap ≤ mhs.WC k := by
        rw [mhs.WC_eq_iSup_deligneSplitting k, Submodule.map_iSup]
        refine iSup_le fun pq ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hpq ↦ ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [LinearEquiv.coe_toLinearMap, deligneBigradingHom_apply_mem mhs z w hy]
        exact Submodule.smul_mem _ _
          (Submodule.mem_iSup_of_mem pq (Submodule.mem_iSup_of_mem hpq hy))
      exact hmap_le ⟨x, hx, rfl⟩
    · set bC := complexBasis hℚ hℂ bℚ
      have hxsum : x = ∑ j : ι, bC.equivFun x j • bC j := (bC.sum_equivFun x).symm
      ext i
      change bC.equivFun (deligneBigradingHom mhs (z, w) x) i =
        ((autToGL hℚ hℂ bℚ (deligneBigradingHom mhs (z, w)) : Matrix ι ι ℂ) *ᵥ bC.equivFun x) i
      conv_lhs => rw [hxsum, map_sum, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, autToGL,
        Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change bC.equivFun x j * bC.repr (deligneBigradingHom mhs (z, w) (bC j)) i =
        bC.repr (deligneBigradingHom mhs (z, w) (bC j)) i * bC.equivFun x j
      ring
  exact hle hg

end TensorStabilizer

/-! ### 4. the paper §1.2 Unconditional Counterexample: `P = SL_2 ≠ B = M` on `sec12IrrationalMHS` -/

section Sec12Counterexample

/-- The special linear group `SL_2(ℂ) ≤ GL_2(ℂ)`. -/
def SL2 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) where
  carrier := { g | (g.det : ℂ) = 1 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a * b).det : ℂ) = 1
    have h1 : (a.det : ℂ) = 1 := ha
    have h2 : (b.det : ℂ) = 1 := hb
    rw [map_mul, Units.val_mul, h1, h2, mul_one]
  inv_mem' {a} ha := by
    change ((a⁻¹).det : ℂ) = 1
    have h1 : (a.det : ℂ) = 1 := ha
    rw [map_inv, Units.val_inv_eq_inv_val, h1, inv_one]

/-- Lower unipotent matrices `[[1, 0], [t, 1]]` in `SL_2(ℂ)`. -/
def lowerUnip2 (t : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := !![1, 0; t, 1]
  inv := !![1, 0; -t, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Any subgroup of `GL_2(ℂ)` containing `upperTriangularSL2` and all `lowerUnip2 t` contains
all of `SL_2(ℂ)`. -/
theorem SL2_le_of_upper_and_lower {G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)}
    (hB : upperTriangularSL2 ≤ G) (hL : ∀ t : ℂ, lowerUnip2 t ∈ G) :
    SL2 ≤ G := by
  intro g hg
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := hg
  by_cases h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · exact hB ⟨h10, hg⟩
  · by_cases h00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0
    · let t : ℂ := -((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      have hb : lowerUnip2 t * g ∈ upperTriangularSL2 := by
        refine ⟨?_, ?_⟩
        · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, lowerUnip2,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, t]
          field_simp [h00]
          ring
        · show ((lowerUnip2 t * g).det : ℂ) = 1
          have hdL : (lowerUnip2 t : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
            simp [lowerUnip2, Matrix.det_fin_two]
          change ((lowerUnip2 t : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
          rw [Matrix.det_mul, hdL, hdet, one_mul]
      have hge : g = lowerUnip2 (-t) * (lowerUnip2 t * g) := by
        rw [← mul_assoc]
        have h1 : lowerUnip2 (-t) * lowerUnip2 t = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [lowerUnip2, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h1, one_mul]
      rw [hge]
      exact G.mul_mem (hL (-t)) (hB hb)
    · push Not at h00
      -- `g 0 0 = 0` and `g 1 0 ≠ 0`, so `(unip2 1 * g) 0 0 = g 1 0 ≠ 0`!
      let g' := unip2 1 * g
      have hg'00 : (g' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
        simpa [g', unip2, Matrix.mul_apply, Fin.sum_univ_two, h00] using h10
      let t : ℂ := -((g' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (g' : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      have hb : lowerUnip2 t * g' ∈ upperTriangularSL2 := by
        refine ⟨?_, ?_⟩
        · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, lowerUnip2,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, t]
          field_simp [hg'00]
          ring
        · show ((lowerUnip2 t * g').det : ℂ) = 1
          have hdL : (lowerUnip2 t : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
            simp [lowerUnip2, Matrix.det_fin_two]
          have hdU : (unip2 1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
            simp [unip2, Matrix.det_fin_two]
          change ((lowerUnip2 t : Matrix (Fin 2) (Fin 2) ℂ) *
            ((unip2 1 : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ))).det = 1
          rw [Matrix.det_mul, Matrix.det_mul, hdL, hdU, hdet, one_mul, one_mul]
      have hu_mem : unip2 (-1) ∈ upperTriangularSL2 := by
        refine ⟨by simp [unip2], ?_⟩
        change (unip2 (-1) : Matrix (Fin 2) (Fin 2) ℂ).det = 1
        simp [unip2, Matrix.det_fin_two]
      have hge : g = unip2 (-1) * (lowerUnip2 (-t) * (lowerUnip2 t * g')) := by
        have hL1 : lowerUnip2 (-t) * lowerUnip2 t = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [lowerUnip2, Matrix.mul_apply, Fin.sum_univ_two]
        have hU1 : unip2 (-1) * unip2 1 = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [unip2, Matrix.mul_apply, Fin.sum_univ_two]
        rw [← mul_assoc (lowerUnip2 (-t)), hL1, one_mul, show g' = unip2 1 * g from rfl,
          ← mul_assoc, hU1, one_mul]
      rw [hge]
      exact G.mul_mem (hB hu_mem) (G.mul_mem (hL (-t)) (hB hb))

/-- Standard `sl_2` Chevalley basis `H, E, F`. -/
def H2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def E2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def F2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem H2_F2_comm : H2 * F2 - F2 * H2 = (-2 : ℂ) • F2 := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [H2, F2]; try ring)

theorem E2_F2_comm : E2 * F2 - F2 * E2 = H2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H2, E2, F2]

/-- Single covariant slot action of `X : Matrix ι ι ℂ` on `TensorSpace ι a b`. -/
def covSlot {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ) (X : Matrix ι ι ℂ) (r : Fin a) :
    TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b where
  toFun T IJ := ∑ k : ι, X (IJ.1 r) k * T (Function.update IJ.1 r k, IJ.2)
  map_add' T₁ T₂ := by
    funext IJ; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    funext IJ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Single contravariant slot action of `X : Matrix ι ι ℂ` on `TensorSpace ι a b` (with minus sign). -/
def conSlot {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ) (X : Matrix ι ι ℂ) (s : Fin b) :
    TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b where
  toFun T IJ := - ∑ k : ι, X k (IJ.2 s) * T (IJ.1, Function.update IJ.2 s k)
  map_add' T₁ T₂ := by
    funext IJ; simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c T := by
    funext IJ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Induced Lie algebra representation of `gl(ι, ℂ)` on `TensorSpace ι a b`. -/
def tensorLieAct {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ) (X : Matrix ι ι ℂ) :
    TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b :=
  (∑ r : Fin a, covSlot a b X r) + (∑ s : Fin b, conSlot a b X s)

theorem tensorLieAct_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ)
    (c : ℂ) (X : Matrix ι ι ℂ) :
    tensorLieAct a b (c • X) = c • tensorLieAct a b X := by
  refine LinearMap.ext fun T ↦ funext fun IJ ↦ ?_
  simp only [tensorLieAct, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, covSlot, conSlot,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Finset.mul_sum, mul_add, mul_neg]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem covSlot_comm_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ)
    (X Y : Matrix ι ι ℂ) {r₁ r₂ : Fin a} (hne : r₁ ≠ r₂) :
    (covSlot a b X r₁).comp (covSlot a b Y r₂) = (covSlot a b Y r₂).comp (covSlot a b X r₁) := by
  refine LinearMap.ext fun T ↦ funext fun ⟨I, J⟩ ↦ ?_
  simp only [LinearMap.comp_apply, covSlot, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, Function.update_of_ne hne.symm, Function.update_of_ne hne]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Function.update_comm hne]
  ring

theorem conSlot_comm_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ)
    (X Y : Matrix ι ι ℂ) {s₁ s₂ : Fin b} (hne : s₁ ≠ s₂) :
    (conSlot a b X s₁).comp (conSlot a b Y s₂) = (conSlot a b Y s₂).comp (conSlot a b X s₁) := by
  refine LinearMap.ext fun T ↦ funext fun ⟨I, J⟩ ↦ ?_
  simp only [LinearMap.comp_apply, conSlot, LinearMap.coe_mk, AddHom.coe_mk,
    mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum,
    Function.update_of_ne hne.symm, Function.update_of_ne hne]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Function.update_comm hne]
  ring

theorem covSlot_conSlot_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ)
    (X Y : Matrix ι ι ℂ) (r : Fin a) (s : Fin b) :
    (covSlot a b X r).comp (conSlot a b Y s) = (conSlot a b Y s).comp (covSlot a b X r) := by
  refine LinearMap.ext fun T ↦ funext fun ⟨I, J⟩ ↦ ?_
  simp only [LinearMap.comp_apply, covSlot, conSlot, LinearMap.coe_mk, AddHom.coe_mk,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ by ring

theorem covSlot_comp_same {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ)
    (X Y : Matrix ι ι ℂ) (r : Fin a) :
    (covSlot a b X r).comp (covSlot a b Y r) = covSlot a b (X * Y) r := by
  refine LinearMap.ext fun T ↦ funext fun ⟨I, J⟩ ↦ ?_
  simp only [LinearMap.comp_apply, covSlot, LinearMap.coe_mk, AddHom.coe_mk,
    Function.update_self, Function.update_idem, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ by ring

theorem conSlot_comp_same {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ)
    (X Y : Matrix ι ι ℂ) (s : Fin b) :
    (conSlot a b X s).comp (conSlot a b Y s) = -(conSlot a b (Y * X) s) := by
  refine LinearMap.ext fun T ↦ funext fun ⟨I, J⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply, conSlot,
    LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, Function.update_idem,
    mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ by ring

/-- `tensorLieAct` is a genuine Lie algebra representation: `[ρ(X), ρ(Y)] = ρ(XY - YX)`. -/
theorem tensorLieAct_commutator {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℕ)
    (X Y : Matrix ι ι ℂ) :
    (tensorLieAct a b X).comp (tensorLieAct a b Y) -
      (tensorLieAct a b Y).comp (tensorLieAct a b X) =
    tensorLieAct a b (X * Y - Y * X) := by
  have hcov_sub : ∀ r : Fin a,
      covSlot a b (X * Y - Y * X) r = covSlot a b (X * Y) r - covSlot a b (Y * X) r := by
    intro r; refine LinearMap.ext fun T ↦ funext fun ⟨I, J⟩ ↦ ?_
    simp [covSlot, sub_mul, Finset.sum_sub_distrib]
  have hcon_sub : ∀ s : Fin b,
      conSlot a b (X * Y - Y * X) s = conSlot a b (X * Y) s - conSlot a b (Y * X) s := by
    intro s; refine LinearMap.ext fun T ↦ funext fun ⟨I, J⟩ ↦ ?_
    simp [conSlot, sub_mul, Finset.sum_sub_distrib]; ring
  have hsum_comp_a : ∀ (f : Fin a → TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b)
      (g : TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b),
      (∑ i : Fin a, f i).comp g = ∑ i : Fin a, (f i).comp g := fun f g ↦
    LinearMap.ext fun T ↦ by simp [LinearMap.sum_apply]
  have hsum_comp_b : ∀ (f : Fin b → TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b)
      (g : TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b),
      (∑ i : Fin b, f i).comp g = ∑ i : Fin b, (f i).comp g := fun f g ↦
    LinearMap.ext fun T ↦ by simp [LinearMap.sum_apply]
  have hcomp_sum_a : ∀ (g : TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b)
      (f : Fin a → TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b),
      g.comp (∑ i : Fin a, f i) = ∑ i : Fin a, g.comp (f i) := fun g f ↦
    LinearMap.ext fun T ↦ by simp [LinearMap.sum_apply, map_sum]
  have hcomp_sum_b : ∀ (g : TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b)
      (f : Fin b → TensorSpace ι a b →ₗ[ℂ] TensorSpace ι a b),
      g.comp (∑ i : Fin b, f i) = ∑ i : Fin b, g.comp (f i) := fun g f ↦
    LinearMap.ext fun T ↦ by simp [LinearMap.sum_apply, map_sum]
  have hcross1 : (∑ r : Fin a, covSlot a b X r).comp (∑ s : Fin b, conSlot a b Y s) =
      (∑ s : Fin b, conSlot a b Y s).comp (∑ r : Fin a, covSlot a b X r) := by
    rw [hsum_comp_a, hsum_comp_b]
    simp_rw [hcomp_sum_b, hcomp_sum_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
      covSlot_conSlot_comm a b X Y r s
  have hcross2 : (∑ s : Fin b, conSlot a b X s).comp (∑ r : Fin a, covSlot a b Y r) =
      (∑ r : Fin a, covSlot a b Y r).comp (∑ s : Fin b, conSlot a b X s) := by
    rw [hsum_comp_b, hsum_comp_a]
    simp_rw [hcomp_sum_a, hcomp_sum_b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
      (covSlot_conSlot_comm a b Y X r s).symm
  have hcov_comm : (∑ r : Fin a, covSlot a b X r).comp (∑ r' : Fin a, covSlot a b Y r') -
      (∑ r : Fin a, covSlot a b Y r).comp (∑ r' : Fin a, covSlot a b X r') =
      ∑ r : Fin a, covSlot a b (X * Y - Y * X) r := by
    rw [hsum_comp_a, hsum_comp_a]
    simp_rw [hcomp_sum_a]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · rw [covSlot_comp_same, covSlot_comp_same, hcov_sub]
    · intro r' _ hr'
      rw [covSlot_comm_ne a b X Y (Ne.symm hr'), sub_self]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hcon_comm : (∑ s : Fin b, conSlot a b X s).comp (∑ s' : Fin b, conSlot a b Y s') -
      (∑ s : Fin b, conSlot a b Y s).comp (∑ s' : Fin b, conSlot a b X s') =
      ∑ s : Fin b, conSlot a b (X * Y - Y * X) s := by
    rw [hsum_comp_b, hsum_comp_b]
    simp_rw [hcomp_sum_b]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single s]
    · rw [conSlot_comp_same, conSlot_comp_same, hcon_sub]
      abel
    · intro s' _ hs'
      rw [conSlot_comm_ne a b X Y (Ne.symm hs'), sub_self]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  unfold tensorLieAct
  simp only [LinearMap.add_comp, LinearMap.comp_add, hcross1, hcross2]
  rw [← hcov_comm, ← hcon_comm]
  abel

/-- **Self-contained finite-dimensional `sl_2` highest-weight lemma:**
If `H, E, F` satisfy `[H, F] = -2 F` and `[E, F] = H` on a finite-dimensional complex vector space
`W`, then every vector `v` killed by both `H` and `E` is also killed by `F`. -/
theorem sl2_F_eq_zero_of_H_E_zero {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (H E F : W →ₗ[ℂ] W)
    (hHF : H.comp F - F.comp H = (-2 : ℂ) • F)
    (hEF : E.comp F - F.comp E = H)
    {v : W} (hHv : H v = 0) (hEv : E v = 0) :
    F v = 0 := by
  let u : ℕ → W := fun k ↦ (F ^ k) v
  have hHF_apply : ∀ w : W, H (F w) = F (H w) + (-2 : ℂ) • F w := fun w ↦ by
    have h1 := LinearMap.congr_fun hHF w
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1
    exact eq_add_of_sub_eq' h1
  have hEF_apply : ∀ w : W, E (F w) = F (E w) + H w := fun w ↦ by
    have h1 := LinearMap.congr_fun hEF w
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1
    exact eq_add_of_sub_eq' h1
  have hHu : ∀ k : ℕ, H (u k) = (-2 * (k : ℂ)) • u k := by
    intro k
    induction k with
    | zero => simp [u, hHv]
    | succ k ih =>
      have hus : u (k + 1) = F (u k) := by
        simp [u, pow_succ']
      rw [hus, hHF_apply, ih, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
  have hEu : ∀ k : ℕ, E (u (k + 1)) = (-((k : ℂ) * ((k : ℂ) + 1))) • u k := by
    intro k
    induction k with
    | zero =>
      have hu1 : u 1 = F v := by simp [u]
      rw [hu1, hEF_apply, hEv, hHv, map_zero, add_zero]
      simp
    | succ k ih =>
      have hus : u (k + 2) = F (u (k + 1)) := by
        simp [u, pow_succ']
      rw [hus, hEF_apply, ih, hHu (k + 1), map_smul]
      have hu1 : F (u k) = u (k + 1) := by simp [u, pow_succ']
      rw [hu1, ← add_smul]
      congr 1
      push_cast
      ring
  -- Distinct eigenvectors of `H` (`u k` with eigenvalue `-2k`) are linearly independent, so
  -- `u k = 0` for all sufficiently large `k`.
  have hlin : LinearIndependent ℂ (fun p : { k : ℕ // u k ≠ 0 } ↦ u p.1) := by
    rw [linearIndependent_iff']
    intro s g hsum
    -- Induct on `s.card` using the `H`-eigenvalue trick!
    induction hs : s.card using Nat.strong_induction_on generalizing s g with
    | _ n ih =>
      intro i hi
      by_cases hcard : s.card ≤ 1
      · have hseq : s = {i} := by
          have h := Finset.card_le_one.mp hcard
          ext j; simp only [Finset.mem_singleton]
          exact ⟨fun hj ↦ h j hj i hi, fun hj ↦ hj ▸ hi⟩
        rw [hseq, Finset.sum_singleton] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right i.2
      · -- Pick `j ∈ s` with `j ≠ i`; apply `H - (-2 * j) • id` to kill `g j • u j`!
        obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
          by_contra hall
          push Not at hall
          have hsub : s ⊆ {i} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
          exact hcard ((Finset.card_le_card hsub).trans (by simp))
        let s' := s.erase j
        let g' : { k : ℕ // u k ≠ 0 } → ℂ := fun p ↦ ((-2 * (p.1 : ℂ)) - (-2 * (j.1 : ℂ))) * g p
        have hsum' : ∑ p ∈ s', g' p • u p.1 = 0 := by
          have hH0 : H (∑ p ∈ s, g p • u p.1) - (-2 * (j.1 : ℂ)) • (∑ p ∈ s, g p • u p.1) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_self]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hH0
          have hterm : ∀ p ∈ s,
              H (g p • u p.1) - (-2 * (j.1 : ℂ)) • (g p • u p.1) = g' p • u p.1 := by
            intro p _
            rw [map_smul, hHu p.1, smul_smul, smul_smul, ← sub_smul]
            congr 1
            dsimp only [g']
            ring
          rw [Finset.sum_congr rfl hterm] at hH0
          have hj0 : g' j • u j.1 = 0 := by simp [g']
          rw [← Finset.add_sum_erase s _ hj, hj0, zero_add] at hH0
          exact hH0
        have hcard' : s'.card < n := by
          rw [← hs]; exact Finset.card_erase_lt_of_mem hj
        have hgi' : g' i = 0 := ih s'.card hcard' s' g' hsum' rfl i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        have hdiff : ((-2 * (i.1 : ℂ)) - (-2 * (j.1 : ℂ))) ≠ 0 := by
          intro h0
          have heq : (i.1 : ℂ) = (j.1 : ℂ) := by linear_combination -h0 / 2
          have hnat : i.1 = j.1 := by exact_mod_cast heq
          exact hji (Subtype.ext hnat.symm)
        exact (mul_eq_zero.mp hgi').resolve_left hdiff
  have hsetfin : ({ k : ℕ | u k ≠ 0 }).Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ W + 1)
    let f : t → { k : ℕ // u k ≠ 0 } := fun x ↦ ⟨x.1, ht_sub x.2⟩
    have hf_inj : Function.Injective f :=
      fun x y hxy ↦ Subtype.ext (congr_arg (fun z : { k : ℕ // u k ≠ 0 } ↦ z.1) hxy)
    have hlin_t : LinearIndependent ℂ (fun x : t ↦ u x.1) := hlin.comp f hf_inj
    have hle := hlin_t.fintype_card_le_finrank
    rw [Fintype.card_coe, ht_card] at hle
    omega
  by_contra hFv
  have h1mem : (1 : ℕ) ∈ hsetfin.toFinset := by
    simp [u, hFv]
  let m : ℕ := hsetfin.toFinset.max' ⟨1, h1mem⟩
  have hm_mem : m ∈ hsetfin.toFinset := Finset.max'_mem _ _
  have hm_ge : 1 ≤ m := Finset.le_max' _ 1 h1mem
  have hm_ne : u m ≠ 0 := by simpa using hm_mem
  have hm1_zero : u (m + 1) = 0 := by
    by_contra hne
    have hmem : m + 1 ∈ hsetfin.toFinset := by simpa using hne
    have hle : m + 1 ≤ m := Finset.le_max' _ (m + 1) hmem
    omega
  have hEm1 := hEu m
  rw [hm1_zero, map_zero] at hEm1
  have hcoeff : (-((m : ℂ) * ((m : ℂ) + 1))) ≠ 0 := by
    have hm_pos : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hm1_pos : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
    exact neg_ne_zero.mpr (mul_ne_zero hm_pos hm1_pos)
  exact hm_ne ((smul_eq_zero.mp hEm1.symm).resolve_left hcoeff)

/-- Product-rule derivative at `t = 0` for `t ↦ tensorAct a b (1 + t X) T` when `X^2 = 0`
(so `(1 + t X)⁻¹ = 1 - t X`). -/
def nilpGL {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X * X = 0) (t : ℂ) :
    Matrix.GeneralLinearGroup ι ℂ where
  val := 1 + t • X
  inv := 1 - t • X
  val_inv := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hX, smul_zero, smul_zero, Matrix.one_mul]
    abel
  inv_val := by
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hX, smul_zero, smul_zero, Matrix.one_mul]
    abel

theorem nilpGL_add {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X * X = 0)
    (t s : ℂ) :
    nilpGL X hX (t + s) = nilpGL X hX s * nilpGL X hX t := by
  ext i j
  change (1 + (t + s) • X) i j = ((1 + s • X) * (1 + t • X)) i j
  have hmul : (1 + s • X) * (1 + t • X) = 1 + (t + s) • X := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hX, smul_zero, smul_zero, Matrix.one_mul,
      add_zero, add_smul]
    abel
  rw [hmul]

theorem hasDerivAt_finset_prod_at_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b : κ → ℂ) :
    HasDerivAt (fun t : ℂ ↦ ∏ r : κ, (a r + t * b r))
      (∑ r : κ, b r * ∏ r' ∈ Finset.univ.erase r, a r') 0 := by
  have h := HasDerivAt.finsetProd (u := Finset.univ)
    (f := fun r (t : ℂ) ↦ a r + t * b r) (f' := b) (x := (0 : ℂ))
    (fun r _ ↦ by
      have hd : HasDerivAt (fun t : ℂ ↦ a r + t * b r) (0 + 1 * b r) 0 :=
        (hasDerivAt_const (0 : ℂ) (a r)).add ((hasDerivAt_id (0 : ℂ)).mul_const (b r))
      simpa using hd)
  convert h using 1
  · funext t; simp [Finset.prod_apply]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]

theorem hasDerivAt_tensorAct_nilpGL_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℕ) (X : Matrix ι ι ℂ) (hX : X * X = 0) (T : TensorSpace ι a b)
    (IJ : (Fin a → ι) × (Fin b → ι)) :
    HasDerivAt (fun t : ℂ ↦ tensorAct a b (nilpGL X hX t) T IJ)
      (tensorLieAct a b X T IJ) 0 := by
  unfold tensorAct
  have hsum : HasDerivAt
      (fun t : ℂ ↦ ∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
        (∏ r : Fin a, ((1 : Matrix ι ι ℂ) (IJ.1 r) (I' r) + t * X (IJ.1 r) (I' r))) *
        (∏ s : Fin b, ((1 : Matrix ι ι ℂ) (J' s) (IJ.2 s) + t * (-X (J' s) (IJ.2 s)))) *
        T (I', J'))
      (∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
        ((∑ r : Fin a, X (IJ.1 r) (I' r) *
            ∏ r' ∈ Finset.univ.erase r, (1 : Matrix ι ι ℂ) (IJ.1 r') (I' r')) *
          (∏ s : Fin b, (1 : Matrix ι ι ℂ) (J' s) (IJ.2 s)) +
          (∏ r : Fin a, (1 : Matrix ι ι ℂ) (IJ.1 r) (I' r)) *
          (∑ s : Fin b, (-X (J' s) (IJ.2 s)) *
            ∏ s' ∈ Finset.univ.erase s, (1 : Matrix ι ι ℂ) (J' s') (IJ.2 s'))) *
        T (I', J')) 0 := by
    refine HasDerivAt.fun_sum fun I' _ ↦
      HasDerivAt.fun_sum fun J' _ ↦ ?_
    have h1 := hasDerivAt_finset_prod_at_zero
      (fun r : Fin a ↦ (1 : Matrix ι ι ℂ) (IJ.1 r) (I' r))
      (fun r : Fin a ↦ X (IJ.1 r) (I' r))
    have h2 := hasDerivAt_finset_prod_at_zero
      (fun s : Fin b ↦ (1 : Matrix ι ι ℂ) (J' s) (IJ.2 s))
      (fun s : Fin b ↦ -X (J' s) (IJ.2 s))
    have hmul := (h1.mul h2).mul_const (T (I', J'))
    simpa [zero_mul, add_zero] using hmul
  have hfun_eq : (fun t : ℂ ↦ ∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
      (∏ r : Fin a, (nilpGL X hX t : Matrix ι ι ℂ) (IJ.1 r) (I' r)) *
      (∏ s : Fin b, (((nilpGL X hX t)⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J' s) (IJ.2 s)) *
      T (I', J')) =
      (fun t : ℂ ↦ ∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
        (∏ r : Fin a, ((1 : Matrix ι ι ℂ) (IJ.1 r) (I' r) + t * X (IJ.1 r) (I' r))) *
        (∏ s : Fin b, ((1 : Matrix ι ι ℂ) (J' s) (IJ.2 s) + t * (-X (J' s) (IJ.2 s)))) *
        T (I', J')) := by
    funext t
    refine Finset.sum_congr rfl fun I' _ ↦ Finset.sum_congr rfl fun J' _ ↦ ?_
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl
    · refine Finset.prod_congr rfl fun r _ ↦ by simp [nilpGL]
    · refine Finset.prod_congr rfl fun s _ ↦ by
        change ((1 - t • X) (J' s) (IJ.2 s)) = (1 : Matrix ι ι ℂ) (J' s) (IJ.2 s) + t * (-X (J' s) (IJ.2 s))
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  rw [hfun_eq]
  convert hsum using 1
  have hdelta_full_a : ∀ I' : Fin a → ι,
      (∏ r : Fin a, (1 : Matrix ι ι ℂ) (IJ.1 r) (I' r)) = if I' = IJ.1 then 1 else 0 := by
    intro I'
    by_cases h : I' = IJ.1
    · subst h; simp
    · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, IJ.1 r₀ ≠ I' r₀ := by
        by_contra hall; push Not at hall; exact h (funext fun r ↦ (hall r).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (Matrix.one_apply_ne hr₀)
  have hdelta_full_b : ∀ J' : Fin b → ι,
      (∏ s : Fin b, (1 : Matrix ι ι ℂ) (J' s) (IJ.2 s)) = if J' = IJ.2 then 1 else 0 := by
    intro J'
    by_cases h : J' = IJ.2
    · subst h; simp
    · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
      obtain ⟨s₀, hs₀⟩ : ∃ s₀, J' s₀ ≠ IJ.2 s₀ := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (Matrix.one_apply_ne hs₀)
  have hdelta_erase_a : ∀ (r : Fin a) (I' : Fin a → ι),
      (∏ r' ∈ Finset.univ.erase r, (1 : Matrix ι ι ℂ) (IJ.1 r') (I' r')) =
        if I' = Function.update IJ.1 r (I' r) then 1 else 0 := by
    intro r I'
    by_cases h : I' = Function.update IJ.1 r (I' r)
    · rw [ite_eq_left_iff.mpr (fun hne ↦ (hne h).elim)]
      refine Finset.prod_eq_one fun r' hr' ↦ ?_
      have hne : r' ≠ r := (Finset.mem_erase.mp hr').1
      have heq : I' r' = IJ.1 r' := by
        simpa [Function.update_of_ne hne] using congr_fun h r'
      rw [heq, Matrix.one_apply_eq]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
      obtain ⟨r', hr'ne, hval⟩ : ∃ r', r' ≠ r ∧ IJ.1 r' ≠ I' r' := by
        by_contra hall; push Not at hall
        apply h; funext r'
        by_cases hrr : r' = r
        · subst hrr; simp
        · simp [Function.update_of_ne hrr, (hall r' hrr).symm]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr'ne, Finset.mem_univ r'⟩)
        (Matrix.one_apply_ne hval)
  have hdelta_erase_b : ∀ (s : Fin b) (J' : Fin b → ι),
      (∏ s' ∈ Finset.univ.erase s, (1 : Matrix ι ι ℂ) (J' s') (IJ.2 s')) =
        if J' = Function.update IJ.2 s (J' s) then 1 else 0 := by
    intro s J'
    by_cases h : J' = Function.update IJ.2 s (J' s)
    · rw [ite_eq_left_iff.mpr (fun hne ↦ (hne h).elim)]
      refine Finset.prod_eq_one fun s' hs' ↦ ?_
      have hne : s' ≠ s := (Finset.mem_erase.mp hs').1
      have heq : J' s' = IJ.2 s' := by
        simpa [Function.update_of_ne hne] using congr_fun h s'
      rw [heq, Matrix.one_apply_eq]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
      obtain ⟨s', hs'ne, hval⟩ : ∃ s', s' ≠ s ∧ J' s' ≠ IJ.2 s' := by
        by_contra hall; push Not at hall
        apply h; funext s'
        by_cases hss : s' = s
        · subst hss; simp
        · simp [Function.update_of_ne hss, hall s' hss]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs'ne, Finset.mem_univ s'⟩)
        (Matrix.one_apply_ne hval)
  simp_rw [hdelta_full_a, hdelta_full_b, hdelta_erase_a, hdelta_erase_b, add_mul,
    Finset.sum_add_distrib]
  unfold tensorLieAct
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
    covSlot, conSlot, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · -- Covariant part
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin a → ι)))]
    symm
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfib := (Fintype.sum_fiberwise (fun I' : Fin a → ι ↦ I' r)
      (fun I' : Fin a → ι ↦
        if I' = Function.update IJ.1 r (I' r) then X (IJ.1 r) (I' r) * T (I', IJ.2) else 0)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (⟨Function.update IJ.1 r k, by simp⟩ : { I' : Fin a → ι // I' r = k })]
    · simp
    · intro ⟨I', hI'k⟩ _ hne
      have hnot : I' ≠ Function.update IJ.1 r (I' r) := by
        intro heq; apply hne; exact Subtype.ext (heq.trans (by rw [hI'k]))
      simp [hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Contravariant part
    have hcollapse : (∑ I' : Fin a → ι, ∑ J' : Fin b → ι,
        (if I' = IJ.1 then 1 else 0) *
          (∑ s : Fin b, -X (J' s) (IJ.2 s) * if J' = Function.update IJ.2 s (J' s) then 1 else 0) *
          T (I', J')) =
        -(∑ s : Fin b, ∑ J' : Fin b → ι,
          if J' = Function.update IJ.2 s (J' s) then X (J' s) (IJ.2 s) * T (IJ.1, J') else 0) := by
      rw [Finset.sum_comm]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_mul, neg_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J' _ ↦ ?_
      split_ifs <;> ring
    rw [hcollapse, Finset.sum_neg_distrib]
    congr 1
    symm
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfib := (Fintype.sum_fiberwise (fun J' : Fin b → ι ↦ J' s)
      (fun J' : Fin b → ι ↦
        if J' = Function.update IJ.2 s (J' s) then X (J' s) (IJ.2 s) * T (IJ.1, J') else 0)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (⟨Function.update IJ.2 s k, by simp⟩ : { J' : Fin b → ι // J' s = k })]
    · simp
    · intro ⟨J', hJ'k⟩ _ hne
      have hnot : J' ≠ Function.update IJ.2 s (J' s) := by
        intro heq; apply hne; exact Subtype.ext (heq.trans (by rw [hJ'k]))
      simp [hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem hasDerivAt_tensorAct_nilpGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℕ) (X : Matrix ι ι ℂ) (hX : X * X = 0) (T : TensorSpace ι a b)
    (IJ : (Fin a → ι) × (Fin b → ι)) (t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ tensorAct a b (nilpGL X hX s) T IJ)
      (tensorLieAct a b X (tensorAct a b (nilpGL X hX t) T) IJ) t := by
  let shift : ℂ → ℂ := fun s ↦ s - t
  have hsub : HasDerivAt shift 1 t := (hasDerivAt_id' t).sub_const t
  have h0 : HasDerivAt (fun u : ℂ ↦ tensorAct a b (nilpGL X hX u) (tensorAct a b (nilpGL X hX t) T) IJ)
      (tensorLieAct a b X (tensorAct a b (nilpGL X hX t) T) IJ) (shift t) := by
    simpa [shift, sub_self] using
      hasDerivAt_tensorAct_nilpGL_zero a b X hX (tensorAct a b (nilpGL X hX t) T) IJ
  have hshift := h0.comp t hsub
  simp only [mul_one] at hshift
  refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  change tensorAct a b (nilpGL X hX s) T IJ =
    tensorAct a b (nilpGL X hX (s - t)) (tensorAct a b (nilpGL X hX t) T) IJ
  rw [← tensorAct_mul, ← nilpGL_add, add_sub_cancel]

/-- Derivative at `t = 1` of `tensorAct a b (diagSL2 t) T` is `tensorLieAct a b H2 T`. -/
theorem hasDerivAt_tensorAct_diagSL2_one (a b : ℕ) (T : TensorSpace (Fin 2) a b)
    (IJ : (Fin a → Fin 2) × (Fin b → Fin 2)) :
    HasDerivAt (fun t : ℂ ↦
      if h : t ≠ 0 then tensorAct a b (diagSL2 (Units.mk0 t h)) T IJ else 0)
      (tensorLieAct a b H2 T IJ) 1 := by
  let wgt : ℤ :=
    (∑ r : Fin a, if IJ.1 r = 0 then (1 : ℤ) else -1) -
    (∑ s : Fin b, if IJ.2 s = 0 then (1 : ℤ) else -1)
  have hprod_zpow : ∀ {κ : Type} [DecidableEq κ] (s : Finset κ) (t : ℂ), t ≠ 0 →
      ∀ (e : κ → ℤ), (∏ x ∈ s, t ^ e x) = t ^ (∑ x ∈ s, e x) := by
    intro κ _ s t ht e
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht]
  have hev : (fun t : ℂ ↦
      if h : t ≠ 0 then tensorAct a b (diagSL2 (Units.mk0 t h)) T IJ else 0) =ᶠ[nhds (1 : ℂ)]
      fun t : ℂ ↦ t ^ wgt * T IJ := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with t ht
    split_ifs
    unfold tensorAct
    have hcov : ∀ I' : Fin a → Fin 2,
        (∏ r : Fin a, (diagSL2 (Units.mk0 t ht) : Matrix (Fin 2) (Fin 2) ℂ) (IJ.1 r) (I' r)) =
          if I' = IJ.1 then t ^ (∑ r : Fin a, if IJ.1 r = 0 then (1 : ℤ) else -1) else 0 := by
      intro I'
      by_cases hI : I' = IJ.1
      · subst hI
        simp only [↓reduceIte]
        have hfac : ∀ r : Fin a,
            (diagSL2 (Units.mk0 t ht) : Matrix (Fin 2) (Fin 2) ℂ) (IJ.1 r) (IJ.1 r) =
              t ^ (if IJ.1 r = 0 then (1 : ℤ) else -1) := by
          intro r
          generalize hidx : IJ.1 r = idx
          fin_cases idx <;> simp [diagSL2]
        simp_rw [hfac]
        exact hprod_zpow Finset.univ t ht _
      · simp only [hI, ↓reduceIte]
        obtain ⟨r₀, hr₀⟩ : ∃ r₀, IJ.1 r₀ ≠ I' r₀ := by
          by_contra hall; push Not at hall; exact hI (funext fun r ↦ (hall r).symm)
        refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        generalize h1 : IJ.1 r₀ = idx1 at hr₀ ⊢
        generalize h2 : I' r₀ = idx2 at hr₀ ⊢
        fin_cases idx1 <;> fin_cases idx2 <;> simp_all [diagSL2]
    have hcon : ∀ J' : Fin b → Fin 2,
        (∏ s : Fin b, (((diagSL2 (Units.mk0 t ht))⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) (J' s) (IJ.2 s)) =
          if J' = IJ.2 then t ^ (-(∑ s : Fin b, if IJ.2 s = 0 then (1 : ℤ) else -1)) else 0 := by
      intro J'
      by_cases hJ : J' = IJ.2
      · subst hJ
        simp only [↓reduceIte]
        have hfac : ∀ s : Fin b,
            (((diagSL2 (Units.mk0 t ht))⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) (IJ.2 s) (IJ.2 s) =
              t ^ (-(if IJ.2 s = 0 then (1 : ℤ) else -1)) := by
          intro s
          generalize hidx : IJ.2 s = idx
          fin_cases idx <;> simp [diagSL2]
        simp_rw [hfac, ← Finset.sum_neg_distrib]
        exact hprod_zpow Finset.univ t ht _
      · simp only [hJ, ↓reduceIte]
        obtain ⟨s₀, hs₀⟩ : ∃ s₀, J' s₀ ≠ IJ.2 s₀ := by
          by_contra hall; push Not at hall; exact hJ (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
        generalize h1 : J' s₀ = idx1 at hs₀ ⊢
        generalize h2 : IJ.2 s₀ = idx2 at hs₀ ⊢
        fin_cases idx1 <;> fin_cases idx2 <;> simp_all [diagSL2]
    simp_rw [hcov, hcon]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← zpow_add₀ ht]
    rfl
  have hderiv : HasDerivAt (fun t : ℂ ↦ t ^ wgt * T IJ) ((wgt : ℂ) * T IJ) 1 := by
    have hd := (hasDerivAt_zpow wgt (1 : ℂ) (Or.inl one_ne_zero)).mul_const (T IJ)
    simpa [one_zpow, mul_one] using hd
  have hlie : tensorLieAct a b H2 T IJ = (wgt : ℂ) * T IJ := by
    unfold tensorLieAct
    simp only [LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
      covSlot, conSlot, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]
    have hcov_r : ∀ r : Fin a,
        H2 (IJ.1 r) 0 * T (Function.update IJ.1 r 0, IJ.2) +
        H2 (IJ.1 r) 1 * T (Function.update IJ.1 r 1, IJ.2) =
        ((if IJ.1 r = 0 then (1 : ℤ) else -1 : ℤ) : ℂ) * T IJ := by
      intro r
      rcases IJ with ⟨I, J⟩
      dsimp only
      have hfin : I r = 0 ∨ I r = 1 := by
        generalize hidx : I r = idx; fin_cases idx <;> simp
      rcases hfin with h0 | h1
      · have hupd : Function.update I r 0 = I := by rw [← h0, Function.update_eq_self]
        simp [H2, h0, hupd]
      · have hupd : Function.update I r 1 = I := by rw [← h1, Function.update_eq_self]
        simp [H2, h1, hupd]
    have hcon_s : ∀ s : Fin b,
        -(H2 0 (IJ.2 s) * T (IJ.1, Function.update IJ.2 s 0) +
          H2 1 (IJ.2 s) * T (IJ.1, Function.update IJ.2 s 1)) =
        -((if IJ.2 s = 0 then (1 : ℤ) else -1 : ℤ) : ℂ) * T IJ := by
      intro s
      rcases IJ with ⟨I, J⟩
      dsimp only
      have hfin : J s = 0 ∨ J s = 1 := by
        generalize hidx : J s = idx; fin_cases idx <;> simp
      rcases hfin with h0 | h1
      · have hupd : Function.update J s 0 = J := by rw [← h0, Function.update_eq_self]
        simp [H2, h0, hupd]
      · have hupd : Function.update J s 1 = J := by rw [← h1, Function.update_eq_self]
        simp [H2, h1, hupd]
    simp_rw [hcov_r, hcon_s]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    congr 1
    simp only [Finset.sum_neg_distrib, ← sub_eq_add_neg, wgt]
    push_cast
    rfl
  rw [hlie]
  exact hderiv.congr_of_eventuallyEq hev

/-- **Highest-Weight Invariance Lemma for `SL_2` on Tensor Powers:**
Any tensor `T ∈ TensorSpace (Fin 2) a b` fixed by the upper-triangular Borel `upperTriangularSL2`
is fixed by ALL of `SL_2(ℂ)`! -/
theorem SL2_fixes_of_upperTriangularSL2_fixes {a b : ℕ} (T : TensorSpace (Fin 2) a b)
    (hB : ∀ g ∈ upperTriangularSL2, tensorAct a b g T = T) :
    ∀ g ∈ SL2, tensorAct a b g T = T := by
  have hE2_sq : E2 * E2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2, Matrix.mul_apply, Fin.sum_univ_two]
  have hF2_sq : F2 * F2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F2, Matrix.mul_apply, Fin.sum_univ_two]
  have hE_eq : ∀ t : ℂ, nilpGL E2 hE2_sq t = unip2 t := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilpGL, E2, unip2]
  have hF_eq : ∀ t : ℂ, nilpGL F2 hF2_sq t = lowerUnip2 t := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilpGL, F2, lowerUnip2]
  -- Step 1: `E2` kills `T` (from `unip2 t ∈ upperTriangularSL2`).
  have hET : tensorLieAct a b E2 T = 0 := by
    funext IJ
    have hd := hasDerivAt_tensorAct_nilpGL_zero a b E2 hE2_sq T IJ
    have hconst : (fun t : ℂ ↦ tensorAct a b (nilpGL E2 hE2_sq t) T IJ) = fun _ ↦ T IJ := by
      funext t
      rw [hE_eq t, hB (unip2 t) ⟨by simp [unip2], by
        change (unip2 t : Matrix (Fin 2) (Fin 2) ℂ).det = 1
        simp [unip2, Matrix.det_fin_two]⟩]
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const 0 (T IJ))
  -- Step 2: `H2` kills `T` (from `diagSL2 t ∈ upperTriangularSL2`).
  have hHT : tensorLieAct a b H2 T = 0 := by
    funext IJ
    have hd := hasDerivAt_tensorAct_diagSL2_one a b T IJ
    have hev : (fun t : ℂ ↦ if h : t ≠ 0 then tensorAct a b (diagSL2 (Units.mk0 t h)) T IJ else 0) =ᶠ[nhds (1 : ℂ)]
        fun _ ↦ T IJ := by
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with t ht
      split_ifs
      rw [hB (diagSL2 (Units.mk0 t ht)) ⟨by simp [diagSL2], by
        change (diagSL2 (Units.mk0 t ht) : Matrix (Fin 2) (Fin 2) ℂ).det = 1
        simp [diagSL2, Matrix.det_fin_two, ht]⟩]
    exact hd.unique ((hasDerivAt_const (1 : ℂ) (T IJ)).congr_of_eventuallyEq hev)
  -- Step 3: By the finite-dimensional `sl_2` lemma, `F2` kills `T`!
  have hFT : tensorLieAct a b F2 T = 0 := by
    refine sl2_F_eq_zero_of_H_E_zero
      (tensorLieAct a b H2) (tensorLieAct a b E2) (tensorLieAct a b F2) ?_ ?_ hHT hET
    · rw [tensorLieAct_commutator, H2_F2_comm, tensorLieAct_smul]
    · rw [tensorLieAct_commutator, E2_F2_comm]
  -- Step 4: Since `F2` kills `T`, `t ↦ lowerUnip2 t · T` has derivative `0` everywhere!
  -- Wait: `d/dt (nilpGL F2 t · T) = tensorLieAct F2 (nilpGL F2 t · T) = nilpGL F2 t · (tensorLieAct F2 T) = 0`!
  -- Even simpler: `nilpGL F2 (t + s) = nilpGL F2 t * nilpGL F2 s`, so
  -- `d/ds|_{s=0} (nilpGL F2 t · (nilpGL F2 s · T)) = nilpGL F2 t · (d/ds|_{s=0} nilpGL F2 s · T) = 0`!
  have hlower : ∀ t : ℂ, tensorAct a b (lowerUnip2 t) T = T := by
    intro t
    funext IJ
    have hd_zero : ∀ s : ℂ, HasDerivAt (fun u : ℂ ↦ tensorAct a b (nilpGL F2 hF2_sq u) T IJ) 0 s := by
      intro s
      -- Write `tensorAct (nilpGL F2 u) T = tensorAct (nilpGL F2 s) (tensorAct (nilpGL F2 (u - s)) T)`!
      let g := nilpGL F2 hF2_sq s
      have hlin : ∀ u : ℂ, tensorAct a b (nilpGL F2 hF2_sq u) T IJ =
          ∑ I' : Fin a → Fin 2, ∑ J' : Fin b → Fin 2,
            (∏ r : Fin a, (g : Matrix (Fin 2) (Fin 2) ℂ) (IJ.1 r) (I' r)) *
            (∏ q : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) (J' q) (IJ.2 q)) *
            tensorAct a b (nilpGL F2 hF2_sq (u - s)) T (I', J') := by
        intro u
        have hmul : nilpGL F2 hF2_sq u = g * nilpGL F2 hF2_sq (u - s) := by
          have := nilpGL_add F2 hF2_sq (u - s) s
          simpa [sub_add_cancel, g] using this
        rw [hmul, tensorAct_mul]
        rfl
      have hderiv_at_s : HasDerivAt
          (fun u : ℂ ↦ ∑ I' : Fin a → Fin 2, ∑ J' : Fin b → Fin 2,
            (∏ r : Fin a, (g : Matrix (Fin 2) (Fin 2) ℂ) (IJ.1 r) (I' r)) *
            (∏ q : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) (J' q) (IJ.2 q)) *
            tensorAct a b (nilpGL F2 hF2_sq (u - s)) T (I', J')) 0 s := by
        have hsum : HasDerivAt
            (fun u : ℂ ↦ ∑ I' : Fin a → Fin 2, ∑ J' : Fin b → Fin 2,
              (∏ r : Fin a, (g : Matrix (Fin 2) (Fin 2) ℂ) (IJ.1 r) (I' r)) *
              (∏ q : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) (J' q) (IJ.2 q)) *
              tensorAct a b (nilpGL F2 hF2_sq (u - s)) T (I', J'))
            (∑ I' : Fin a → Fin 2, ∑ J' : Fin b → Fin 2,
              ((∏ r : Fin a, (g : Matrix (Fin 2) (Fin 2) ℂ) (IJ.1 r) (I' r)) *
              (∏ q : Fin b, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) (J' q) (IJ.2 q))) *
              0) s := by
          refine HasDerivAt.fun_sum fun I' _ ↦
            HasDerivAt.fun_sum fun J' _ ↦ ?_
          let shift : ℂ → ℂ := fun u ↦ u - s
          have hsub : HasDerivAt shift 1 s := (hasDerivAt_id' s).sub_const s
          have h0 : HasDerivAt (fun u : ℂ ↦ tensorAct a b (nilpGL F2 hF2_sq u) T (I', J')) 0
              (shift s) := by
            have := hasDerivAt_tensorAct_nilpGL_zero a b F2 hF2_sq T (I', J')
            rw [hFT] at this
            simpa [shift, sub_self] using this
          have hc := h0.comp s hsub
          simp only [mul_one] at hc
          exact hc.const_mul _
        simpa using hsum
      exact hderiv_at_s.congr_of_eventuallyEq (Filter.Eventually.of_forall hlin)
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd_zero s).differentiableAt)
      (fun s ↦ (hd_zero s).deriv) t 0
    have h0 : nilpGL F2 hF2_sq 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nilpGL]
    rw [← hF_eq t, hconst, h0, tensorAct_one]
  -- Step 5: Apply `SL2_le_of_upper_and_lower` to the stabilizer of `T`!
  let stabT : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
    { carrier := { g | tensorAct a b g T = T }
      one_mem' := tensorAct_one a b T
      mul_mem' := fun {g h} hg hh ↦ by
        change tensorAct a b (g * h) T = T; rw [tensorAct_mul, hh, hg]
      inv_mem' := fun {g} hg ↦ by
        change tensorAct a b g⁻¹ T = T
        have h1 := congr_arg (tensorAct a b g⁻¹) hg
        rw [← tensorAct_mul, inv_mul_cancel, tensorAct_one] at h1
        exact h1.symm }
  exact SL2_le_of_upper_and_lower (G := stabT) hB hlower

/-- The determinant alternating 2-form `e₀* ∧ e₁*` in `T^{0,2}(ℚ²)`. -/
def detTensor2 : RatTensor (Fin 2) 0 2 :=
  fun IJ ↦ if IJ.2 0 = 0 ∧ IJ.2 1 = 1 then 1 else if IJ.2 0 = 1 ∧ IJ.2 1 = 0 then -1 else 0

theorem mem_tensorStabilizer_detTensor2_iff (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    g ∈ tensorStabilizer detTensor2 ↔ g ∈ SL2 := by
  have heval : ∀ (j₀ j₁ : Fin 2),
      tensorAct 0 2 g (ratTensorToComplex detTensor2) (Fin.elim0, ![j₀, j₁]) =
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 j₀ *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 j₁ -
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 j₀ *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 j₁ := by
    intro j₀ j₁
    unfold tensorAct ratTensorToComplex detTensor2
    have hsum0 : ∀ f : (Fin 0 → Fin 2) → ℂ, (∑ I' : Fin 0 → Fin 2, f I') = f Fin.elim0 := by
      intro f
      rw [Finset.sum_eq_single Fin.elim0]
      · intro b _ hb; exact (hb (funext fun i ↦ Fin.elim0 i)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum0]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    -- Expand sum over `J' : Fin 2 → Fin 2` (4 terms)
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  constructor
  · intro hg
    have h01 := congr_fun hg (Fin.elim0, ![(0 : Fin 2), 1])
    rw [heval 0 1] at h01
    have hdetinv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [ratTensorToComplex, detTensor2, Matrix.cons_val_zero, Matrix.cons_val_one,
        and_self, ↓reduceIte, Rat.cast_one] at h01
      linear_combination h01
    have hdet1 : (g⁻¹.det : ℂ) = 1 := hdetinv
    change (g.det : ℂ) = 1
    have hmul : (g.det : ℂ) * (g⁻¹.det : ℂ) = 1 := Units.mul_inv g.det
    rw [hdet1, mul_one] at hmul
    exact hmul
  · intro hg
    have hdetinv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      have h1 : (g.det : ℂ) = 1 := hg
      have hmul : (g.det : ℂ) * (g⁻¹.det : ℂ) = 1 := Units.mul_inv g.det
      rw [h1, one_mul] at hmul
      exact hmul
    funext ⟨I, J⟩
    have hI : I = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    have hJ : J = ![J 0, J 1] := by ext i; fin_cases i <;> rfl
    rw [hI, hJ, heval (J 0) (J 1)]
    rw [Matrix.det_fin_two] at hdetinv
    have hJ0 : J 0 = 0 ∨ J 0 = 1 := by generalize h : J 0 = x; fin_cases x <;> simp
    have hJ1 : J 1 = 0 ∨ J 1 = 1 := by generalize h : J 1 = x; fin_cases x <;> simp
    rcases hJ0 with h0 | h0 <;> rcases hJ1 with h1 | h1 <;> rw [h0, h1]
    · simp [ratTensorToComplex, detTensor2]; ring
    · simp only [ratTensorToComplex, detTensor2, Matrix.cons_val_zero, Matrix.cons_val_one,
        and_self, ↓reduceIte, Rat.cast_one]
      linear_combination hdetinv
    · simp only [ratTensorToComplex, detTensor2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceEq, and_self, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
      linear_combination -hdetinv
    · simp [ratTensorToComplex, detTensor2]; ring

/-- **the paper §1.2 Main Counterexample (Unconditional, Zero Axioms, Zero Hypotheses):**
For the rank-2 irrational mixed Hodge structure (`sec12IrrationalMHS`), the untwisted pointwise
tensor stabilizer `P` equals `SL_2(ℂ)`, strictly larger than `M = upperTriangularSL2`, and fails
to preserve the weight filtration `W_*`! -/
theorem sec12IrrationalMHS_untwistedStab_eq_SL2 :
    untwistedTensorStabilizer vec2RatBasis sec12IrrationalMHS = SL2 := by
  apply le_antisymm
  · -- `P ≤ SL_2` via `detTensor2`, which is a rational Hodge tensor!
    have hdet_hodge : IsRationalHodgeTensor vec2RatBasis sec12IrrationalMHS detTensor2 := by
      rw [isRationalHodgeTensor_iff_MT_le, sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2]
      intro g hg
      rw [mem_tensorStabilizer_detTensor2_iff]
      exact hg.2
    intro g hg
    rw [← mem_tensorStabilizer_detTensor2_iff]
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp
      (Subgroup.mem_iInf.mp hg 0) 2) detTensor2) hdet_hodge
  · -- `SL_2 ≤ P` via `SL2_fixes_of_upperTriangularSL2_fixes`!
    intro g hg
    refine Subgroup.mem_iInf.mpr fun a ↦ Subgroup.mem_iInf.mpr fun b ↦
      Subgroup.mem_iInf.mpr fun T ↦ Subgroup.mem_iInf.mpr fun hT ↦ ?_
    rw [isRationalHodgeTensor_iff_MT_le, sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2] at hT
    exact SL2_fixes_of_upperTriangularSL2_fixes (ratTensorToComplex T) (fun b hb ↦ hT hb) g hg

theorem sec12IrrationalMHS_untwistedStab_ne_MT :
    untwistedTensorStabilizer vec2RatBasis sec12IrrationalMHS ≠
      tannakianMumfordTateGroup vec2RatBasis sec12IrrationalMHS := by
  rw [sec12IrrationalMHS_untwistedStab_eq_SL2, sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2]
  intro heq
  have hmem : lowerUnip2 1 ∈ SL2 := by
    change (lowerUnip2 1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    simp [lowerUnip2, Matrix.det_fin_two]
  rw [heq] at hmem
  have h10 : (lowerUnip2 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hmem.1
  simp [lowerUnip2] at h10

theorem sec12IrrationalMHS_untwistedStab_not_preservesWeight :
    ¬ PreservesWeightFiltration vec2RatBasis sec12IrrationalMHS
        (untwistedTensorStabilizer vec2RatBasis sec12IrrationalMHS) := by
  rw [sec12IrrationalMHS_untwistedStab_eq_SL2]
  intro hpres
  have hmem : lowerUnip2 1 ∈ SL2 := by
    change (lowerUnip2 1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    simp [lowerUnip2, Matrix.det_fin_two]
  have hcb : complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis =
      Pi.basisFun ℂ (Fin 2) := by
    ext j k
    change (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis j) k =
      Pi.basisFun ℂ (Fin 2) j k
    rw [vec2_complexBasis_apply]; simp
  have hv0_W : v0_12 ∈ (sec12IrrationalMHS.WC (-2)).map
      (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis).equivFun.toLinearMap := by
    refine ⟨v0_12, ?_, by rw [hcb]; simp⟩
    change v0_12 ∈ rationalToComplexSubmodule isBaseChange_vec2IntToRat
      isBaseChange_vec2IntToComplex (WQ12 (-2))
    rw [isHodgeBigrading_12.rationalToComplexSubmodule_eq_iSup (-2)]
    exact Submodule.mem_iSup_of_mem ((-1 : ℤ), (-1 : ℤ))
      (Submodule.mem_iSup_of_mem (by omega)
        (by simp [I12]))
  have himg := hpres (lowerUnip2 1) hmem (-2) v0_12 hv0_W
  rcases himg with ⟨x, hxW, hxEq⟩
  have hxspan : x ∈ Submodule.span ℂ {v0_12} := by
    change x ∈ rationalToComplexSubmodule isBaseChange_vec2IntToRat
      isBaseChange_vec2IntToComplex (WQ12 (-2)) at hxW
    rw [isHodgeBigrading_12.rationalToComplexSubmodule_eq_iSup (-2)] at hxW
    have hle : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 ≤ -2), I12 pq) ≤ Submodule.span ℂ {v0_12} := by
      refine iSup₂_le fun pq hpq ↦ ?_
      unfold I12
      by_cases hA : pq = (-1, -1)
      · simp [hA]
      · by_cases hB : pq = (1, 1)
        · subst hB; omega
        · simp [hA, hB]
    exact hle hxW
  rw [Submodule.mem_span_singleton] at hxspan
  rcases hxspan with ⟨c, rfl⟩
  have h1 := congr_fun hxEq 1
  rw [hcb] at h1
  simp [lowerUnip2, v0_12, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

end Sec12Counterexample

/-! ### 5. the paper §1.2 General Criterion (`P = M ↔ P preserves W_*`) and Tate Adjunction -/

section Sec12CriterionAndTate

/-- Classical algebraic-group Chevalley / quasi-affine character embedding input for the paper §1.2.
Contains ONLY standard published theorems of others:
- **Chevalley's Theorem** (Milne, *Algebraic Groups*, Thm 4.27; `[OAI, Lemma 6.1]`): `M` is the
  stabilizer of a rational line `ℚ · v_M` in a finite-dimensional tensor construction `T_M`, on
  which `deligneBigradingHom(z, w)` acts by a Tate character `(zw)^w`.
- **Quasi-affine character realization** (Milne, *Algebraic Groups*, Prop 4.7 & Thm 4.9): when
  `P` preserves `W_*` and some `W_i` has nonzero total weight `2r` (`r > 0`), both characters
  `det(W_i|_P)^{± 1}` (of Tate weights `± r`) occur on rational lines `ℚ · v_+`, `ℚ · v_-` in
  tensor constructions `T^{a_±, b_±}(V)` on which `P` acts by `χ^{± 1}`.

Zero steps of the paper are assumed here; the paper's weight-zero tensor cancellation
(`v_M^{\otimes r} ⊗ v_∓^{\otimes |w|}`) and line-preservation deduction (`P ≤ M`) are proved
genuinely below. -/
structure Sec12ChevalleyClassicalInput {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ) where
  /-- Chevalley tensor indices `(aM, bM)` and rational generator `vM` whose line stabilizer is `M`. -/
  aM : ℕ
  bM : ℕ
  vM : RatTensor ι aM bM
  wM : ℤ
  vM_ne : ratTensorToComplex vM ≠ 0
  vM_deligne : ∀ z w : ℂˣ,
    tensorAct aM bM (autToGL hℚ hℂ bℚ (deligneBigradingHom mhs (z, w))) (ratTensorToComplex vM) =
      ((z : ℂ) * (w : ℂ)) ^ wM • ratTensorToComplex vM
  vM_lineStab_eq_MT : ∀ g : Matrix.GeneralLinearGroup ι ℂ,
    (∃ c : ℂ, tensorAct aM bM g (ratTensorToComplex vM) = c • ratTensorToComplex vM) →
      g ∈ tannakianMumfordTateGroup bℚ mhs
  /-- When `P` preserves `W_*` and `wM ≠ 0`, Milne's quasi-affine embedding gives a rational
  character line `vC` in some `T^{aC, bC}(V)` with positive Tate weight `r > 0` of sign opposite to `wM`. -/
  charLine :
    PreservesWeightFiltration bℚ mhs (untwistedTensorStabilizer bℚ mhs) →
    wM ≠ 0 →
    ∃ (r : ℕ) (_ : 0 < r) (aC bC : ℕ) (vC : RatTensor ι aC bC)
      (χ : Matrix.GeneralLinearGroup ι ℂ → ℂ),
      ratTensorToComplex vC ≠ 0 ∧
      (∀ g ∈ untwistedTensorStabilizer bℚ mhs,
        tensorAct aC bC g (ratTensorToComplex vC) = χ g • ratTensorToComplex vC) ∧
      (∀ z w : ℂˣ,
        tensorAct aC bC (autToGL hℚ hℂ bℚ (deligneBigradingHom mhs (z, w))) (ratTensorToComplex vC) =
          ((z : ℂ) * (w : ℂ)) ^ (if 0 < wM then -(r : ℤ) else (r : ℤ)) • ratTensorToComplex vC)

/-- Tensor product of two tensors `T₁ ∈ T^{a₁, b₁}` and `T₂ ∈ T^{a₂, b₂}` inside
`T^{a₁ + a₂, b₁ + b₂}`. -/
def tensorProd {ι : Type*} {a₁ b₁ a₂ b₂ : ℕ}
    (T₁ : TensorSpace ι a₁ b₁) (T₂ : TensorSpace ι a₂ b₂) :
    TensorSpace ι (a₁ + a₂) (b₁ + b₂) :=
  fun IJ ↦
    T₁ (fun r ↦ IJ.1 (Fin.castAdd a₂ r), fun s ↦ IJ.2 (Fin.castAdd b₂ s)) *
    T₂ (fun r ↦ IJ.1 (Fin.natAdd a₁ r), fun s ↦ IJ.2 (Fin.natAdd b₁ s))

/-- Rational tensor product `T₁ ⊗ T₂ ∈ RatTensor ι (a₁ + a₂) (b₁ + b₂)`. -/
def ratTensorProd {ι : Type*} {a₁ b₁ a₂ b₂ : ℕ}
    (T₁ : RatTensor ι a₁ b₁) (T₂ : RatTensor ι a₂ b₂) :
    RatTensor ι (a₁ + a₂) (b₁ + b₂) :=
  fun IJ ↦
    T₁ (fun r ↦ IJ.1 (Fin.castAdd a₂ r), fun s ↦ IJ.2 (Fin.castAdd b₂ s)) *
    T₂ (fun r ↦ IJ.1 (Fin.natAdd a₁ r), fun s ↦ IJ.2 (Fin.natAdd b₁ s))

theorem ratTensorToComplex_prod {ι : Type*} {a₁ b₁ a₂ b₂ : ℕ}
    (T₁ : RatTensor ι a₁ b₁) (T₂ : RatTensor ι a₂ b₂) :
    ratTensorToComplex (ratTensorProd T₁ T₂) =
      tensorProd (ratTensorToComplex T₁) (ratTensorToComplex T₂) := by
  funext IJ; simp [ratTensorToComplex, ratTensorProd, tensorProd]

theorem tensorAct_tensorProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a₁ b₁ a₂ b₂ : ℕ} (g : Matrix.GeneralLinearGroup ι ℂ)
    (T₁ : TensorSpace ι a₁ b₁) (T₂ : TensorSpace ι a₂ b₂) :
    tensorAct (a₁ + a₂) (b₁ + b₂) g (tensorProd T₁ T₂) =
      tensorProd (tensorAct a₁ b₁ g T₁) (tensorAct a₂ b₂ g T₂) := by
  funext ⟨I, J⟩
  unfold tensorAct tensorProd
  let ea : (Fin (a₁ + a₂) → ι) ≃ (Fin a₁ → ι) × (Fin a₂ → ι) :=
    { toFun := fun f ↦ (fun r ↦ f (Fin.castAdd a₂ r), fun r ↦ f (Fin.natAdd a₁ r))
      invFun := fun p ↦ Fin.append p.1 p.2
      left_inv := fun f ↦ by
        ext k
        refine Fin.addCases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right]) k
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        ext k <;> simp [Fin.append_left, Fin.append_right] }
  let eb : (Fin (b₁ + b₂) → ι) ≃ (Fin b₁ → ι) × (Fin b₂ → ι) :=
    { toFun := fun f ↦ (fun s ↦ f (Fin.castAdd b₂ s), fun s ↦ f (Fin.natAdd b₁ s))
      invFun := fun p ↦ Fin.append p.1 p.2
      left_inv := fun f ↦ by
        ext k
        refine Fin.addCases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right]) k
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        ext k <;> simp [Fin.append_left, Fin.append_right] }
  rw [← Equiv.sum_comp ea.symm]
  simp_rw [← Equiv.sum_comp eb.symm]
  simp only [Fintype.sum_prod_type, ea, eb, Equiv.coe_fn_symm_mk, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Finset.sum_mul, Finset.mul_sum]
  calc ∑ I₁ : Fin a₁ → ι, ∑ I₂ : Fin a₂ → ι, ∑ J₁ : Fin b₁ → ι, ∑ J₂ : Fin b₂ → ι,
        (((∏ r : Fin a₁, (g : Matrix ι ι ℂ) (I (Fin.castAdd a₂ r)) (I₁ r)) *
          (∏ r : Fin a₂, (g : Matrix ι ι ℂ) (I (Fin.natAdd a₁ r)) (I₂ r))) *
        ((∏ s : Fin b₁, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₁ s) (J (Fin.castAdd b₂ s))) *
          (∏ s : Fin b₂, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₂ s) (J (Fin.natAdd b₁ s))))) *
        (T₁ (I₁, J₁) * T₂ (I₂, J₂))
      = ∑ I₁ : Fin a₁ → ι, ∑ J₁ : Fin b₁ → ι, ∑ I₂ : Fin a₂ → ι, ∑ J₂ : Fin b₂ → ι,
        (((∏ r : Fin a₁, (g : Matrix ι ι ℂ) (I (Fin.castAdd a₂ r)) (I₁ r)) *
          (∏ r : Fin a₂, (g : Matrix ι ι ℂ) (I (Fin.natAdd a₁ r)) (I₂ r))) *
        ((∏ s : Fin b₁, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₁ s) (J (Fin.castAdd b₂ s))) *
          (∏ s : Fin b₂, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₂ s) (J (Fin.natAdd b₁ s))))) *
        (T₁ (I₁, J₁) * T₂ (I₂, J₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I₁ : Fin a₁ → ι, ∑ J₁ : Fin b₁ → ι, ∑ I₂ : Fin a₂ → ι, ∑ J₂ : Fin b₂ → ι,
        (((∏ r : Fin a₁, (g : Matrix ι ι ℂ) (I (Fin.castAdd a₂ r)) (I₁ r)) *
          (∏ s : Fin b₁, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₁ s) (J (Fin.castAdd b₂ s)))) *
          T₁ (I₁, J₁)) *
        (((∏ r : Fin a₂, (g : Matrix ι ι ℂ) (I (Fin.natAdd a₁ r)) (I₂ r)) *
          (∏ s : Fin b₂, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₂ s) (J (Fin.natAdd b₁ s)))) *
          T₂ (I₂, J₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ I₁ : Fin a₁ → ι, ∑ I₂ : Fin a₂ → ι, ∑ J₁ : Fin b₁ → ι, ∑ J₂ : Fin b₂ → ι,
        (((∏ r : Fin a₁, (g : Matrix ι ι ℂ) (I (Fin.castAdd a₂ r)) (I₁ r)) *
          (∏ s : Fin b₁, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₁ s) (J (Fin.castAdd b₂ s)))) *
          T₁ (I₁, J₁)) *
        (((∏ r : Fin a₂, (g : Matrix ι ι ℂ) (I (Fin.natAdd a₁ r)) (I₂ r)) *
          (∏ s : Fin b₂, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₂ s) (J (Fin.natAdd b₁ s)))) *
          T₂ (I₂, J₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I₂ : Fin a₂ → ι, ∑ I₁ : Fin a₁ → ι, ∑ J₁ : Fin b₁ → ι, ∑ J₂ : Fin b₂ → ι,
        (((∏ r : Fin a₁, (g : Matrix ι ι ℂ) (I (Fin.castAdd a₂ r)) (I₁ r)) *
          (∏ s : Fin b₁, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₁ s) (J (Fin.castAdd b₂ s)))) *
          T₁ (I₁, J₁)) *
        (((∏ r : Fin a₂, (g : Matrix ι ι ℂ) (I (Fin.natAdd a₁ r)) (I₂ r)) *
          (∏ s : Fin b₂, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₂ s) (J (Fin.natAdd b₁ s)))) *
          T₂ (I₂, J₂)) :=
          Finset.sum_comm
    _ = ∑ I₂ : Fin a₂ → ι, ∑ I₁ : Fin a₁ → ι, ∑ J₂ : Fin b₂ → ι, ∑ J₁ : Fin b₁ → ι,
        (((∏ r : Fin a₁, (g : Matrix ι ι ℂ) (I (Fin.castAdd a₂ r)) (I₁ r)) *
          (∏ s : Fin b₁, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₁ s) (J (Fin.castAdd b₂ s)))) *
          T₁ (I₁, J₁)) *
        (((∏ r : Fin a₂, (g : Matrix ι ι ℂ) (I (Fin.natAdd a₁ r)) (I₂ r)) *
          (∏ s : Fin b₂, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₂ s) (J (Fin.natAdd b₁ s)))) *
          T₂ (I₂, J₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I₂ : Fin a₂ → ι, ∑ J₂ : Fin b₂ → ι, ∑ I₁ : Fin a₁ → ι, ∑ J₁ : Fin b₁ → ι,
        (((∏ r : Fin a₁, (g : Matrix ι ι ℂ) (I (Fin.castAdd a₂ r)) (I₁ r)) *
          (∏ s : Fin b₁, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₁ s) (J (Fin.castAdd b₂ s)))) *
          T₁ (I₁, J₁)) *
        (((∏ r : Fin a₂, (g : Matrix ι ι ℂ) (I (Fin.natAdd a₁ r)) (I₂ r)) *
          (∏ s : Fin b₂, ((g⁻¹ : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) (J₂ s) (J (Fin.natAdd b₁ s)))) *
          T₂ (I₂, J₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem tensorProd_smul_left {ι : Type*} {a₁ b₁ a₂ b₂ : ℕ} (c : ℂ)
    (T₁ : TensorSpace ι a₁ b₁) (T₂ : TensorSpace ι a₂ b₂) :
    tensorProd (c • T₁) T₂ = c • tensorProd T₁ T₂ := by
  funext IJ; simp [tensorProd]; ring

theorem tensorProd_smul_right {ι : Type*} {a₁ b₁ a₂ b₂ : ℕ} (c : ℂ)
    (T₁ : TensorSpace ι a₁ b₁) (T₂ : TensorSpace ι a₂ b₂) :
    tensorProd T₁ (c • T₂) = c • tensorProd T₁ T₂ := by
  funext IJ; simp [tensorProd]; ring

/-- If `tensorProd T₁ T₂ = c • tensorProd U₁ U₂` and `T₂ ≠ 0`, `U₂ ≠ 0`, then `T₁` is a scalar
multiple of `U₁`! -/
theorem eq_smul_left_of_tensorProd_eq_smul {ι : Type*} {a₁ b₁ a₂ b₂ : ℕ}
    {T₁ U₁ : TensorSpace ι a₁ b₁} {T₂ U₂ : TensorSpace ι a₂ b₂} {c : ℂ}
    (h : tensorProd T₁ T₂ = c • tensorProd U₁ U₂) (hT₂ : T₂ ≠ 0) :
    ∃ lam : ℂ, T₁ = lam • U₁ := by
  obtain ⟨IJ₂, hIJ₂⟩ : ∃ IJ₂, T₂ IJ₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hT₂ (funext hall)
  refine ⟨c * U₂ IJ₂ / T₂ IJ₂, ?_⟩
  funext IJ₁
  have heq := congr_fun h (Fin.append IJ₁.1 IJ₂.1, Fin.append IJ₁.2 IJ₂.2)
  simp only [tensorProd, Pi.smul_apply, smul_eq_mul, Fin.append_left, Fin.append_right] at heq
  have h1 : T₁ IJ₁ = (c * U₂ IJ₂ / T₂ IJ₂) * U₁ IJ₁ := by
    field_simp [hIJ₂]
    linear_combination heq
  exact h1

/-- Iterated rational tensor power `T^{⊗ k} ∈ RatTensor ι (k * a) (k * b)`. -/
def ratTensorPow {ι : Type*} {a b : ℕ} (T : RatTensor ι a b) :
    ∀ k : ℕ, RatTensor ι (k * a) (k * b)
  | 0 => fun _ ↦ 1
  | k + 1 =>
    have ha : k * a + a = (k + 1) * a := by ring
    have hb : k * b + b = (k + 1) * b := by ring
    ha ▸ hb ▸ ratTensorProd (ratTensorPow T k) T

/-- **the paper §1.2 Theorem (`P = M ↔ P preserves W_*`):**
The untwisted pointwise tensor stabilizer `P` equals the Tannakian Mumford–Tate group `M` if and
only if `P` preserves the rational weight filtration `W_*`!
- `(⇒)`: proved unconditionally from `tannakianMT_preservesWeightFiltration`.
- `(⇐)`: the paper's weight-zero tensor-power cancellation (`v_M^{\otimes r} ⊗ v_C^{\otimes |w_M|}`)
  on `Sec12ChevalleyClassicalInput`. -/
theorem untwistedStab_eq_MT_iff_preservesWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (bℚ : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ)
    (hChev : Sec12ChevalleyClassicalInput bℚ mhs) :
    untwistedTensorStabilizer bℚ mhs = tannakianMumfordTateGroup bℚ mhs ↔
      PreservesWeightFiltration bℚ mhs (untwistedTensorStabilizer bℚ mhs) := by
  constructor
  · intro heq
    rw [heq]
    exact tannakianMT_preservesWeightFiltration bℚ mhs
  · intro hpres
    apply le_antisymm _ (tannakianMT_le_untwistedTensorStabilizer bℚ mhs)
    -- Helper: action on `ratTensorPow T k` scales by `c ^ k` when `g` scales `T` by `c`!
    have hpow_ne : ∀ {a b : ℕ} (T : RatTensor ι a b), ratTensorToComplex T ≠ 0 →
        ∀ k : ℕ, ratTensorToComplex (ratTensorPow T k) ≠ 0 := by
      intro a b T hT k
      induction k with
      | zero =>
        intro h0
        let zA : Fin (0 * a) → ι := fun i ↦ (Nat.not_lt_zero i.1 (by simpa using i.isLt)).elim
        let zB : Fin (0 * b) → ι := fun j ↦ (Nat.not_lt_zero j.1 (by simpa using j.isLt)).elim
        have := congr_fun h0 (zA, zB)
        simp [ratTensorPow, ratTensorToComplex] at this
      | succ k ih =>
        -- `ratTensorPow T (k + 1)` is a cast of `ratTensorProd (ratTensorPow T k) T`
        obtain ⟨IJ₁, hIJ₁⟩ : ∃ IJ₁, ratTensorToComplex (ratTensorPow T k) IJ₁ ≠ 0 := by
          by_contra hall; push Not at hall; exact ih (funext hall)
        obtain ⟨IJ₂, hIJ₂⟩ : ∃ IJ₂, ratTensorToComplex T IJ₂ ≠ 0 := by
          by_contra hall; push Not at hall; exact hT (funext hall)
        intro h0
        have hcast : ∀ (a₁ b₁ a₂ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
            (U : RatTensor ι a₁ b₁),
            ratTensorToComplex (ha ▸ hb ▸ U) = 0 → ratTensorToComplex U = 0 := by
          intro a₁ b₁ a₂ b₂ ha hb U hU
          subst ha; subst hb; exact hU
        have hprod0 : ratTensorToComplex (ratTensorProd (ratTensorPow T k) T) = 0 :=
          hcast _ _ _ _ (by ring) (by ring) _ h0
        have hval := congr_fun hprod0 (Fin.append IJ₁.1 IJ₂.1, Fin.append IJ₁.2 IJ₂.2)
        rw [ratTensorToComplex_prod] at hval
        simp only [tensorProd, Pi.zero_apply, Fin.append_left, Fin.append_right,
          mul_eq_zero] at hval
        exact hval.elim hIJ₁ hIJ₂
    have hpow_act : ∀ {a b : ℕ} (T : RatTensor ι a b) (g : Matrix.GeneralLinearGroup ι ℂ) (c : ℂ),
        tensorAct a b g (ratTensorToComplex T) = c • ratTensorToComplex T →
        ∀ k : ℕ, tensorAct (k * a) (k * b) g (ratTensorToComplex (ratTensorPow T k)) =
          c ^ k • ratTensorToComplex (ratTensorPow T k) := by
      intro a b T g c hgc k
      induction k with
      | zero =>
        funext ⟨I, J⟩
        let zA : Fin (0 * a) → ι := fun i ↦ (Nat.not_lt_zero i.1 (by simpa using i.isLt)).elim
        let zB : Fin (0 * b) → ι := fun j ↦ (Nat.not_lt_zero j.1 (by simpa using j.isLt)).elim
        have hsumA : ∀ f : (Fin (0 * a) → ι) → ℂ, (∑ x : Fin (0 * a) → ι, f x) = f zA := by
          intro f
          rw [Finset.sum_eq_single zA]
          · intro x _ hx; exact (hx (funext fun i ↦ (Nat.not_lt_zero i.1 (by simpa using i.isLt)).elim)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsumB : ∀ f : (Fin (0 * b) → ι) → ℂ, (∑ x : Fin (0 * b) → ι, f x) = f zB := by
          intro f
          rw [Finset.sum_eq_single zB]
          · intro x _ hx; exact (hx (funext fun j ↦ (Nat.not_lt_zero j.1 (by simpa using j.isLt)).elim)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hprodA : ∀ f : Fin (0 * a) → ℂ, (∏ r : Fin (0 * a), f r) = 1 := fun f ↦
          Finset.prod_eq_one fun r _ ↦ (Nat.not_lt_zero r.1 (by simpa using r.isLt)).elim
        have hprodB : ∀ f : Fin (0 * b) → ℂ, (∏ s : Fin (0 * b), f s) = 1 := fun f ↦
          Finset.prod_eq_one fun s _ ↦ (Nat.not_lt_zero s.1 (by simpa using s.isLt)).elim
        simp [tensorAct, ratTensorPow, ratTensorToComplex, hsumA, hsumB]
      | succ k ih =>
        have hcast_act : ∀ (a₁ b₁ a₂ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
            (U : RatTensor ι a₁ b₁) (d : ℂ),
            tensorAct a₁ b₁ g (ratTensorToComplex U) = d • ratTensorToComplex U →
            tensorAct a₂ b₂ g (ratTensorToComplex (ha ▸ hb ▸ U)) =
              d • ratTensorToComplex (ha ▸ hb ▸ U) := by
          intro a₁ b₁ a₂ b₂ ha hb U d hU
          subst ha; subst hb; exact hU
        refine hcast_act _ _ _ _ (by ring) (by ring) _ (c ^ (k + 1)) ?_
        rw [ratTensorToComplex_prod, tensorAct_tensorProd, ih, hgc,
          tensorProd_smul_left, tensorProd_smul_right, smul_smul, pow_succ]
    -- Helper: if `tensorAct (k*a) (k*b) g (v^{⊗ k}) = d • v^{⊗ k}` with `k ≥ 1`, `v ≠ 0`, then `g`
    -- stabilizes the line `ℂ · v`!
    have hline_of_pow : ∀ {a b : ℕ} (T : RatTensor ι a b), ratTensorToComplex T ≠ 0 →
        ∀ (k : ℕ), 0 < k →
        ∀ (g : Matrix.GeneralLinearGroup ι ℂ) (d : ℂ),
        tensorAct (k * a) (k * b) g (ratTensorToComplex (ratTensorPow T k)) =
          d • ratTensorToComplex (ratTensorPow T k) →
        ∃ μ : ℂ, tensorAct a b g (ratTensorToComplex T) = μ • ratTensorToComplex T := by
      intro a b T hT k hk g d hact
      cases k with
      | zero => omega
      | succ m =>
        have hcast_eq : ∀ (a₁ b₁ a₂ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
            (U : RatTensor ι a₁ b₁),
            tensorAct a₂ b₂ g (ratTensorToComplex (ha ▸ hb ▸ U)) =
              d • ratTensorToComplex (ha ▸ hb ▸ U) →
            tensorAct a₁ b₁ g (ratTensorToComplex U) = d • ratTensorToComplex U := by
          intro a₁ b₁ a₂ b₂ ha hb U hU
          subst ha; subst hb; exact hU
        have hprod := hcast_eq _ _ _ _ (by ring) (by ring) _ hact
        rw [ratTensorToComplex_prod, tensorAct_tensorProd] at hprod
        have hne_left : tensorAct (m * a) (m * b) g (ratTensorToComplex (ratTensorPow T m)) ≠ 0 := by
          intro h0
          have h1 := congr_arg (tensorAct (m * a) (m * b) g⁻¹) h0
          rw [← tensorAct_mul, inv_mul_cancel, tensorAct_one] at h1
          have hzero : tensorAct (m * a) (m * b) g⁻¹ 0 = 0 := by
            funext IJ; simp [tensorAct]
          rw [hzero] at h1
          exact hpow_ne T hT m h1
        -- Pick `IJ₁` where `tensorAct (m*a) (m*b) g (T^{⊗ m}) IJ₁ ≠ 0`, extract `μ`!
        obtain ⟨IJ₁, hIJ₁⟩ : ∃ IJ₁,
            tensorAct (m * a) (m * b) g (ratTensorToComplex (ratTensorPow T m)) IJ₁ ≠ 0 := by
          by_contra hall; push Not at hall; exact hne_left (funext hall)
        refine ⟨d * ratTensorToComplex (ratTensorPow T m) IJ₁ /
            tensorAct (m * a) (m * b) g (ratTensorToComplex (ratTensorPow T m)) IJ₁, ?_⟩
        funext IJ₂
        have heq := congr_fun hprod (Fin.append IJ₁.1 IJ₂.1, Fin.append IJ₁.2 IJ₂.2)
        simp only [tensorProd, Pi.smul_apply, smul_eq_mul, Fin.append_left, Fin.append_right] at heq
        have hsol : tensorAct a b g (ratTensorToComplex T) IJ₂ =
            (d * ratTensorToComplex (ratTensorPow T m) IJ₁ /
              tensorAct (m * a) (m * b) g (ratTensorToComplex (ratTensorPow T m)) IJ₁) *
            ratTensorToComplex T IJ₂ := by
          field_simp [hIJ₁]
          linear_combination heq
        exact hsol
    -- Now prove `g ∈ P → g ∈ M`!
    intro g hgP
    by_cases hw0 : hChev.wM = 0
    · -- Weight-zero case: `vM` itself is a rational Hodge tensor, so `g ∈ P` fixes `vM`!
      have hHodge : IsRationalHodgeTensor bℚ mhs hChev.vM := by
        intro z w
        change tensorAct hChev.aM hChev.bM _ _ = _
        rw [hChev.vM_deligne z w, hw0, zpow_zero, one_smul]
      have hfix : tensorAct hChev.aM hChev.bM g (ratTensorToComplex hChev.vM) =
          ratTensorToComplex hChev.vM :=
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp
          (Subgroup.mem_iInf.mp hgP hChev.aM) hChev.bM) hChev.vM) hHodge
      exact hChev.vM_lineStab_eq_MT g ⟨1, by simpa using hfix⟩
    · -- Nonzero weight `wM ≠ 0`: cancel weights with `vM^{⊗ r} ⊗ vC^{⊗ |wM|}`!
      rcases hChev.charLine hpres hw0 with ⟨r, hr_pos, aC, bC, vC, χ, hvC_ne, hvC_P, hvC_del⟩
      let k : ℕ := hChev.wM.natAbs
      have hk_pos : 0 < k := Int.natAbs_pos.mpr hw0
      let W0 : RatTensor ι (r * hChev.aM + k * aC) (r * hChev.bM + k * bC) :=
        ratTensorProd (ratTensorPow hChev.vM r) (ratTensorPow vC k)
      have hW0_hodge : IsRationalHodgeTensor bℚ mhs W0 := by
        intro z w
        change tensorAct _ _ _ (ratTensorToComplex W0) = ratTensorToComplex W0
        rw [show W0 = ratTensorProd (ratTensorPow hChev.vM r) (ratTensorPow vC k) from rfl,
          ratTensorToComplex_prod, tensorAct_tensorProd,
          hpow_act hChev.vM _ _ (hChev.vM_deligne z w) r,
          hpow_act vC _ _ (hvC_del z w) k,
          tensorProd_smul_left, tensorProd_smul_right, smul_smul]
        have hzw_ne : ((z : ℂ) * (w : ℂ)) ≠ 0 := mul_ne_zero z.ne_zero w.ne_zero
        have hexp : (((z : ℂ) * (w : ℂ)) ^ hChev.wM) ^ r *
            (((z : ℂ) * (w : ℂ)) ^ (if 0 < hChev.wM then -(r : ℤ) else (r : ℤ))) ^ k = 1 := by
          rw [← zpow_natCast (((z : ℂ) * (w : ℂ)) ^ hChev.wM) r, ← zpow_mul,
            ← zpow_natCast (((z : ℂ) * (w : ℂ)) ^ _) k, ← zpow_mul, ← zpow_add₀ hzw_ne]
          have hsum0 : hChev.wM * (r : ℤ) +
              (if 0 < hChev.wM then -(r : ℤ) else (r : ℤ)) * (k : ℤ) = 0 := by
            split_ifs with hpos
            · have hk_eq : (k : ℤ) = hChev.wM := Int.natAbs_of_nonneg (le_of_lt hpos)
              rw [hk_eq]; ring
            · have hk_eq : (k : ℤ) = -hChev.wM := by
                have hneg : hChev.wM ≤ 0 := le_of_not_gt hpos
                dsimp only [k]
                omega
              rw [hk_eq]; ring
          rw [hsum0, zpow_zero]
        rw [hexp, one_smul]
      -- Since `W0` is a rational Hodge tensor, `g ∈ P` fixes `W0`!
      have hgW0 : tensorAct _ _ g (ratTensorToComplex W0) = ratTensorToComplex W0 :=
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp
          (Subgroup.mem_iInf.mp hgP _) _) W0) hW0_hodge
      rw [show W0 = ratTensorProd (ratTensorPow hChev.vM r) (ratTensorPow vC k) from rfl,
        ratTensorToComplex_prod, tensorAct_tensorProd,
        hpow_act vC g (χ g) (hvC_P g hgP) k, tensorProd_smul_right] at hgW0
      -- Since `tensorAct (r*aM) (r*bM) g (vM^{⊗ r}) ⊗ (χ g)^k • vC^{⊗ k} = vM^{⊗ r} ⊗ vC^{⊗ k}`,
      -- `vM^{⊗ r}` is scaled by `g`!
      have hne_vCk : (χ g) ^ k • ratTensorToComplex (ratTensorPow vC k) ≠ 0 := by
        intro h0
        have hW0_ne : ratTensorToComplex W0 ≠ 0 := by
          obtain ⟨IJ₁, hIJ₁⟩ : ∃ IJ₁, ratTensorToComplex (ratTensorPow hChev.vM r) IJ₁ ≠ 0 := by
            by_contra hall; push Not at hall; exact hpow_ne hChev.vM hChev.vM_ne r (funext hall)
          obtain ⟨IJ₂, hIJ₂⟩ : ∃ IJ₂, ratTensorToComplex (ratTensorPow vC k) IJ₂ ≠ 0 := by
            by_contra hall; push Not at hall; exact hpow_ne vC hvC_ne k (funext hall)
          intro hz
          have hval := congr_fun hz (Fin.append IJ₁.1 IJ₂.1, Fin.append IJ₁.2 IJ₂.2)
          rw [show W0 = ratTensorProd (ratTensorPow hChev.vM r) (ratTensorPow vC k) from rfl,
            ratTensorToComplex_prod] at hval
          simp only [tensorProd, Pi.zero_apply, Fin.append_left, Fin.append_right,
            mul_eq_zero] at hval
          exact hval.elim hIJ₁ hIJ₂
        have hmul0 : (χ g) ^ k = 0 := (smul_eq_zero.mp h0).resolve_right (hpow_ne vC hvC_ne k)
        rw [hmul0, zero_smul] at hgW0
        exact hW0_ne (by simpa [W0, ratTensorToComplex_prod] using hgW0.symm)
      have hscal : ∃ d : ℂ, tensorAct (r * hChev.aM) (r * hChev.bM) g
          (ratTensorToComplex (ratTensorPow hChev.vM r)) =
          d • ratTensorToComplex (ratTensorPow hChev.vM r) := by
        have hprod_eq : tensorProd (tensorAct (r * hChev.aM) (r * hChev.bM) g
            (ratTensorToComplex (ratTensorPow hChev.vM r)))
            ((χ g) ^ k • ratTensorToComplex (ratTensorPow vC k)) =
            (1 : ℂ) • tensorProd (ratTensorToComplex (ratTensorPow hChev.vM r))
              (ratTensorToComplex (ratTensorPow vC k)) := by
          rw [tensorProd_smul_right, one_smul]; exact hgW0
        exact eq_smul_left_of_tensorProd_eq_smul hprod_eq hne_vCk
      rcases hscal with ⟨d, hd⟩
      rcases hline_of_pow hChev.vM hChev.vM_ne r hr_pos g d hd with ⟨μ, hμ⟩
      exact hChev.vM_lineStab_eq_MT g ⟨μ, hμ⟩

/-- **the paper §1.2 Tate-Line Adjunction Quotient-Rank Lemma (Abstract Linear Algebra):**
Whenever a surjective linear map `π : L₁ →ₗ[ℂ] L₂` between finite-dimensional complex vector spaces
satisfies `π⁻¹(K₂) = K₁` (applying in the paper §1.2 to `Lie(M_{V ⊕ ℚ(1)}) → Lie(M_V)` where
`ker π` has type `(0, 0)`, hence lies in `F^0 End`), the quotient dimensions `dim(L₁ / K₁)` and
`dim(L₂ / K₂)` are equal. (Wiring directly to `MixedHodgeZP.flagOrbitDim` for `V ⊕ ℚ(1)` is tracked for
Section 6 and Section 7 alongside mixed tensor categories.) -/
theorem tateAdjoin_flagOrbitDim_eq
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℂ L₁] [Module.Finite ℂ L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [Module.Finite ℂ L₂]
    (π : L₁ →ₗ[ℂ] L₂) (hsurj : Function.Surjective π)
    (K₁ : Submodule ℂ L₁) (K₂ : Submodule ℂ L₂)
    (hpre : K₂.comap π = K₁) :
    Module.finrank ℂ (L₁ ⧸ K₁) = Module.finrank ℂ (L₂ ⧸ K₂) := by
  let ψ : L₁ →ₗ[ℂ] (L₂ ⧸ K₂) := K₂.mkQ.comp π
  have hψ_surj : Function.Surjective ψ := (Submodule.mkQ_surjective K₂).comp hsurj
  have hψ_ker : LinearMap.ker ψ = K₁ := by
    ext x
    simp [ψ, ← hpre, Submodule.Quotient.mk_eq_zero]
  have hequiv : (L₁ ⧸ K₁) ≃ₗ[ℂ] (L₂ ⧸ K₂) :=
    (Submodule.quotEquivOfEq K₁ (LinearMap.ker ψ) hψ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
  exact LinearEquiv.finrank_eq hequiv

end Sec12CriterionAndTate

end MixedHodgeZP
