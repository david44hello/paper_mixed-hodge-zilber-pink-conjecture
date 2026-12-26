-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.Geometry.Hodge.Mixed.Bigrading
public import TauCeti.Geometry.Hodge.Mixed.Decomposition
public import TauCeti.Geometry.Hodge.Polarization
public import TauCeti.Geometry.Hodge.Tate.Basic
public import TauCeti.Geometry.Hodge.WeightOne.Standard
import all TauCeti.Geometry.Hodge.BaseChange
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Mixed.Basic
import all TauCeti.Geometry.Hodge.Mixed.Bigrading
import all TauCeti.Geometry.Hodge.Mixed.Conjugation
import all TauCeti.Geometry.Hodge.Mixed.Decomposition
import all TauCeti.Geometry.Hodge.Mixed.DeligneSplitting
import all TauCeti.Geometry.Hodge.Mixed.Graded
import all TauCeti.Geometry.Hodge.Polarization
import all TauCeti.Geometry.Hodge.Tate.Basic
import all TauCeti.Geometry.Hodge.WeightOne.Standard
public import MixedHodgeZP.Defs

@[expose] public section

/-!
# Mumford-Tate for the paper: Graded-Polarizable Mixed Hodge Structures, Tannakian Mumford–Tate Groups,
and Flag-Orbit Dimension

Built directly on TauCeti's prebuilt `TauCeti.Hodge` library (`MixedHodgeStructure`,
`deligneSplitting`, `isInternal_deligneSplittingFamily`, `IsPolarization`, `Tate`,
`StandardWeightOne`).

## Definitions (matching the paper §§1.1–1.2, Deligne *Théorie de Hodge II*, André 1992)

* `IsRationalPolarization`: rational Hodge–Riemann bilinear relations on `ℂ ⊗[ℚ] U` for a pure
  Hodge structure of weight `n`.
* `GradedPolarizableMHS`: a `TauCeti.Hodge.MixedHodgeStructure` together with a rational
  polarization on every weight graded piece `Gr^W_k`.
* `deligneBigradingHom`: the canonical bigrading homomorphism `ℂˣ × ℂˣ →* (Vℂ ≃ₗ[ℂ] Vℂ)` acting as
  `z^p * w^q` on Deligne's canonical bigrading piece `I^{p,q}`.
* `IsQAlgebraicSubgroup` / `smallestQAlgebraicSubgroup`: `ℚ`-Zariski-closed subgroups of
  `GL ι ℂ` cut out by regular functions `ℚ[x_{ij}, (det)⁻¹]`, and the smallest `ℚ`-algebraic
  subgroup containing a subset.
* `tannakianMumfordTateGroup`: the smallest `ℚ`-algebraic subgroup of `GL ι ℂ` containing the
  image of `deligneBigradingHom` (the paper §1.2: "the Tannakian Mumford–Tate group, equivalently
  the smallest rational group containing the canonical bigrading").
* `lieAlgebra`: the complex Lie algebra `Lie(G)_ℂ ⊆ Matrix ι ι ℂ` as the Zariski tangent space
  at `1` defined by directional derivatives of the vanishing `ℚ`-ideal of `G`.
* `flagOrbitDim`: `d(G, F) = dim_ℂ (Lie(G)_ℂ / (Lie(G)_ℂ ∩ F^0 End(Vℂ)))` (the paper §1.1 &
  Lemma 2.1).

## Concrete Compiled Examples

1. **Tate structure `ℤ(1)`** (`tateOneMHS`): `M = GL_1(ℂ)`, `d = 0`.
2. **the paper §1.2 rank-2 irrational MHS** (`sec12IrrationalMHS`, with `α = √2`):
   weights `-2` and `2`, `W_{-2} = ℚ e₀ = W_1`, `F¹ = F⁰ = ℂ(e₁ + √2 e₀)`.
   We prove `I^{-1,-1} = ℂ e₀`, `I^{1,1} = ℂ(e₁ + √2 e₀)`,
   `tannakianMumfordTateGroup = upperTriangularSL2` (the upper-triangular Borel of `SL_2`),
   `lieAlgebra upperTriangularSL2 = {X | X 1 0 = 0 ∧ trace X = 0}`, and `flagOrbitDim = 1`.
(See `VariationMHS.lean` for the CM elliptic curve `E_i` inside the non-constant
universal elliptic variation `upperHalfPlaneEllipticIVHS` over `ℍ`.)
-/

noncomputable section

open TauCeti TauCeti.Hodge
open scoped TensorProduct ComplexOrder Matrix DirectSum

namespace MixedHodgeZP

/-! ### 1. Graded-Polarizable Integral Mixed Hodge Structures -/

section GradedPolarizable

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- Rational Hodge–Riemann bilinear relations for a pure Hodge structure of weight `n` on the
complexification `ℂ ⊗[ℚ] U` of a rational vector space `U`.
Source: Deligne, *Théorie de Hodge II* (1971), §2.1.15; Peters–Steenbrink, *Mixed Hodge Structures*
(2008), Def. 2.9; the paper §1.1. -/
structure IsRationalPolarization {n : ℤ}
    (hs : HodgeStructure (TauCeti.isBaseChange_ratTensorMap ℂ U) n)
    (Q : LinearMap.BilinForm ℚ U) : Prop where
  symm_weight : ∀ x y : U, Q y x = (n.negOnePow : ℚ) * Q x y
  nondegenerate : Q.Nondegenerate
  orthogonal : ∀ p : ℤ, ∀ x ∈ hs.F p, ∀ y ∈ hs.F (n + 1 - p),
    Q.baseChange ℂ x y = 0
  positive : ∀ p : ℤ, ∀ x ∈ hs.piece p, x ≠ 0 →
    0 < Complex.I ^ (2 * p - n) * Q.baseChange ℂ x
      (latticeConj (TauCeti.isBaseChange_ratTensorMap ℂ U) x)

/-- A **graded-polarizable integral mixed Hodge structure** consists of an integral mixed Hodge
structure (`TauCeti.Hodge.MixedHodgeStructure`) together with a rational polarization on each
weight graded piece `Gr^W_k`.
Source: Deligne, *Théorie de Hodge II* (1971), §2.3.1; Peters–Steenbrink (2008), Def. 3.1;
the paper §1.1. -/
structure GradedPolarizableMHS
    {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) where
  mhs : MixedHodgeStructure hℚ hℂ
  polForm : ∀ k : ℤ, LinearMap.BilinForm ℚ (weightGradedRat mhs.WQ k)
  isPolarized : ∀ k : ℤ, IsRationalPolarization (mhs.gradedHodgeStructure k) (polForm k)

/-- The zero bilinear form polarizes any Hodge structure on a subsingleton rational space. -/
theorem isRationalPolarization_zero_of_subsingleton {n : ℤ} [Subsingleton U]
    (hs : HodgeStructure (TauCeti.isBaseChange_ratTensorMap ℂ U) n) :
    IsRationalPolarization hs 0 where
  symm_weight x y := by simp
  nondegenerate := ⟨fun x _ ↦ Subsingleton.elim x 0, fun x _ ↦ Subsingleton.elim x 0⟩
  orthogonal p x _ y _ := by simp
  positive p x hmem hx := by
    exfalso
    clear hmem
    have hx0 : x = 0 := by
      clear hx
      induction x using TensorProduct.inductionOn with
      | tmul c u => rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact hx hx0

end GradedPolarizable

/-! ### 2. Deligne's Canonical Bigrading Homomorphism -/

section DeligneBigrading

variable {Vℤ Vℚ Vℂ : Type*}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- Internal direct sum equivalence `(⨁ pq, I^{p,q}) ≃ₗ[ℂ] Vℂ` from Deligne's theorem. -/
def deligneSplittingEquiv (mhs : MixedHodgeStructure hℚ hℂ) :
    (DirectSum (ℤ × ℤ) fun pq ↦ mhs.deligneSplittingFamily pq) ≃ₗ[ℂ] Vℂ :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap mhs.deligneSplittingFamily)
    mhs.isInternal_deligneSplittingFamily

/-- The `ℂ`-linear endomorphism acting on Deligne's canonical bigrading piece `I^{p,q}` by
multiplication by `z^p * w^q`.
Source: Deligne, *Théorie de Hodge II*, §1.2.10; André (1992), §2; the paper §1.2. -/
def deligneBigradingLinearMap (mhs : MixedHodgeStructure hℚ hℂ) (z w : ℂˣ) :
    Vℂ →ₗ[ℂ] Vℂ :=
  (DirectSum.toModule ℂ (ℤ × ℤ) Vℂ fun pq ↦
    ((z : ℂ) ^ pq.1 * (w : ℂ) ^ pq.2) • (mhs.deligneSplittingFamily pq).subtype).comp
    (deligneSplittingEquiv mhs).symm.toLinearMap

theorem deligneBigradingLinearMap_apply_mem (mhs : MixedHodgeStructure hℚ hℂ)
    (z w : ℂˣ) {p q : ℤ} {v : Vℂ} (hv : v ∈ mhs.deligneSplitting p q) :
    deligneBigradingLinearMap mhs z w v = ((z : ℂ) ^ p * (w : ℂ) ^ q) • v := by
  unfold deligneBigradingLinearMap
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hmem : v ∈ mhs.deligneSplittingFamily (p, q) := hv
  have hdecomp :
      (deligneSplittingEquiv mhs).symm v =
        DirectSum.lof ℂ (ℤ × ℤ) (fun pq ↦ mhs.deligneSplittingFamily pq) (p, q) ⟨v, hmem⟩ := by
    apply (deligneSplittingEquiv mhs).injective
    rw [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of]
    exact (DirectSum.coeLinearMap_of mhs.deligneSplittingFamily (p, q) ⟨v, hmem⟩).symm
  rw [hdecomp, DirectSum.toModule_lof]
  rfl

theorem deligneBigradingLinearMap_one (mhs : MixedHodgeStructure hℚ hℂ) :
    deligneBigradingLinearMap mhs 1 1 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨y, rfl⟩ := (deligneSplittingEquiv mhs).surjective v
  induction y using DirectSum.induction_on with
  | zero => simp
  | of pq x =>
      have hval : deligneSplittingEquiv mhs (DirectSum.of _ pq x) = (x : Vℂ) :=
        DirectSum.coeLinearMap_of mhs.deligneSplittingFamily pq x
      rw [hval, deligneBigradingLinearMap_apply_mem mhs 1 1 x.2]
      simp
  | add x y hx hy => simp [hx, hy]

theorem deligneBigradingLinearMap_mul (mhs : MixedHodgeStructure hℚ hℂ)
    (z₁ w₁ z₂ w₂ : ℂˣ) :
    deligneBigradingLinearMap mhs (z₁ * z₂) (w₁ * w₂) =
      (deligneBigradingLinearMap mhs z₁ w₁).comp (deligneBigradingLinearMap mhs z₂ w₂) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨y, rfl⟩ := (deligneSplittingEquiv mhs).surjective v
  induction y using DirectSum.induction_on with
  | zero => simp
  | of pq x =>
      have hval : deligneSplittingEquiv mhs (DirectSum.of _ pq x) = (x : Vℂ) :=
        DirectSum.coeLinearMap_of mhs.deligneSplittingFamily pq x
      rw [hval, LinearMap.comp_apply,
        deligneBigradingLinearMap_apply_mem mhs (z₁ * z₂) (w₁ * w₂) x.2,
        deligneBigradingLinearMap_apply_mem mhs z₂ w₂ x.2,
        map_smul, deligneBigradingLinearMap_apply_mem mhs z₁ w₁ x.2,
        smul_smul]
      congr 1
      push_cast
      rw [mul_zpow, mul_zpow]
      ring
  | add x y hx hy => simp [LinearMap.comp_apply, hx, hy]

/-- The **canonical bigrading torus homomorphism** `ℂˣ × ℂˣ →* GL(Vℂ)` acting on `I^{p,q}` by
`(z, w) ↦ z^p w^q`.
Source: Deligne, *Théorie de Hodge II*, §1.2.10; André (1992), §2; the paper §1.2. -/
def deligneBigradingHom (mhs : MixedHodgeStructure hℚ hℂ) :
    (ℂˣ × ℂˣ) →* (Vℂ ≃ₗ[ℂ] Vℂ) where
  toFun zw :=
    LinearEquiv.ofLinearMap
      (deligneBigradingLinearMap mhs zw.1 zw.2)
      (deligneBigradingLinearMap mhs zw.1⁻¹ zw.2⁻¹)
      (by rw [← deligneBigradingLinearMap_mul, mul_inv_cancel, mul_inv_cancel,
            deligneBigradingLinearMap_one])
      (by rw [← deligneBigradingLinearMap_mul, inv_mul_cancel, inv_mul_cancel,
            deligneBigradingLinearMap_one])
  map_one' := by
    ext v
    change deligneBigradingLinearMap mhs 1 1 v = v
    rw [deligneBigradingLinearMap_one]
    rfl
  map_mul' zw₁ zw₂ := by
    ext v
    change deligneBigradingLinearMap mhs (zw₁.1 * zw₂.1) (zw₁.2 * zw₂.2) v =
      deligneBigradingLinearMap mhs zw₁.1 zw₁.2 (deligneBigradingLinearMap mhs zw₂.1 zw₂.2 v)
    rw [deligneBigradingLinearMap_mul]
    rfl

theorem deligneBigradingHom_apply_mem (mhs : MixedHodgeStructure hℚ hℂ)
    (z w : ℂˣ) {p q : ℤ} {v : Vℂ} (hv : v ∈ mhs.deligneSplitting p q) :
    deligneBigradingHom mhs (z, w) v = ((z : ℂ) ^ p * (w : ℂ) ^ q) • v :=
  deligneBigradingLinearMap_apply_mem mhs z w hv

end DeligneBigrading

/-! ### 3. `ℚ`-Algebraic Subgroups of `GL ι ℂ`, Tannakian Mumford–Tate Group, Lie Algebra, and `d` -/

section QAlgebraicGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isQAlgebraicSubgroup_of_eq_zeroLocus
    (G : Subgroup (Matrix.GeneralLinearGroup ι ℂ))
    (S : Set (MvPolynomial (ι × ι ⊕ Unit) ℚ))
    (hG : ∀ g, g ∈ G ↔ ∀ P ∈ S, evalGL g P = 0) :
    IsQAlgebraicSubgroup G := by
  intro g hg
  rw [hG]
  intro P hP
  exact hg P (fun h hh ↦ (hG h).mp hh P hP)

theorem isQAlgebraicSubgroup_top :
    IsQAlgebraicSubgroup (⊤ : Subgroup (Matrix.GeneralLinearGroup ι ℂ)) :=
  fun _ _ ↦ Subgroup.mem_top _

theorem isQAlgebraicSubgroup_iInf {α : Sort*}
    (G : α → Subgroup (Matrix.GeneralLinearGroup ι ℂ))
    (hG : ∀ a, IsQAlgebraicSubgroup (G a)) :
    IsQAlgebraicSubgroup (⨅ a, G a) := by
  intro g hg
  rw [Subgroup.mem_iInf]
  intro a
  apply hG a
  intro P hP
  apply hg P
  intro h hh
  exact hP h (Subgroup.mem_iInf.mp hh a)

/-- The **smallest `ℚ`-algebraic subgroup** of `GL ι ℂ` containing a subset `T ⊆ GL ι ℂ`. -/
def smallestQAlgebraicSubgroup (T : Set (Matrix.GeneralLinearGroup ι ℂ)) :
    Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
  ⨅ (G : Subgroup (Matrix.GeneralLinearGroup ι ℂ)) (_ : IsQAlgebraicSubgroup G)
    (_ : T ⊆ (G : Set (Matrix.GeneralLinearGroup ι ℂ))), G

theorem isQAlgebraicSubgroup_smallest (T : Set (Matrix.GeneralLinearGroup ι ℂ)) :
    IsQAlgebraicSubgroup (smallestQAlgebraicSubgroup T) :=
  isQAlgebraicSubgroup_iInf _ fun _ ↦
    isQAlgebraicSubgroup_iInf _ fun hG ↦
      isQAlgebraicSubgroup_iInf _ fun _ ↦ hG

theorem subset_smallestQAlgebraicSubgroup (T : Set (Matrix.GeneralLinearGroup ι ℂ)) :
    T ⊆ (smallestQAlgebraicSubgroup T : Set (Matrix.GeneralLinearGroup ι ℂ)) := by
  intro g hg
  simp only [smallestQAlgebraicSubgroup, SetLike.mem_coe, Subgroup.mem_iInf]
  intro G _ hTG
  exact hTG hg

theorem smallestQAlgebraicSubgroup_le {T : Set (Matrix.GeneralLinearGroup ι ℂ)}
    {G : Subgroup (Matrix.GeneralLinearGroup ι ℂ)}
    (hG : IsQAlgebraicSubgroup G) (hTG : T ⊆ (G : Set (Matrix.GeneralLinearGroup ι ℂ))) :
    smallestQAlgebraicSubgroup T ≤ G :=
  iInf₂_le_of_le G hG (iInf_le _ hTG)

/-- Complexification of a `ℚ`-basis `b` of `Vℚ` to a `ℂ`-basis of `Vℂ`. -/
def complexBasis {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (b : Module.Basis ι ℚ Vℚ) : Module.Basis ι ℂ Vℂ :=
  ((TensorProduct.isBaseChange ℚ Vℚ ℂ).basis b).map (rationalToComplexLinearEquiv hℚ hℂ)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem complexBasis_apply {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (b : Module.Basis ι ℚ Vℚ) (i : ι) :
    complexBasis hℚ hℂ b i = rationalToComplexMap hℚ ιℂ (b i) := by
  rw [complexBasis, Module.Basis.map_apply, IsBaseChange.basis_apply]
  exact rationalToComplexLinearEquiv_one_tmul hℚ hℂ (b i)

/-- Matrix representation of a `ℂ`-linear automorphism of `Vℂ` in the complexified basis of a
`ℚ`-basis `b` of `Vℚ`. -/
def autToGL {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (b : Module.Basis ι ℚ Vℚ)
    (φ : Vℂ ≃ₗ[ℂ] Vℂ) : Matrix.GeneralLinearGroup ι ℂ where
  val := LinearMap.toMatrix (complexBasis hℚ hℂ b) (complexBasis hℚ hℂ b) φ.toLinearMap
  inv := LinearMap.toMatrix (complexBasis hℚ hℂ b) (complexBasis hℚ hℂ b) φ.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    simp
  inv_val := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
    simp

/-- The **Tannakian Mumford–Tate group** of an integral mixed Hodge structure `mhs` (in the
coordinates of a `ℚ`-basis `b` of `Vℚ`): the smallest `ℚ`-algebraic subgroup of `GL ι ℂ`
containing the canonical bigrading `deligneBigradingHom`.
Source: the paper §1.2 ("We use the Tannakian Mumford–Tate group, equivalently the smallest
rational group containing the canonical bigrading"); André (1992), §2; Khelifa, §2. -/
def tannakianMumfordTateGroup {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (b : Module.Basis ι ℚ Vℚ)
    (mhs : MixedHodgeStructure hℚ hℂ) :
    Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
  smallestQAlgebraicSubgroup
    (Set.range fun zw : ℂˣ × ℂˣ ↦ autToGL hℚ hℂ b (deligneBigradingHom mhs zw))

/-- The Hodge filtration of `mhs` transported to coordinate space `ι → ℂ` via the `ℚ`-basis `b`. -/
def coordFiltration {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (b : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    Submodule ℂ (ι → ℂ) :=
  (mhs.F p).map (complexBasis hℚ hℂ b).equivFun.toLinearMap

/-- The **flag-orbit dimension `d(mhs)`** of a mixed Hodge structure `mhs` with respect to its
Tannakian Mumford–Tate group. -/
def mhsFlagOrbitDim {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (b : Module.Basis ι ℚ Vℚ) (mhs : MixedHodgeStructure hℚ hℂ) : ℕ :=
  flagOrbitDim (tannakianMumfordTateGroup b mhs) (coordFiltration b mhs)

/-- Helper: composition of `MvPolynomial.aeval` with a `ℚ`-algebra homomorphism. -/
theorem aeval_comp_mvPolynomial {σ R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (f : σ → A) (P : MvPolynomial σ R) :
    φ (MvPolynomial.aeval f P) = MvPolynomial.aeval (fun s ↦ φ (f s)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
      simp [MvPolynomial.aeval_monomial, Finsupp.prod, map_mul, map_prod, map_pow]
  | add p q hp hq =>
      simp [map_add, hp, hq]

end QAlgebraicGroup

/-! ### 4. Concrete Example 1a: The Tate Structure `ℤ(1)` -/

section Example1a_Tate

/-- Standard `ℤ → ℚ` map for the Tate lattice `ℤ`. -/
abbrev tateRatMap : ℤ →ₗ[ℤ] ℚ := Int.castAddHom ℚ |>.toIntLinearMap

theorem isBaseChange_tateRatMap : IsBaseChange ℚ tateRatMap :=
  IsBaseChange.linearMap ℤ ℚ

/-- The Tate structure `ℤ(1)` viewed as an integral mixed Hodge structure of pure weight `-2`. -/
def tateOneMHS : MixedHodgeStructure isBaseChange_tateRatMap isBaseChange_tateLatticeMap :=
  MixedHodgeStructure.ofPure isBaseChange_tateRatMap isBaseChange_tateLatticeMap (tate 1)

/-- The canonical `1`-element `ℚ`-basis of `ℚ` for `ℤ(1)`. -/
def tateBasis : Module.Basis Unit ℚ ℚ := Module.Basis.singleton Unit ℚ

theorem tate_rationalToComplexMap_one :
    rationalToComplexMap isBaseChange_tateRatMap tateLatticeMap 1 = 1 := by
  have h := rationalToComplexMap_apply_ι isBaseChange_tateRatMap tateLatticeMap (1 : ℤ)
  simpa [tateRatMap, tateLatticeMap] using h

/-- For `ℤ(1)`, the canonical bigrading piece `I^{-1,-1}` is all of `ℂ`. -/
theorem tateOneMHS_deligneSplitting_neg_one :
    tateOneMHS.deligneSplitting (-1) (-1) = ⊤ := by
  rw [tateOneMHS, MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq _ _ _ (by norm_num)]
  simp [tate_piece]

/-- For `ℤ(1)`, the Tannakian Mumford–Tate group is `GL_1(ℂ) = ⊤`. -/
theorem tateOneMHS_tannakianMT_eq_top :
    tannakianMumfordTateGroup tateBasis tateOneMHS = ⊤ := by
  rw [eq_top_iff]
  intro g _
  apply subset_smallestQAlgebraicSubgroup
  let c : ℂˣ := Units.mk0 ((g : Matrix Unit Unit ℂ) () ()) (by
    have hdet : IsUnit (g : Matrix Unit Unit ℂ).det := g.det.isUnit
    simpa [Matrix.det_unique] using hdet.ne_zero)
  refine ⟨(c⁻¹, 1), ?_⟩
  ext i j
  cases i; cases j
  have h1 : (1 : ℂ) ∈ tateOneMHS.deligneSplitting (-1) (-1) := by
    rw [tateOneMHS_deligneSplitting_neg_one]; trivial
  have hact := deligneBigradingHom_apply_mem tateOneMHS c⁻¹ 1 h1
  set bC := complexBasis isBaseChange_tateRatMap isBaseChange_tateLatticeMap tateBasis
  have hbasis : bC () = (1 : ℂ) := by
    simp [bC, complexBasis_apply, tateBasis, tate_rationalToComplexMap_one]
  change LinearMap.toMatrix bC bC (deligneBigradingHom tateOneMHS (c⁻¹, 1)).toLinearMap () () =
      (g : Matrix Unit Unit ℂ) () ()
  rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, hbasis, hact]
  have heq : (((c⁻¹ : ℂˣ) : ℂ) ^ (-1 : ℤ) * ((1 : ℂˣ) : ℂ) ^ (-1 : ℤ)) • (1 : ℂ) =
      ((g : Matrix Unit Unit ℂ) () ()) • (1 : ℂ) := by
    simp [c]
  rw [heq, ← hbasis, LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- For `ℤ(1)`, the flag-orbit dimension `d(ℤ(1)) = 0`. -/
theorem tateOneMHS_flagOrbitDim_eq_zero :
    mhsFlagOrbitDim tateBasis tateOneMHS = 0 := by
  unfold mhsFlagOrbitDim flagOrbitDim
  have hF0 : F0End (coordFiltration tateBasis tateOneMHS) = ⊤ := by
    rw [eq_top_iff]
    intro X _ p v hv
    have hp : tateOneMHS.F p = ⊤ ∨ tateOneMHS.F p = ⊥ := by
      change (tate 1).F p = ⊤ ∨ (tate 1).F p = ⊥
      by_cases h : p ≤ -1
      · left; simp [tate_F, h]
      · right; simp [tate_F, h]
    rcases hp with htop | hbot
    · have hcoord : coordFiltration tateBasis tateOneMHS p = ⊤ := by
        simp [coordFiltration, htop]
      rw [hcoord]; trivial
    · have hcoord : coordFiltration tateBasis tateOneMHS p = ⊥ := by
        simp [coordFiltration, hbot]
      rw [hcoord] at hv ⊢
      have hv0 : v = 0 := hv
      simp [hv0]
  rw [hF0, Submodule.comap_top]
  have : Subsingleton (lieAlgebra (tannakianMumfordTateGroup tateBasis tateOneMHS) ⧸
      (⊤ : Submodule ℂ (lieAlgebra (tannakianMumfordTateGroup tateBasis tateOneMHS)))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

end Example1a_Tate

/-! ### 5. Concrete Example 1b: the paper §1.2 Rank-2 Irrational Mixed Hodge Structure -/

section Example1b_Sec12Irrational

/-- Standard `ℤ² → ℚ²` and `ℤ² → ℂ²` inclusions (using `StandardWeightOne` on `Unit` to reuse
TauCeti's prebuilt `IsBaseChange` proofs). -/
abbrev vec2IntToRat : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℚ) :=
  LinearMap.funLeft ℤ ℚ id |>.comp (LinearMap.pi fun i ↦
    (Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.proj i))

def vec2IntToRat' : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

def vec2IntToComplex' : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℂ) where
  toFun x i := (x i : ℂ)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

theorem isBaseChange_vec2IntToRat : IsBaseChange ℚ vec2IntToRat' := by
  have h : vec2IntToRat' = LinearMap.compLeft (Algebra.linearMap ℤ ℚ) (Fin 2) := by
    ext x i; rfl
  rw [h]
  exact IsBaseChange.finitePow (Fin 2) (IsBaseChange.linearMap ℤ ℚ)

theorem isBaseChange_vec2IntToComplex : IsBaseChange ℂ vec2IntToComplex' := by
  have h : vec2IntToComplex' = LinearMap.compLeft (Algebra.linearMap ℤ ℂ) (Fin 2) := by
    ext x i; rfl
  rw [h]
  exact IsBaseChange.finitePow (Fin 2) (IsBaseChange.linearMap ℤ ℂ)

/-- Standard `ℚ`-basis of `Fin 2 → ℚ`. -/
def vec2RatBasis : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)

theorem vec2_rationalToComplexMap_apply (x : Fin 2 → ℚ) (i : Fin 2) :
    rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex' x i = (x i : ℂ) := by
  induction x using isBaseChange_vec2IntToRat.inductionOn with
  | tmul x =>
      rw [rationalToComplexMap_apply_ι]
      rfl
  | smul q x ih =>
      let _ : Module ℚ (Fin 2 → ℂ) := moduleRatOfComplex
      have hsmul := (rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex').map_smul' q x
      change (rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex').toFun (q • x) i = _
      rw [hsmul]
      change ((q : ℂ) • (rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex' x)) i =
        ((q * x i : ℚ) : ℂ)
      rw [Pi.smul_apply, smul_eq_mul, ih, Rat.cast_mul]
  | add x y ihx ihy =>
      rw [map_add, Pi.add_apply, Pi.add_apply, ihx, ihy, Rat.cast_add]

theorem vec2_complexBasis_apply (i : Fin 2) :
    complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis i =
      Pi.single i (1 : ℂ) := by
  ext j
  rw [complexBasis_apply, vec2_rationalToComplexMap_apply]
  by_cases h : j = i
  · subst h; simp [vec2RatBasis]
  · simp [vec2RatBasis, Pi.single_eq_of_ne h]

theorem vec2_latticeConj_apply (z : Fin 2 → ℂ) (i : Fin 2) :
    latticeConj isBaseChange_vec2IntToComplex z i = star (z i) := by
  have h : latticeConj isBaseChange_vec2IntToComplex =
      { toFun := fun z i ↦ star (z i)
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp } := by
    symm
    apply latticeConj_unique isBaseChange_vec2IntToComplex
    intro x
    ext i
    simp [vec2IntToComplex']
  rw [h]; rfl

/-- The irrational real parameter `α = √2` used in the paper §1.2. -/
def alpha12 : ℝ := Real.sqrt 2

theorem irrational_alpha12 : Irrational alpha12 := irrational_sqrt_two

/-- The two spanning vectors of the Deligne bigrading for the paper §1.2:
`v₀ = (1, 0)` in `I^{-1,-1}` and `v₁ = (√2, 1)` in `I^{1,1}`. -/
def v0_12 : Fin 2 → ℂ := ![1, 0]
def v1_12 : Fin 2 → ℂ := ![(alpha12 : ℂ), 1]

/-- Weight filtration of the paper §1.2:
`W_k = 0` for `k < -2`, `W_k = ℚ e₀` for `-2 ≤ k < 2`, `W_k = ℚ²` for `2 ≤ k`. -/
def WQ12 (k : ℤ) : Submodule ℚ (Fin 2 → ℚ) :=
  if k < -2 then ⊥
  else if k < 2 then Submodule.span ℚ {![1, 0]}
  else ⊤

/-- Hodge filtration of the paper §1.2:
`F^p = ℂ²` for `p ≤ -1`, `F^p = ℂ(e₁ + √2 e₀)` for `0 ≤ p ≤ 1`, `F^p = 0` for `2 ≤ p`. -/
def F12 (p : ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if p ≤ -1 then ⊤
  else if p ≤ 1 then Submodule.span ℂ {v1_12}
  else ⊥

/-- Explicit bigrading `I^{p,q}` of the paper §1.2:
`I^{-1,-1} = ℂ e₀`, `I^{1,1} = ℂ(e₁ + √2 e₀)`, and `0` elsewhere. -/
def I12 (pq : ℤ × ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if pq = (-1, -1) then Submodule.span ℂ {v0_12}
  else if pq = (1, 1) then Submodule.span ℂ {v1_12}
  else ⊥

theorem span_v0_sup_span_v1 :
    Submodule.span ℂ ({v0_12} : Set (Fin 2 → ℂ)) ⊔ Submodule.span ℂ ({v1_12} : Set (Fin 2 → ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = (w 0 - w 1 * (alpha12 : ℂ)) • v0_12 + w 1 • v1_12 := by
    ext i
    fin_cases i
    · simp [v0_12, v1_12]
    · simp [v0_12, v1_12]
  rw [hw]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem disjoint_span_v0_v1 :
    Disjoint (Submodule.span ℂ ({v0_12} : Set (Fin 2 → ℂ)))
      (Submodule.span ℂ ({v1_12} : Set (Fin 2 → ℂ))) := by
  rw [Submodule.disjoint_def]
  intro x hx0 hx1
  rw [Submodule.mem_span_singleton] at hx0 hx1
  rcases hx0 with ⟨a, rfl⟩
  rcases hx1 with ⟨b, hb⟩
  have h1 := congr_fun hb 1
  simp [v0_12, v1_12] at h1
  subst h1
  simp at hb
  exact hb.symm

theorem isHodgeBigrading_12 :
    IsHodgeBigrading isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex WQ12 F12 I12 where
  iSupIndep := by
    rw [iSupIndep_def]
    intro pq
    by_cases h1 : pq = (-1, -1)
    · subst h1
      have hrest : (⨆ (j : ℤ × ℤ) (_ : j ≠ (-1, -1)), I12 j) ≤ Submodule.span ℂ {v1_12} := by
        refine iSup₂_le fun j hj ↦ ?_
        unfold I12
        by_cases hA : j = (-1, -1)
        · exact (hj hA).elim
        · by_cases hB : j = (1, 1)
          · simp [hB]
          · simp [hA, hB]
      simpa [I12] using disjoint_span_v0_v1.mono_right hrest
    · by_cases h2 : pq = (1, 1)
      · subst h2
        have hrest : (⨆ (j : ℤ × ℤ) (_ : j ≠ (1, 1)), I12 j) ≤ Submodule.span ℂ {v0_12} := by
          refine iSup₂_le fun j hj ↦ ?_
          unfold I12
          by_cases hA : j = (-1, -1)
          · simp [hA]
          · by_cases hB : j = (1, 1)
            · exact (hj hB).elim
            · simp [hA, hB]
        have hne : ((1 : ℤ), (1 : ℤ)) ≠ (-1, -1) := by decide
        simpa [I12, hne] using disjoint_span_v0_v1.symm.mono_right hrest
      · simp [I12, h1, h2]
  rationalToComplexSubmodule_eq_iSup k := by
    by_cases hk1 : k < -2
    · have hW : WQ12 k = ⊥ := by simp [WQ12, hk1]
      rw [hW, rationalToComplexSubmodule_bot]
      symm
      rw [eq_bot_iff]
      refine iSup₂_le fun pq hpq ↦ ?_
      unfold I12
      by_cases hA : pq = (-1, -1)
      · subst hA; omega
      · by_cases hB : pq = (1, 1)
        · subst hB; omega
        · simp [hA, hB]
    · by_cases hk2 : k < 2
      · have hW : WQ12 k = Submodule.span ℚ {![1, 0]} := by simp [WQ12, hk1, hk2]
        have hWC : rationalToComplexSubmodule isBaseChange_vec2IntToRat
            isBaseChange_vec2IntToComplex (WQ12 k) = Submodule.span ℂ {v0_12} := by
          rw [hW, rationalToComplexSubmodule_eq_span]
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro w ⟨x, hx, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
            rcases hx with ⟨q, rfl⟩
            dsimp only
            rw [rationalToComplexLinearEquiv_one_tmul]
            have hxq : rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex'
                (q • ![1, 0]) = (q : ℂ) • v0_12 := by
              ext i; fin_cases i <;> simp [vec2_rationalToComplexMap_apply, v0_12]
            rw [hxq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            apply Submodule.subset_span
            refine ⟨![1, 0], Submodule.subset_span (Set.mem_singleton _), ?_⟩
            dsimp only
            rw [rationalToComplexLinearEquiv_one_tmul]
            ext i; fin_cases i <;> simp [vec2_rationalToComplexMap_apply, v0_12]
        rw [hWC]
        apply le_antisymm
        · exact le_iSup₂_of_le (-1, -1) (by omega) (by simp [I12])
        · refine iSup₂_le fun pq hpq ↦ ?_
          unfold I12
          by_cases hA : pq = (-1, -1)
          · simp [hA]
          · by_cases hB : pq = (1, 1)
            · subst hB; omega
            · simp [hA, hB]
      · have hW : WQ12 k = ⊤ := by simp [WQ12, hk1, hk2]
        rw [hW, rationalToComplexSubmodule_top]
        symm
        rw [eq_top_iff, ← span_v0_sup_span_v1]
        refine sup_le ?_ ?_
        · exact le_iSup₂_of_le (-1, -1) (by omega) (by simp [I12])
        · exact le_iSup₂_of_le (1, 1) (by omega) (by simp [I12])
  F_eq_iSup p := by
    by_cases hp1 : p ≤ -1
    · rw [show F12 p = ⊤ by simp [F12, hp1]]
      symm
      rw [eq_top_iff, ← span_v0_sup_span_v1]
      refine sup_le ?_ ?_
      · exact le_iSup₂_of_le (-1, -1) (by omega) (by simp [I12])
      · exact le_iSup₂_of_le (1, 1) (by omega) (by simp [I12])
    · by_cases hp2 : p ≤ 1
      · rw [show F12 p = Submodule.span ℂ {v1_12} by simp [F12, hp1, hp2]]
        apply le_antisymm
        · exact le_iSup₂_of_le (1, 1) (by omega) (by simp [I12])
        · refine iSup₂_le fun pq hpq ↦ ?_
          unfold I12
          by_cases hA : pq = (-1, -1)
          · subst hA; omega
          · by_cases hB : pq = (1, 1)
            · simp [hB]
            · simp [hA, hB]
      · rw [show F12 p = ⊥ by simp [F12, hp1, hp2]]
        symm
        rw [eq_bot_iff]
        refine iSup₂_le fun pq hpq ↦ ?_
        unfold I12
        by_cases hA : pq = (-1, -1)
        · subst hA; omega
        · by_cases hB : pq = (1, 1)
          · subst hB; omega
          · simp [hA, hB]
  map_latticeConj_le pq := by
    by_cases hA : pq = (-1, -1)
    · subst hA
      have hfix : latticeConj isBaseChange_vec2IntToComplex v0_12 = v0_12 := by
        ext i; fin_cases i <;> simp [vec2_latticeConj_apply, v0_12]
      refine le_trans ?_ le_sup_left
      simp only [I12, Prod.swap_prod_mk, ↓reduceIte]
      rw [Submodule.map_span, Set.image_singleton, hfix]
    · by_cases hB : pq = (1, 1)
      · subst hB
        have hfix : latticeConj isBaseChange_vec2IntToComplex v1_12 = v1_12 := by
          ext i; fin_cases i <;> simp [vec2_latticeConj_apply, v1_12]
        refine le_trans ?_ le_sup_left
        have hne : ((1 : ℤ), (1 : ℤ)) ≠ (-1, -1) := by decide
        simp only [I12, Prod.swap_prod_mk, hne, ↓reduceIte]
        rw [Submodule.map_span, Set.image_singleton, hfix]
      · simp [I12, hA, hB]

/-- the paper §1.2's rank-2 irrational mixed Hodge structure (`α = √2`) as a genuine
`TauCeti.Hodge.MixedHodgeStructure`. -/
def sec12IrrationalMHS :
    MixedHodgeStructure isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex :=
  MixedHodgeStructure.ofIsHodgeBigrading isHodgeBigrading_12
    ⟨2, by simp [WQ12]⟩ ⟨-3, by simp [WQ12]⟩
    ⟨-1, by simp [F12]⟩ ⟨2, by simp [F12]⟩

theorem sec12_v0_mem_deligneSplitting :
    v0_12 ∈ sec12IrrationalMHS.deligneSplitting (-1) (-1) := by
  rw [MixedHodgeStructure.deligneSplitting_def]
  have hF : sec12IrrationalMHS.F (-1) = ⊤ := by simp [sec12IrrationalMHS, F12]
  have hWC : sec12IrrationalMHS.WC (-1 + -1) = Submodule.span ℂ {v0_12} := by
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
  have hv0 : v0_12 ∈ Submodule.span ℂ {v0_12} := Submodule.subset_span (Set.mem_singleton _)
  have hfix : latticeConj isBaseChange_vec2IntToComplex v0_12 = v0_12 := by
    ext i; fin_cases i <;> simp [vec2_latticeConj_apply, v0_12]
  have hconjF : v0_12 ∈ sec12IrrationalMHS.conjF (-1) := by
    change v0_12 ∈ (sec12IrrationalMHS.F (-1)).map (latticeConj isBaseChange_vec2IntToComplex)
    exact ⟨v0_12, by rw [hF]; trivial, hfix⟩
  refine ⟨⟨?_, ?_⟩, Submodule.mem_sup_left ⟨hconjF, ?_⟩⟩
  · rw [hF]; trivial
  · rw [hWC]; exact hv0
  · rw [hWC]; exact hv0

theorem sec12_v1_mem_deligneSplitting :
    v1_12 ∈ sec12IrrationalMHS.deligneSplitting 1 1 := by
  rw [MixedHodgeStructure.deligneSplitting_def]
  have hF : sec12IrrationalMHS.F 1 = Submodule.span ℂ {v1_12} := by simp [sec12IrrationalMHS, F12]
  have hWC : sec12IrrationalMHS.WC (1 + 1) = ⊤ := by
    change rationalToComplexSubmodule isBaseChange_vec2IntToRat
      isBaseChange_vec2IntToComplex (WQ12 2) = ⊤
    simp [WQ12]
  have hv1 : v1_12 ∈ Submodule.span ℂ {v1_12} := Submodule.subset_span (Set.mem_singleton _)
  have hfix : latticeConj isBaseChange_vec2IntToComplex v1_12 = v1_12 := by
    ext i; fin_cases i <;> simp [vec2_latticeConj_apply, v1_12]
  have hconjF : v1_12 ∈ sec12IrrationalMHS.conjF 1 := by
    change v1_12 ∈ (sec12IrrationalMHS.F 1).map (latticeConj isBaseChange_vec2IntToComplex)
    exact ⟨v1_12, by rw [hF]; exact hv1, hfix⟩
  refine ⟨⟨?_, ?_⟩, Submodule.mem_sup_left ⟨hconjF, ?_⟩⟩
  · rw [hF]; exact hv1
  · rw [hWC]; trivial
  · rw [hWC]; trivial

/-- Explicit matrix of `deligneBigradingHom sec12IrrationalMHS (z, w)` in the standard basis:
`[[(zw)⁻¹, √2(zw - (zw)⁻¹)], [0, zw]]`. -/
def sec12Mat (lam : ℂˣ) (a : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := !![(lam⁻¹ : ℂ), a * ((lam : ℂ) - (lam⁻¹ : ℂ)); 0, (lam : ℂ)]
  inv := !![(lam : ℂ), a * ((lam⁻¹ : ℂ) - (lam : ℂ)); 0, (lam⁻¹ : ℂ)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)

theorem sec12_autToGL_deligne (z w : ℂˣ) :
    autToGL isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis
      (deligneBigradingHom sec12IrrationalMHS (z, w)) =
      sec12Mat (z * w) (alpha12 : ℂ) := by
  have hv0 := deligneBigradingHom_apply_mem sec12IrrationalMHS z w sec12_v0_mem_deligneSplitting
  have hv1 := deligneBigradingHom_apply_mem sec12IrrationalMHS z w sec12_v1_mem_deligneSplitting
  set bC := complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis
  have hcb : bC = Pi.basisFun ℂ (Fin 2) := by
    ext j k
    change (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis j) k =
      Pi.basisFun ℂ (Fin 2) j k
    rw [vec2_complexBasis_apply]
    simp
  have he0 : bC 0 = v0_12 := by
    rw [hcb]; ext i; fin_cases i <;> simp [v0_12]
  have he1 : bC 1 = v1_12 - (alpha12 : ℂ) • v0_12 := by
    rw [hcb]; ext i; fin_cases i <;> simp [v0_12, v1_12]
  ext i j
  change LinearMap.toMatrix bC bC (deligneBigradingHom sec12IrrationalMHS (z, w)).toLinearMap i j =
    (sec12Mat (z * w) (alpha12 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j
  rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
  have hrepr : ∀ u : Fin 2 → ℂ, bC.repr u i = u i := by
    intro u; rw [hcb]; simp
  rw [hrepr]
  fin_cases j
  · change (deligneBigradingHom sec12IrrationalMHS (z, w)) (bC 0) i =
      (sec12Mat (z * w) (alpha12 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i 0
    rw [he0, hv0]
    fin_cases i
    · simp [v0_12, sec12Mat]; ring
    · simp [v0_12, sec12Mat]
  · change (deligneBigradingHom sec12IrrationalMHS (z, w)) (bC 1) i =
      (sec12Mat (z * w) (alpha12 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i 1
    rw [he1, map_sub, map_smul, hv1, hv0]
    fin_cases i
    · simp [v0_12, v1_12, sec12Mat]
      ring
    · simp [v0_12, v1_12, sec12Mat]

/-- The upper-triangular Borel subgroup `B ≤ SL_2(ℂ)`:
`g_{1,0} = 0` and `det g = 1`. -/
def upperTriangularSL2 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧ (g.det : ℂ) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1]
    · simp [ha.2, hb.2]
  inv_mem' {a} ha := by
    refine ⟨?_, ?_⟩
    · have hmul : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (a : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        simp
      have h10 := congr_fun (congr_fun hmul 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, mul_zero, add_zero,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
      have ha00 : (a : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
        intro h0
        have hdet2 : (a : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := ha.2
        rw [Matrix.det_fin_two, h0, ha.1] at hdet2
        norm_num at hdet2
      exact (mul_eq_zero.mp h10).resolve_right ha00
    · simp [ha.2]

theorem isQAlgebraicSubgroup_upperTriangularSL2 :
    IsQAlgebraicSubgroup upperTriangularSL2 := by
  let P1 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ := MvPolynomial.X (Sum.inl (1, 0))
  let P2 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ :=
    MvPolynomial.X (Sum.inl (0, 0)) * MvPolynomial.X (Sum.inl (1, 1)) -
      MvPolynomial.X (Sum.inl (0, 1)) * MvPolynomial.X (Sum.inl (1, 0)) - 1
  refine isQAlgebraicSubgroup_of_eq_zeroLocus upperTriangularSL2 {P1, P2} fun g ↦ ?_
  simp only [upperTriangularSL2, Subgroup.mem_mk, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, evalGL, P1, P2,
    map_sub, map_mul, map_one, MvPolynomial.aeval_X, Sum.elim_inl]
  constructor
  · rintro ⟨h10, hdet⟩
    refine ⟨h10, ?_⟩
    have hdet2 : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := hdet
    rw [Matrix.det_fin_two] at hdet2
    exact sub_eq_zero.mpr hdet2
  · rintro ⟨h10, hdet⟩
    refine ⟨h10, ?_⟩
    show (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    rw [Matrix.det_fin_two]
    exact sub_eq_zero.mp hdet

/-- Key Galois-conjugation step: any polynomial `Q ∈ ℚ[X]` vanishing at `√2` also vanishes at
`-√2`. -/
theorem aeval_neg_sqrt_two_eq_zero {Q : Polynomial ℚ}
    (hQ : Polynomial.aeval (alpha12 : ℂ) Q = 0) :
    Polynomial.aeval (-(alpha12 : ℂ)) Q = 0 := by
  let D : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hD_monic : D.Monic := by
    dsimp [D]
    exact Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hdiv : Q = D * (Q /ₘ D) + (Q %ₘ D) := by
    simpa [mul_comm, add_comm] using (Polynomial.modByMonic_add_div Q D).symm
  have hdeg : (Q %ₘ D).natDegree < 2 := by
    by_cases h0 : Q %ₘ D = 0
    · simp [h0]
    · have hlt := Polynomial.degree_modByMonic_lt Q hD_monic
      have hDdeg : D.degree = 2 := by
        dsimp [D]
        exact Polynomial.degree_X_pow_sub_C (by norm_num) 2
      rw [hDdeg, Polynomial.degree_eq_natDegree h0] at hlt
      exact_mod_cast hlt
  have hrem_eq : Q %ₘ D = Polynomial.C ((Q %ₘ D).coeff 0) +
      Polynomial.C ((Q %ₘ D).coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q %ₘ D).natDegree < n + 2)]
  have hD_eval : ∀ s : ℝ, s ^ 2 = 2 → Polynomial.aeval (s : ℂ) D = 0 := by
    intro s hs
    simp only [D, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast,
      Rat.cast_ofNat]
    rw [← Complex.ofReal_pow, hs]
    norm_num
  have hsq : alpha12 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnsq : (-alpha12) ^ 2 = 2 := by rw [neg_sq]; exact hsq
  have hlin : ((Q %ₘ D).coeff 0 : ℂ) + ((Q %ₘ D).coeff 1 : ℂ) * (alpha12 : ℂ) = 0 := by
    have h1 := hQ
    rw [hdiv, map_add, map_mul, hD_eval alpha12 hsq, zero_mul, zero_add, hrem_eq] at h1
    simpa using h1
  have hlinR : ((Q %ₘ D).coeff 0 : ℝ) + ((Q %ₘ D).coeff 1 : ℝ) * alpha12 = 0 := by
    exact_mod_cast hlin
  have hc1 : (Q %ₘ D).coeff 1 = 0 := by
    by_contra hc1
    have hrat : ((-(Q %ₘ D).coeff 0 / (Q %ₘ D).coeff 1 : ℚ) : ℝ) = alpha12 := by
      push_cast
      have hc1R : ((Q %ₘ D).coeff 1 : ℝ) ≠ 0 := by exact_mod_cast hc1
      field_simp [hc1R]
      linarith
    exact irrational_alpha12 ⟨_, hrat⟩
  have hc0 : (Q %ₘ D).coeff 0 = 0 := by
    rw [hc1] at hlinR
    simp at hlinR
    exact_mod_cast hlinR
  rw [hdiv, map_add, map_mul, show (-(alpha12 : ℂ)) = ((-alpha12 : ℝ) : ℂ) by push_cast; rfl,
    hD_eval (-alpha12) hnsq, zero_mul, zero_add, hrem_eq, hc0, hc1]
  simp

/-- Unipotent matrices `[[1, y], [0, 1]]` in `GL (Fin 2) ℂ`. -/
def unip2 (y : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := !![1, y; 0, 1]
  inv := !![1, -y; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem unip2_pow (y : ℂ) (n : ℕ) : (unip2 y) ^ n = unip2 ((n : ℂ) * y) := by
  induction n with
  | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [unip2]
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [unip2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

/-- **the paper §1.2 Theorem:** The Tannakian Mumford–Tate group of the rank-2 irrational mixed
Hodge structure (`α = √2`) is EXACTLY the upper-triangular Borel subgroup `B ≤ SL_2(ℂ)`. -/
theorem sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2 :
    tannakianMumfordTateGroup vec2RatBasis sec12IrrationalMHS = upperTriangularSL2 := by
  set M := tannakianMumfordTateGroup vec2RatBasis sec12IrrationalMHS
  apply le_antisymm
  · -- M ≤ upperTriangularSL2: the bigrading matrices lie in upperTriangularSL2
    apply smallestQAlgebraicSubgroup_le isQAlgebraicSubgroup_upperTriangularSL2
    rintro _ ⟨⟨z, w⟩, rfl⟩
    dsimp only
    rw [sec12_autToGL_deligne]
    refine ⟨by simp [sec12Mat], ?_⟩
    show (sec12Mat (z * w) (alpha12 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    simp [sec12Mat, Matrix.det_fin_two]
    field_simp [z.ne_zero, w.ne_zero]
  · -- upperTriangularSL2 ≤ M:
    have hMalg : IsQAlgebraicSubgroup M := isQAlgebraicSubgroup_smallest _
    have hgp : ∀ lam : ℂˣ, sec12Mat lam (alpha12 : ℂ) ∈ M := by
      intro lam
      have hmem : autToGL isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis
          (deligneBigradingHom sec12IrrationalMHS (lam, 1)) ∈ M :=
        subset_smallestQAlgebraicSubgroup _ ⟨(lam, 1), rfl⟩
      simpa [sec12_autToGL_deligne] using hmem
    -- Step 1: By Galois conjugation (`√2 ↦ -√2`), `sec12Mat (2⁻¹) (-√2) ∈ M`.
    let lam2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    have hgm : sec12Mat lam2⁻¹ (-(alpha12 : ℂ)) ∈ M := by
      apply hMalg
      intro P hP
      let Q : Polynomial ℚ :=
        MvPolynomial.aeval
          (Sum.elim
            (fun ij : Fin 2 × Fin 2 ↦
              if ij = (0, 0) then Polynomial.C (2 : ℚ)
              else if ij = (0, 1) then Polynomial.C (-3 / 2 : ℚ) * Polynomial.X
              else if ij = (1, 0) then 0
              else Polynomial.C (1 / 2 : ℚ))
            (fun _ : Unit ↦ (1 : Polynomial ℚ)))
          P
      have heval_Q : ∀ a : ℂ,
          evalGL (sec12Mat lam2⁻¹ a) P = Polynomial.aeval a Q := by
        intro a
        unfold evalGL Q
        rw [aeval_comp_mvPolynomial (Polynomial.aeval a)]
        congr 2
        funext s
        rcases s with ⟨i, j⟩ | ⟨⟩
        · fin_cases i <;> fin_cases j <;>
            (simp [sec12Mat, lam2]; try ring)
        · have hdet : (sec12Mat lam2⁻¹ a).det = 1 := by
            ext; simp [sec12Mat, Matrix.det_fin_two]
          simp [hdet]
      rw [heval_Q]
      apply aeval_neg_sqrt_two_eq_zero
      rw [← heval_Q]
      exact hP _ (hgp lam2⁻¹)
    -- Step 2: Multiply `sec12Mat lam2 (√2) * sec12Mat lam2⁻¹ (-√2) = unip2 (3/2 * √2) ∈ M`.
    have hprod : sec12Mat lam2 (alpha12 : ℂ) * sec12Mat lam2⁻¹ (-(alpha12 : ℂ)) =
        unip2 ((3 / 2 : ℂ) * (alpha12 : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [sec12Mat, unip2, lam2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    have hu0 : unip2 ((3 / 2 : ℂ) * (alpha12 : ℂ)) ∈ M := by
      rw [← hprod]
      exact M.mul_mem (hgp lam2) hgm
    -- Step 3: Integer powers of `u₀` are Zariski-dense in the unipotent radical, so `unip2 y ∈ M`.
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
        let evQ : Polynomial ℂ →ₐ[ℚ] ℂ :=
          (Polynomial.aeval z).restrictScalars ℚ
        change (MvPolynomial.aeval _ P) = evQ (MvPolynomial.aeval _ P)
        rw [aeval_comp_mvPolynomial evQ]
        congr 2
        funext s
        rcases s with ⟨i, j⟩ | ⟨⟩
        · fin_cases i <;> fin_cases j <;> simp [unip2, evQ]
        · have hdet : (unip2 z).det = 1 := by
            ext; simp [unip2, Matrix.det_fin_two]
          simp [hdet, evQ]
      have hR0 : R = 0 := by
        by_contra hne
        let f : ℕ → ℂ := fun n ↦ (n : ℂ) * ((3 / 2 : ℂ) * (alpha12 : ℂ))
        have halpha_ne : (alpha12 : ℂ) ≠ 0 := by
          have hpos : 0 < alpha12 := Real.sqrt_pos.mpr (by norm_num)
          exact_mod_cast hpos.ne'
        have hf_inj : Function.Injective f := by
          intro m n hmn
          have hmul_ne : ((3 / 2 : ℂ) * (alpha12 : ℂ)) ≠ 0 :=
            mul_ne_zero (by norm_num) halpha_ne
          have hcast : (m : ℂ) = (n : ℂ) := mul_right_cancel₀ hmul_ne hmn
          exact_mod_cast hcast
        have hroot : ∀ n : ℕ, R.IsRoot (f n) := by
          intro n
          rw [Polynomial.IsRoot, ← heval_R, ← unip2_pow]
          exact hP _ (M.pow_mem hu0 n)
        have hinf : Set.Infinite {z : ℂ | R.IsRoot z} :=
          (Set.infinite_range_of_injective hf_inj).mono (by
            rintro _ ⟨n, rfl⟩; exact hroot n)
        exact hinf (Polynomial.finite_setOfPred_isRoot hne)
      rw [heval_R, hR0, Polynomial.eval_zero]
    -- Step 4: Every `g ∈ upperTriangularSL2` factors as `sec12Mat a⁻¹ (√2) * unip2 y`.
    intro g hg
    have ha_ne : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
      intro h0
      have hdet2 : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := hg.2
      rw [Matrix.det_fin_two, h0, hg.1] at hdet2
      norm_num at hdet2
    have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)⁻¹ := by
      have hdet2 : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := hg.2
      rw [Matrix.det_fin_two, hg.1, mul_zero, sub_zero] at hdet2
      exact eq_inv_of_mul_eq_one_right hdet2
    let a : ℂˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ha_ne
    let y : ℂ := (a⁻¹ : ℂ) * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 -
      (alpha12 : ℂ) * ((a⁻¹ : ℂ) - (a : ℂ)))
    have hfac : g = sec12Mat a⁻¹ (alpha12 : ℂ) * unip2 y := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [sec12Mat, unip2, a, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, sec12Mat, unip2,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Units.val_inv_eq_inv_val, inv_inv]
        have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
        change (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
          (a : ℂ) * y + (alpha12 : ℂ) * ((a : ℂ)⁻¹ - (a : ℂ)) * 1
        dsimp only [y]
        field_simp [ha0]
        ring
      · simp [sec12Mat, unip2, hg.1, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [sec12Mat, unip2, a, h11, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfac]
    exact M.mul_mem (hgp a⁻¹) (hunip y)

/-! ### 5b. Chain Rule for `evalGL` and Exact `flagOrbitDim = 1` for the paper §1.2 -/

/-- Multivariate polynomial chain rule for `MvPolynomial.aeval` along a differentiable curve
`t ↦ f · t`. -/
theorem hasDerivAt_mvPolynomial_aeval {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → ℂ → ℂ) (f' : σ → ℂ) (t₀ : ℂ)
    (hf : ∀ s, HasDerivAt (f s) (f' s) t₀)
    (P : MvPolynomial σ ℚ) :
    HasDerivAt (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) P)
      (∑ s : σ, MvPolynomial.aeval (fun s' ↦ f s' t₀) (MvPolynomial.pderiv s P) * f' s) t₀ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have h0 : (∑ s : σ, MvPolynomial.aeval (fun s' ↦ f s' t₀)
          (MvPolynomial.pderiv s (MvPolynomial.C a)) * f' s) = 0 := by
        simp
      rw [h0]
      simpa using hasDerivAt_const t₀ (algebraMap ℚ ℂ a)
  | add p q hp hq =>
      have hsum :
          (∑ s : σ, MvPolynomial.aeval (fun s' ↦ f s' t₀) (MvPolynomial.pderiv s (p + q)) * f' s) =
          (∑ s : σ, MvPolynomial.aeval (fun s' ↦ f s' t₀) (MvPolynomial.pderiv s p) * f' s) +
          (∑ s : σ, MvPolynomial.aeval (fun s' ↦ f s' t₀) (MvPolynomial.pderiv s q) * f' s) := by
        simp [map_add, add_mul, Finset.sum_add_distrib]
      rw [hsum]
      have hadd := hp.add hq
      have hfun : (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) (p + q)) =
          (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) p) +
          (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) q) := by
        funext t; simp [map_add]
      rw [hfun]
      exact hadd
  | mul_X p i hp =>
      have hmul := hp.mul (hf i)
      have hsum :
          (∑ s : σ, MvPolynomial.aeval (fun s' ↦ f s' t₀)
              (MvPolynomial.pderiv s (p * MvPolynomial.X i)) * f' s) =
          (∑ s : σ, MvPolynomial.aeval (fun s' ↦ f s' t₀) (MvPolynomial.pderiv s p) * f' s) *
              f i t₀ +
            MvPolynomial.aeval (fun s' ↦ f s' t₀) p * f' i := by
        have hstep : ∀ s : σ,
            MvPolynomial.aeval (fun s' ↦ f s' t₀)
              (MvPolynomial.pderiv s (p * MvPolynomial.X i)) * f' s =
            (MvPolynomial.aeval (fun s' ↦ f s' t₀) (MvPolynomial.pderiv s p) * f' s) * f i t₀ +
              (if s = i then MvPolynomial.aeval (fun s' ↦ f s' t₀) p * f' i else 0) := by
          intro s
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
          by_cases hsi : s = i
          · subst hsi
            simp [Pi.single_eq_same]
            ring
          · simp [hsi]
            ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul]
        simp
      rw [hsum]
      have hfun : (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) (p * MvPolynomial.X i)) =
          (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) p) * f i := by
        funext t; simp [map_mul, MvPolynomial.aeval_X]
      rw [hfun]
      exact hmul

/-- The unipotent tangent vector `E₀₁ = !![0, 1; 0, 0]` lies in `lieAlgebra upperTriangularSL2`. -/
theorem E01_mem_lieAlgebra_upperTriangularSL2 :
    (!![(0 : ℂ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra upperTriangularSL2 := by
  intro P hP
  let f : (Fin 2 × Fin 2 ⊕ Unit) → ℂ → ℂ :=
    Sum.elim
      (fun ij t ↦ if ij = (0, 0) then 1 else if ij = (0, 1) then t else if ij = (1, 0) then 0 else 1)
      (fun _ _ ↦ 1)
  let f' : (Fin 2 × Fin 2 ⊕ Unit) → ℂ :=
    Sum.elim (fun ij ↦ if ij = (0, 1) then 1 else 0) (fun _ ↦ 0)
  have hf : ∀ s, HasDerivAt (f s) (f' s) 0 := by
    rintro (⟨i, j⟩ | ⟨⟩)
    · fin_cases i <;> fin_cases j
      · simpa [f, f'] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
      · convert hasDerivAt_id (0 : ℂ) using 1
        · funext t; simp [f]
        · simp [f']
      · simpa [f, f'] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
      · simpa [f, f'] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
    · simpa [f, f'] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  have hd := hasDerivAt_mvPolynomial_aeval f f' 0 hf P
  have hzero : (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) P) = fun _ ↦ 0 := by
    funext t
    have hmem : unip2 t ∈ upperTriangularSL2 := by
      refine ⟨by simp [unip2], ?_⟩
      show (unip2 t : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      simp [unip2, Matrix.det_fin_two]
    have h0 := hP (unip2 t) hmem
    rw [← h0]
    unfold evalGL
    congr 2
    funext s
    rcases s with ⟨i, j⟩ | ⟨⟩
    · fin_cases i <;> fin_cases j <;> simp [f, unip2]
    · have hdet : (unip2 t).det = 1 := by ext; simp [unip2, Matrix.det_fin_two]
      simp [f, hdet]
  rw [hzero] at hd
  have hval : (∑ s, MvPolynomial.aeval (fun s' ↦ f s' 0) (MvPolynomial.pderiv s P) * f' s) = 0 :=
    hd.unique (hasDerivAt_const 0 0)
  have h1 : (fun s' ↦ f s' 0) =
      Sum.elim (fun ij : Fin 2 × Fin 2 ↦ ((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ).det : ℂˣ)⁻¹ : ℂ)) := by
    funext s
    rcases s with ⟨i, j⟩ | ⟨⟩
    · fin_cases i <;> fin_cases j <;> simp [f]
    · simp [f]
  rw [h1] at hval
  rw [Fintype.sum_sum_type] at hval
  simp only [dEvalId, evalGL, f', Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
    add_zero, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hval ⊢
  trans (∑ a₁ : Fin 2 × Fin 2,
      (MvPolynomial.aeval (Sum.elim (fun ij : Fin 2 × Fin 2 ↦
        ((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ).det : ℂˣ)⁻¹ : ℂ))))
        (MvPolynomial.pderiv (Sum.inl a₁) P) * if a₁ = (0, 1) then 1 else 0)
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rcases ij with ⟨i, j⟩
    congr 1
    fin_cases i <;> fin_cases j <;> simp
  · exact hval

/-- Diagonal matrices `[[a, 0], [0, a⁻¹]]` in `upperTriangularSL2`. -/
def diagSL2 (a : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := !![(a : ℂ), 0; 0, (a⁻¹ : ℂ)]
  inv := !![(a⁻¹ : ℂ), 0; 0, (a : ℂ)]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Cartan tangent vector `H = !![1, 0; 0, -1]` lies in `lieAlgebra upperTriangularSL2`. -/
theorem H_mem_lieAlgebra_upperTriangularSL2 :
    (!![(1 : ℂ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra upperTriangularSL2 := by
  intro P hP
  let f : (Fin 2 × Fin 2 ⊕ Unit) → ℂ → ℂ :=
    Sum.elim
      (fun ij t ↦ if ij = (0, 0) then t else if ij = (1, 1) then t⁻¹ else 0)
      (fun _ _ ↦ 1)
  let f' : (Fin 2 × Fin 2 ⊕ Unit) → ℂ :=
    Sum.elim
      (fun ij ↦ if ij = (0, 0) then 1 else if ij = (1, 1) then -1 else 0)
      (fun _ ↦ 0)
  have hf : ∀ s, HasDerivAt (f s) (f' s) 1 := by
    rintro (⟨i, j⟩ | ⟨⟩)
    · fin_cases i <;> fin_cases j
      · convert hasDerivAt_id (1 : ℂ) using 1
        · funext t; simp [f]
        · simp [f']
      · simpa [f, f'] using hasDerivAt_const (1 : ℂ) (0 : ℂ)
      · simpa [f, f'] using hasDerivAt_const (1 : ℂ) (0 : ℂ)
      · simpa [f, f'] using hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)
    · simpa [f, f'] using hasDerivAt_const (1 : ℂ) (1 : ℂ)
  have hd := hasDerivAt_mvPolynomial_aeval f f' 1 hf P
  have hev : (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) P) =ᶠ[nhds (1 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with t ht
    let a : ℂˣ := Units.mk0 t ht
    have hmem : diagSL2 a ∈ upperTriangularSL2 := by
      refine ⟨by simp [diagSL2], ?_⟩
      show (diagSL2 a : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      simp [diagSL2, Matrix.det_fin_two, a, ht]
    have h0 := hP (diagSL2 a) hmem
    rw [← h0]
    unfold evalGL
    congr 2
    funext s
    rcases s with ⟨i, j⟩ | ⟨⟩
    · fin_cases i <;> fin_cases j <;> simp [f, diagSL2, a]
    · have hdet : (diagSL2 a).det = 1 := by
        ext; simp [diagSL2, Matrix.det_fin_two, a, ht]
      simp [f, hdet]
  have hd0 : HasDerivAt (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) P) 0 1 :=
    (hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev
  have hval : (∑ s, MvPolynomial.aeval (fun s' ↦ f s' 1) (MvPolynomial.pderiv s P) * f' s) = 0 :=
    hd.unique hd0
  have h1 : (fun s' ↦ f s' 1) =
      Sum.elim (fun ij : Fin 2 × Fin 2 ↦ ((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ).det : ℂˣ)⁻¹ : ℂ)) := by
    funext s
    rcases s with ⟨i, j⟩ | ⟨⟩
    · fin_cases i <;> fin_cases j <;> simp [f]
    · simp [f]
  rw [h1] at hval
  rw [Fintype.sum_sum_type] at hval
  simp only [dEvalId, evalGL, f', Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
    add_zero, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_neg_cancel, sub_zero] at hval ⊢
  trans (∑ a₁ : Fin 2 × Fin 2,
      (MvPolynomial.aeval (Sum.elim (fun ij : Fin 2 × Fin 2 ↦
        ((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ).det : ℂˣ)⁻¹ : ℂ))))
        (MvPolynomial.pderiv (Sum.inl a₁) P) *
        if a₁ = (0, 0) then 1 else if a₁ = (1, 1) then -1 else 0)
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rcases ij with ⟨i, j⟩
    congr 1
    fin_cases i <;> fin_cases j <;> simp
  · exact hval

/-- Exact characterization of `lieAlgebra upperTriangularSL2`:
`X ∈ lieAlgebra upperTriangularSL2 ↔ X 1 0 = 0 ∧ X 0 0 + X 1 1 = 0`. -/
theorem mem_lieAlgebra_upperTriangularSL2_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ lieAlgebra upperTriangularSL2 ↔ X 1 0 = 0 ∧ X 0 0 + X 1 1 = 0 := by
  constructor
  · intro hX
    let P1 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ := MvPolynomial.X (Sum.inl (1, 0))
    let P2 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ :=
      MvPolynomial.X (Sum.inl (0, 0)) * MvPolynomial.X (Sum.inl (1, 1)) -
        MvPolynomial.X (Sum.inl (0, 1)) * MvPolynomial.X (Sum.inl (1, 0)) - 1
    have hP1 : P1 ∈ vanishingQSet (upperTriangularSL2 : Set _) := by
      intro g hg
      simpa [evalGL, P1] using hg.1
    have hP2 : P2 ∈ vanishingQSet (upperTriangularSL2 : Set _) := by
      intro g hg
      have hdet2 : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := hg.2
      rw [Matrix.det_fin_two] at hdet2
      simpa [evalGL, P2] using sub_eq_zero.mpr hdet2
    have h1 := hX P1 hP1
    have h2 := hX P2 hP2
    simp only [dEvalId, P1, MvPolynomial.pderiv_X, Pi.single_apply, evalGL,
      Fintype.sum_prod_type, Fin.sum_univ_two] at h1
    simp only [reduceCtorEq, ↓reduceIte, map_zero, zero_mul, sub_zero,
      Sum.inl.injEq, Prod.mk.injEq, Fin.reduceEq, and_false, and_true,
      map_one, one_mul, zero_add, add_zero] at h1
    simp only [dEvalId, P2, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_one, Pi.single_apply, evalGL, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h2
    simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, sub_zero, map_zero,
      Sum.inl.injEq, Prod.mk.injEq, Fin.reduceEq, and_false, and_true, and_self,
      map_one, MvPolynomial.aeval_X, Sum.elim_inl,
      Units.val_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, mul_one, zero_add, add_zero] at h2
    exact ⟨h1, by linear_combination h2⟩
  · rintro ⟨h10, htr⟩
    have hXeq : X = X 0 0 • (!![(1 : ℂ), 0; 0, -1]) + X 0 1 • (!![(0 : ℂ), 1; 0, 0]) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp
      · simp [h10]
      · simp; linear_combination htr
    rw [hXeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ H_mem_lieAlgebra_upperTriangularSL2)
      (Submodule.smul_mem _ _ E01_mem_lieAlgebra_upperTriangularSL2)

/-- **the paper §1.2 Flag-Orbit Dimension:**
For the rank-2 irrational mixed Hodge structure (`α = √2`), `d(mhs) = 1`. -/
theorem sec12IrrationalMHS_flagOrbitDim_eq_one :
    mhsFlagOrbitDim vec2RatBasis sec12IrrationalMHS = 1 := by
  unfold mhsFlagOrbitDim flagOrbitDim
  rw [sec12IrrationalMHS_tannakianMT_eq_upperTriangularSL2]
  set L := lieAlgebra upperTriangularSL2
  set K := (F0End (coordFiltration vec2RatBasis sec12IrrationalMHS)).comap L.subtype
  have hcb : complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis =
      Pi.basisFun ℂ (Fin 2) := by
    ext j k
    change (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis j) k =
      Pi.basisFun ℂ (Fin 2) j k
    rw [vec2_complexBasis_apply]
    simp
  have hcoord : ∀ p : ℤ, coordFiltration vec2RatBasis sec12IrrationalMHS p = F12 p := by
    intro p
    unfold coordFiltration
    rw [hcb]
    change (F12 p).map (Pi.basisFun ℂ (Fin 2)).equivFun.toLinearMap = F12 p
    have heq : (Pi.basisFun ℂ (Fin 2)).equivFun.toLinearMap = LinearMap.id := by
      ext x i; simp
    rw [heq, Submodule.map_id]
  -- Define `φ : L →ₗ[ℂ] ℂ` by `X ↦ X 0 1 + 2 * √2 * X 0 0`; its kernel is `K` and it is surjective.
  let φ : L →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ X.1 0 1 + 2 * (alpha12 : ℂ) * X.1 0 0
      map_add' := fun X Y ↦ by simp; ring
      map_smul' := fun c X ↦ by simp; ring }
  have hker : LinearMap.ker φ = K := by
    ext ⟨X, hX⟩
    have hXB := (mem_lieAlgebra_upperTriangularSL2_iff X).mp hX
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, K, Submodule.mem_comap,
      Submodule.coe_subtype, F0End, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, hcoord]
    constructor
    · intro hφ p v hv
      unfold F12 at hv ⊢
      split_ifs at hv ⊢ with hp1 hp2
      · trivial
      · rw [Submodule.mem_span_singleton] at hv ⊢
        rcases hv with ⟨c, rfl⟩
        refine ⟨c * (-X 0 0), ?_⟩
        ext i
        fin_cases i
        · change (c * -X 0 0) * v1_12 0 = (X *ᵥ (c • v1_12)) 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            v1_12, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -c * hφ
        · change (c * -X 0 0) * v1_12 1 = (X *ᵥ (c • v1_12)) 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            v1_12, Matrix.cons_val_zero, Matrix.cons_val_one, hXB.1]
          linear_combination -c * hXB.2
      · have hv0 : v = 0 := hv
        simp [hv0]
    · intro hstab
      have hv1 : v1_12 ∈ F12 1 := by
        simp [F12]
      have hmv := hstab 1 v1_12 hv1
      simp only [F12, show ¬((1 : ℤ) ≤ -1) by omega, ↓reduceIte, le_refl,
        Submodule.mem_span_singleton] at hmv
      rcases hmv with ⟨c, hc⟩
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        v1_12, Matrix.cons_val_zero, Matrix.cons_val_one, hXB.1] at h0 h1
      linear_combination (alpha12 : ℂ) * hXB.2 + (alpha12 : ℂ) * h1 - h0
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨⟨c • !![(0 : ℂ), 1; 0, 0],
      Submodule.smul_mem _ _ E01_mem_lieAlgebra_upperTriangularSL2⟩, ?_⟩
    simp [φ]
  have hequiv : (L ⧸ K) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEq K (LinearMap.ker φ) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ hsurj)
  rw [LinearEquiv.finrank_eq hequiv, Module.finrank_self]

end Example1b_Sec12Irrational

end MixedHodgeZP
