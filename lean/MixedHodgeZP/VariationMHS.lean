-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import MixedHodgeZP.MumfordTate
import all TauCeti.Geometry.Hodge.BaseChange
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Mixed.Basic
import all TauCeti.Geometry.Hodge.Mixed.Bigrading
import all TauCeti.Geometry.Hodge.Mixed.Decomposition
import all TauCeti.Geometry.Hodge.Mixed.DeligneSplitting
import all TauCeti.Geometry.Hodge.Polarization
import all TauCeti.Geometry.Hodge.Structure
import all TauCeti.Geometry.Hodge.WeightOne.Standard

@[expose] public section

/-!
# variation of mixed Hodge structure for the paper: Graded-Polarizable Integral Variations of Mixed Hodge Structure,
Local Period Maps, Generic Mumford–Tate Groups, and Hodge Loci

Built directly on `MixedHodgeZP.MumfordTate` (`GradedPolarizableMHS`, `tannakianMumfordTateGroup`,
`smallestQAlgebraicSubgroup`, `flagOrbitDim`) and TauCeti's `TauCeti.Hodge` library, adapting
the local-system / holomorphic-subbundle / Griffiths-transversality formulation of
Griffiths (1970) and `HodgeLean` (`VariationHodgeDefs.lean`, Apache-2.0) to the integral mixed
setting.

## Definitions (matching the paper §§1.1, 6, 7; Griffiths 1970; Schmid 1973; Khelifa §4)

* `IntegralLocalSystem B`: a local system of finite free `ℤ`-modules over `B` (a representation
  of the fundamental groupoid of `B`) with base-changed rational and complex fiber models
  `(Vℤ_b, Vℚ_b, Vℂ_b)` matching `TauCeti.Hodge`'s `IsBaseChange` architecture, parallel transport,
  flat coordinates over simply connected sets, holomorphic sections/subbundles, flat connection
  `∇`, and Griffiths transversality `IsTransversal`.
* `GradedPolarizableIVMHS E B`: a graded-polarizable integral variation of mixed Hodge structure
  over a complex manifold `B` modeled on `E`: an `IntegralLocalSystem`, a fiberwise
  `GradedPolarizableMHS` at every `b : B`, flat rational weight filtration `W_k`, flat graded
  polarizations `Q_k`, and decreasing Hodge filtration `F^p` by holomorphic subbundles satisfying
  Griffiths transversality.
* `localPeriodMap`: transporting `F^p(b)` to the reference fiber `cFiber b₀` over a simply
  connected set `U`.
* `markedFiberMT` / `genericMumfordTateGroupOn`: fiberwise Tannakian Mumford–Tate groups in a
  flat local marking, and the generic Mumford–Tate group `M_S` (smallest `ℚ`-algebraic subgroup
  containing all fiberwise Mumford–Tate groups on `S`).
* `IsHodgeLocusPoint`: a point `b ∈ U` whose marked fiber Mumford–Tate group is strictly smaller
  than the generic Mumford–Tate group on `U`.

## Concrete Non-Constant Compiled Example

* `upperHalfPlaneEllipticIVHS`: the **non-constant** weight-1 polarized integral variation of
  Hodge structure of elliptic curves over the complex upper half-plane
  `HPlane = {τ : ℂ | 0 < τ.im}`:
  - constant integral lattice `ℤ²`,
  - constant symplectic polarization `Q(x, y) = x₁ y₀ - x₀ y₁`,
  - **holomorphically varying** Hodge line `F¹(τ) = ℂ · (τ, 1)`.
* `i_isHodgeLocusPoint_upperHalfPlane`: we prove that `τ = i ∈ HPlane` lies in the **Hodge locus**
  (`markedFiberMT(i) < genericMumfordTateGroupOn HPlane`), because `M_i ≤ Res_{ℚ(i)/ℚ} G_m`
  whereas at `τ = 2i` the Deligne bigrading already leaves `Res_{ℚ(i)/ℚ} G_m`.
-/

noncomputable section

open CategoryTheory Manifold TauCeti TauCeti.Hodge
open scoped TensorProduct ContDiff ComplexOrder Matrix

namespace MixedHodgeZP

/-! ### 1. Holomorphic Maps, Flat Derivatives, and Integral Local Systems -/

section Coordinates

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- Coordinates on a finite-dimensional complex vector space via `Module.finBasis`. -/
def coordEquiv (H : Type*) [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H] :
    H ≃ₗ[ℂ] (Fin (Module.finrank ℂ H) → ℂ) :=
  (Module.finBasis ℂ H).equivFun

/-- A map from a complex manifold `B` to a finite-dimensional complex vector space `H` is
holomorphic on `U` if its coordinates are `ω`-smooth (complex-analytic in charts) on `U`. -/
def IsHolomorphicOn (f : B → H) (U : Set B) : Prop :=
  ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ H) → ℂ) ω (coordEquiv H ∘ f) U

/-- The derivative of a map `B → H` at `b` along tangent vector `v : E`. -/
def flatDeriv (f : B → H) (b : B) (v : E) : H :=
  (coordEquiv H).symm
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ H) → ℂ) (coordEquiv H ∘ f) b v)

end Coordinates

section IntegralLocalSystem

/-- An **integral local system** of finite free `ℤ`-modules on a topological space `B`
(a representation of the fundamental groupoid of `B`), together with base-changed rational and
complex fiber models `(fiber b, qFiber b, cFiber b)` matching `TauCeti.Hodge`.
Source: Deligne, LNM 163, I.1; Voisin, *Hodge Theory I*, ch. 9; adapted from `HodgeLean`. -/
structure IntegralLocalSystem (B : Type*) [TopologicalSpace B] where
  fiber : B → Type
  addCommGroup : ∀ b, AddCommGroup (fiber b)
  finite : ∀ b, letI := addCommGroup b; Module.Finite ℤ (fiber b)
  free : ∀ b, letI := addCommGroup b; Module.Free ℤ (fiber b)
  qFiber : B → Type
  qAddCommGroup : ∀ b, AddCommGroup (qFiber b)
  qModule : ∀ b, letI := qAddCommGroup b; Module ℚ (qFiber b)
  qFinite : ∀ b, letI := qAddCommGroup b; letI := qModule b; Module.Finite ℚ (qFiber b)
  cFiber : B → Type
  cAddCommGroup : ∀ b, AddCommGroup (cFiber b)
  cModule : ∀ b, letI := cAddCommGroup b; Module ℂ (cFiber b)
  cFinite : ∀ b, letI := cAddCommGroup b; letI := cModule b; Module.Finite ℂ (cFiber b)
  ιℚ : ∀ b, letI := addCommGroup b; letI := qAddCommGroup b; fiber b →ₗ[ℤ] qFiber b
  ιℂ : ∀ b, letI := addCommGroup b; letI := cAddCommGroup b; fiber b →ₗ[ℤ] cFiber b
  hℚ : ∀ b, letI := addCommGroup b; letI := qAddCommGroup b; letI := qModule b;
    IsBaseChange ℚ (ιℚ b)
  hℂ : ∀ b, letI := addCommGroup b; letI := cAddCommGroup b; letI := cModule b;
    IsBaseChange ℂ (ιℂ b)
  transport : ∀ {b b' : B}, Path.Homotopic.Quotient b b' →
    (letI := addCommGroup b; letI := addCommGroup b'; fiber b ≃ₗ[ℤ] fiber b')
  transport_refl : ∀ b,
    letI := addCommGroup b
    transport (Path.Homotopic.Quotient.mk (Path.refl b)) = LinearEquiv.refl ℤ (fiber b)
  transport_trans : ∀ {b b' b'' : B}
      (γ₁ : Path.Homotopic.Quotient b b') (γ₂ : Path.Homotopic.Quotient b' b''),
    letI := addCommGroup b; letI := addCommGroup b'; letI := addCommGroup b''
    transport (γ₁.trans γ₂) = (transport γ₁).trans (transport γ₂)

namespace IntegralLocalSystem

variable {B : Type*} [TopologicalSpace B] (L : IntegralLocalSystem B)

instance instFiberAddCommGroup (b : B) : AddCommGroup (L.fiber b) := L.addCommGroup b
instance instFiberFinite (b : B) : Module.Finite ℤ (L.fiber b) := L.finite b
instance instFiberFree (b : B) : Module.Free ℤ (L.fiber b) := L.free b
instance instQFiberAddCommGroup (b : B) : AddCommGroup (L.qFiber b) := L.qAddCommGroup b
instance instQFiberModule (b : B) : Module ℚ (L.qFiber b) := L.qModule b
instance instQFiberFinite (b : B) : Module.Finite ℚ (L.qFiber b) := L.qFinite b
instance instCFiberAddCommGroup (b : B) : AddCommGroup (L.cFiber b) := L.cAddCommGroup b
instance instCFiberModule (b : B) : Module ℂ (L.cFiber b) := L.cModule b
instance instCFiberFinite (b : B) : Module.Finite ℂ (L.cFiber b) := L.cFinite b

/-- Rational parallel transport `Vℚ_b ≃ₗ[ℚ] Vℚ_{b'}` induced by `L.transport γ`. -/
def qTransport {b b' : B} (γ : Path.Homotopic.Quotient b b') :
    L.qFiber b ≃ₗ[ℚ] L.qFiber b' :=
  LinearEquiv.ofLinearMap
    ((L.hℚ b).lift ((L.ιℚ b').comp (L.transport γ).toLinearMap))
    ((L.hℚ b').lift ((L.ιℚ b).comp (L.transport γ).symm.toLinearMap))
    (by
      apply (L.hℚ b').algHom_ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply])
    (by
      apply (L.hℚ b).algHom_ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])

/-- Complex parallel transport `Vℂ_b ≃ₗ[ℂ] Vℂ_{b'}` induced by `L.transport γ`. -/
def cTransport {b b' : B} (γ : Path.Homotopic.Quotient b b') :
    L.cFiber b ≃ₗ[ℂ] L.cFiber b' :=
  LinearEquiv.ofLinearMap
    ((L.hℂ b).lift ((L.ιℂ b').comp (L.transport γ).toLinearMap))
    ((L.hℂ b').lift ((L.ιℂ b).comp (L.transport γ).symm.toLinearMap))
    (by
      apply (L.hℂ b').algHom_ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply])
    (by
      apply (L.hℂ b).algHom_ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        IsBaseChange.lift_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])

/-- Unique homotopy class of paths in `B` joining `b` to `b₀` inside a simply connected set `U`. -/
def classIn (U : Set B) (hU : SimplyConnectedSpace U) (b b₀ : U) :
    Path.Homotopic.Quotient (b : B) b₀ :=
  Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath b b₀).map continuous_subtype_val)

/-- Flat trivialization of the complex bundle over a simply connected set `U`. -/
def flatTransport (U : Set B) (hU : SimplyConnectedSpace U) (b b₀ : U) :
    L.cFiber b ≃ₗ[ℂ] L.cFiber b₀ :=
  L.cTransport (classIn U hU b b₀)

/-- Flat trivialization of the rational bundle over a simply connected set `U`. -/
def qFlatTransport (U : Set B) (hU : SimplyConnectedSpace U) (b b₀ : U) :
    L.qFiber b ≃ₗ[ℚ] L.qFiber b₀ :=
  L.qTransport (classIn U hU b b₀)

open scoped Classical in
/-- Flat coordinates of a section `s` over a simply connected set `U`, valued in `cFiber b₀`. -/
def flatCoord (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U) (s : ∀ b, L.cFiber b) :
    B → L.cFiber b₀ :=
  fun b ↦ if h : b ∈ U then L.flatTransport U hU ⟨b, h⟩ b₀ (s b) else 0

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E B]

/-- A section is holomorphic on a simply connected set `U` when its flat coordinates are
holomorphic there. -/
def IsHolomorphicSectionOn (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U)
    (s : ∀ b, L.cFiber b) : Prop :=
  IsHolomorphicOn E (L.flatCoord U hU b₀ s) U

/-- The flat connection `∇_v s` on `L ⊗ 𝒪_B` over a simply connected set `U`. -/
def connection (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U) (s : ∀ b, L.cFiber b)
    (b : U) (v : E) : L.cFiber b :=
  (L.flatTransport U hU b b₀).symm (flatDeriv E (L.flatCoord U hU b₀ s) b v)

/-- A family of subspaces `G_b ⊆ cFiber b` is a **holomorphic subbundle** when, near every point,
it is spanned on a simply connected open neighborhood by a linearly independent holomorphic
frame. -/
def IsHolomorphicSubbundle (G : ∀ b, Submodule ℂ (L.cFiber b)) : Prop :=
  ∀ b₁ : B, ∃ (U : Set B) (hU : SimplyConnectedSpace U) (h₁ : b₁ ∈ U), IsOpen U ∧
    ∃ (r : ℕ) (σ : Fin r → ∀ b, L.cFiber b),
      (∀ i, L.IsHolomorphicSectionOn E U hU ⟨b₁, h₁⟩ (σ i)) ∧
      ∀ b ∈ U, LinearIndependent ℂ (fun i ↦ σ i b) ∧
        Submodule.span ℂ (Set.range fun i ↦ σ i b) = G b

/-- **Griffiths transversality** for a decreasing filtration `F`: the flat connection sends
holomorphic sections of `F^p` into `F^{p-1}`.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Schmid (1973), §3. -/
def IsTransversal (F : ℤ → ∀ b, Submodule ℂ (L.cFiber b)) : Prop :=
  ∀ (p : ℤ) (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U), IsOpen U →
    ∀ (s : ∀ b, L.cFiber b),
      L.IsHolomorphicSectionOn E U hU b₀ s →
      (∀ b ∈ U, s b ∈ F p b) →
      ∀ (b : U) (v : E), L.connection E U hU b₀ s b v ∈ F (p - 1) b

end IntegralLocalSystem

end IntegralLocalSystem

/-! ### 2. Graded-Polarizable Integral Variations of Mixed Hodge Structure & Hodge Loci -/

section IVMHS

/-- Graded parallel transport `Gr^W_k(b) →ₗ[ℚ] Gr^W_k(b')` induced by a flat weight filtration. -/
def gradedQTransport {B : Type*} [TopologicalSpace B] (L : IntegralLocalSystem B)
    (WQ : ℤ → ∀ b, Submodule ℚ (L.qFiber b))
    (WQ_flat : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b') (k : ℤ),
      (WQ k b).map (L.qTransport γ).toLinearMap = WQ k b')
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (k : ℤ) :
    weightGradedRat (fun j ↦ WQ j b) k →ₗ[ℚ] weightGradedRat (fun j ↦ WQ j b') k :=
  Submodule.mapQ _ _
    ((L.qTransport γ).toLinearMap.restrict (p := WQ k b) (q := WQ k b') fun x hx ↦ by
      rw [← WQ_flat b b' γ k]; exact Submodule.mem_map_of_mem hx)
    (by
      intro ⟨x, hx⟩ hmem
      change (L.qTransport γ x : L.qFiber b') ∈ WQ (k - 1) b'
      rw [← WQ_flat b b' γ (k - 1)]
      exact Submodule.mem_map_of_mem hmem)

/-- A **graded-polarizable integral variation of mixed Hodge structure** over a complex manifold
`B` modeled on `E`: an integral local system `L`, a fiberwise `GradedPolarizableMHS` at every
point `b : B` whose rational weight filtration `W_k` and graded polarizations `Q_k` are flat
under parallel transport, and whose Hodge filtration `F^p` varies by holomorphic subbundles
satisfying Griffiths transversality.
Source: Steenbrink–Zucker (1985), §3; Kashiwara (1986); Peters–Steenbrink (2008), §14.4;
the paper §1.1. -/
structure GradedPolarizableIVMHS (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Type*) [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B] where
  L : IntegralLocalSystem B
  fiberMHS : ∀ b : B, GradedPolarizableMHS (L.hℚ b) (L.hℂ b)
  WQ_flat : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b') (k : ℤ),
    ((fiberMHS b).mhs.WQ k).map (L.qTransport γ).toLinearMap = (fiberMHS b').mhs.WQ k
  holomorphic : ∀ p : ℤ, L.IsHolomorphicSubbundle E (fun b ↦ (fiberMHS b).mhs.F p)
  transversal : L.IsTransversal E (fun p b ↦ (fiberMHS b).mhs.F p)
  pol_flat : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b') (k : ℤ)
      (x y : weightGradedRat (fiberMHS b).mhs.WQ k),
    (fiberMHS b').polForm k
      (gradedQTransport L (fun j c ↦ (fiberMHS c).mhs.WQ j) WQ_flat γ k x)
      (gradedQTransport L (fun j c ↦ (fiberMHS c).mhs.WQ j) WQ_flat γ k y) =
    (fiberMHS b).polForm k x y

namespace GradedPolarizableIVMHS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]

/-- The weight filtration `W_k` at `b : B`. -/
abbrev WQ (V : GradedPolarizableIVMHS E B) (k : ℤ) (b : B) : Submodule ℚ (V.L.qFiber b) :=
  (V.fiberMHS b).mhs.WQ k

/-- The Hodge filtration `F^p` at `b : B`. -/
abbrev F (V : GradedPolarizableIVMHS E B) (p : ℤ) (b : B) : Submodule ℂ (V.L.cFiber b) :=
  (V.fiberMHS b).mhs.F p

open scoped Classical in
/-- The **local period map** over a simply connected set `U` with basepoint `b₀`: transports
the Hodge filtration `F^p(b)` to the reference fiber `cFiber b₀`.
Source: Griffiths (1970), §1; the paper §1.1 & §6. -/
def localPeriodMap (V : GradedPolarizableIVMHS E B)
    (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U) (b : B) (p : ℤ) :
    Submodule ℂ (V.L.cFiber b₀) :=
  if h : b ∈ U then (V.F p b).map (V.L.flatTransport U hU ⟨b, h⟩ b₀).toLinearMap
  else V.F p b₀

/-- The flatly transported `ℚ`-basis at `b ∈ U` obtained from a reference `ℚ`-basis `basis₀` of
`qFiber b₀`. -/
def markedBasis {ι : Type*} (V : GradedPolarizableIVMHS E B)
    (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U)
    (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) (b : U) :
    Module.Basis ι ℚ (V.L.qFiber b) :=
  basis₀.map (V.L.qFlatTransport U hU b₀ b)

/-- The **marked fiberwise Tannakian Mumford–Tate group** `M_b ≤ GL ι ℂ` at `b ∈ U` in the
flat local marking induced by `basis₀`.
Source: the paper §1.1 ("evaluated on the smooth locus with local flat markings"). -/
def markedFiberMT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS E B)
    (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U)
    (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) (b : U) :
    Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
  tannakianMumfordTateGroup (V.markedBasis U hU b₀ basis₀ b) (V.fiberMHS b).mhs

/-- The **generic Mumford–Tate group** `M_S ≤ GL ι ℂ` on a subset `S ⊆ U` in the local flat
marking: the smallest `ℚ`-algebraic subgroup containing every fiberwise Mumford–Tate group
`M_b` (`b ∈ S`). Matches the paper §1.1's generic Mumford–Tate group `M_Z` when `S` is a
nonempty connected smooth complex-analytic branch (irreducible `Z`).
Source: the paper §1.1 & Lemma 2.1; André (1992), §2. -/
def genericMumfordTateGroupOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS E B)
    (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U)
    (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) (S : Set U) :
    Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
  smallestQAlgebraicSubgroup
    (⋃ b ∈ S, (V.markedFiberMT U hU b₀ basis₀ b : Set (Matrix.GeneralLinearGroup ι ℂ)))

/-- A point `b ∈ U` lies in the **Hodge locus** of `V` on `U` if its marked fiberwise
Mumford–Tate group is strictly smaller than the generic Mumford–Tate group on `U` (where `U`
is a nonempty open simply connected subset of a connected base `B`, so `M_U = M_B`).
Source: the paper §1.1; Khelifa, Def. 4.8. -/
def IsHodgeLocusPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS E B)
    (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U)
    (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) (b : U) : Prop :=
  V.markedFiberMT U hU b₀ basis₀ b <
    V.genericMumfordTateGroupOn U hU b₀ basis₀ Set.univ

theorem markedFiberMT_le_generic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS E B)
    (U : Set B) (hU : SimplyConnectedSpace U) (b₀ : U)
    (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) {S : Set U} {b : U} (hb : b ∈ S) :
    V.markedFiberMT U hU b₀ basis₀ b ≤
      V.genericMumfordTateGroupOn U hU b₀ basis₀ S := by
  intro g hg
  exact subset_smallestQAlgebraicSubgroup _ (Set.mem_biUnion hb hg)

end GradedPolarizableIVMHS

end IVMHS

/-! ### 3. Concrete Non-Constant Example: The Universal Elliptic Weight-1 IVHS over `ℍ` -/

section Example2_UpperHalfPlane

/-- The complex upper half-plane `ℍ = {τ ∈ ℂ | 0 < Im(τ)}` as an open subset of `ℂ`
(automatically a 1-dimensional complex manifold via Mathlib's `Opens` manifold instance). -/
def HPlane : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | 0 < z.im}, isOpen_lt continuous_const Complex.continuous_im⟩

/-- `Set.univ : Set HPlane` is simply connected (via convexity and contractibility of `ℍ`). -/
theorem simplyConnected_univ_HPlane : SimplyConnectedSpace (Set.univ : Set HPlane) := by
  have hconv : Convex ℝ (HPlane : Set ℂ) := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    show 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · nlinarith [hx', hy']
  have hne : (HPlane : Set ℂ).Nonempty := ⟨Complex.I, by simp [HPlane]⟩
  have h1 : ContractibleSpace HPlane := hconv.contractibleSpace hne
  have h2 : ContractibleSpace (Set.univ : Set HPlane) :=
    @Homeomorph.contractibleSpace _ _ _ _ h1 (Homeomorph.Set.univ HPlane)
  exact @SimplyConnectedSpace.ofContractible _ _ h2

/-- The constant integral local system `ℤ²` over any topological space `B`, with rational fiber
`Fin 2 → ℚ` and complex fiber `Fin 2 → ℂ`. -/
def constZ2LocalSystem (B : Type*) [TopologicalSpace B] : IntegralLocalSystem B where
  fiber _ := Fin 2 → ℤ
  addCommGroup _ := inferInstance
  finite _ := inferInstance
  free _ := inferInstance
  qFiber _ := Fin 2 → ℚ
  qAddCommGroup _ := inferInstance
  qModule _ := inferInstance
  qFinite _ := inferInstance
  cFiber _ := Fin 2 → ℂ
  cAddCommGroup _ := inferInstance
  cModule _ := inferInstance
  cFinite _ := inferInstance
  ιℚ _ := vec2IntToRat'
  ιℂ _ := vec2IntToComplex'
  hℚ _ := isBaseChange_vec2IntToRat
  hℂ _ := isBaseChange_vec2IntToComplex
  transport _ := LinearEquiv.refl ℤ (Fin 2 → ℤ)
  transport_refl _ := rfl
  transport_trans _ _ := rfl

theorem constZ2_qTransport_eq_refl {B : Type*} [TopologicalSpace B]
    {b b' : B} (γ : Path.Homotopic.Quotient b b') :
    (constZ2LocalSystem B).qTransport γ = LinearEquiv.refl ℚ (Fin 2 → ℚ) := by
  apply LinearEquiv.toLinearMap_injective
  apply isBaseChange_vec2IntToRat.algHom_ext
  intro x
  change isBaseChange_vec2IntToRat.lift
    (vec2IntToRat'.comp (LinearEquiv.refl ℤ (Fin 2 → ℤ)).toLinearMap) (vec2IntToRat' x) =
    vec2IntToRat' x
  rw [IsBaseChange.lift_eq]
  rfl

theorem constZ2_cTransport_eq_refl {B : Type*} [TopologicalSpace B]
    {b b' : B} (γ : Path.Homotopic.Quotient b b') :
    (constZ2LocalSystem B).cTransport γ = LinearEquiv.refl ℂ (Fin 2 → ℂ) := by
  apply LinearEquiv.toLinearMap_injective
  apply isBaseChange_vec2IntToComplex.algHom_ext
  intro x
  change isBaseChange_vec2IntToComplex.lift
    (vec2IntToComplex'.comp (LinearEquiv.refl ℤ (Fin 2 → ℤ)).toLinearMap) (vec2IntToComplex' x) =
    vec2IntToComplex' x
  rw [IsBaseChange.lift_eq]
  rfl

/-- The holomorphically varying Hodge vector `v(τ) = (τ, 1) ∈ ℂ²` for `τ ∈ ℍ`. -/
def ellipticFrameVec (τ : HPlane) : Fin 2 → ℂ := ![τ.1, 1]

/-- The varying Hodge filtration on `ℂ²` over `ℍ`:
`F^p(τ) = ⊤` for `p ≤ 0`, `F^1(τ) = ℂ · (τ, 1)`, `F^p(τ) = ⊥` for `p ≥ 2`. -/
def ellipticF (p : ℤ) (τ : HPlane) : Submodule ℂ (Fin 2 → ℂ) :=
  if p ≤ 0 then ⊤
  else if p = 1 then Submodule.span ℂ {ellipticFrameVec τ}
  else ⊥

/-- The standard symplectic form `Q(x, y) = x₁ y₀ - x₀ y₁` on `Fin 2 → ℚ`. -/
def symp2Rat : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y ↦ x 1 * y 0 - x 0 * y 1)
    (fun x₁ x₂ y ↦ by simp; ring)
    (fun c x y ↦ by simp; ring)
    (fun x y₁ y₂ ↦ by simp; ring)
    (fun c x y ↦ by simp; ring)

/-- The `ℚ`-algebraic subgroup `Res_{ℚ(i)/ℚ} G_m(ℂ) ≤ GL (Fin 2) ℂ`:
`g 0 0 = g 1 1` and `g 0 1 = -g 1 0`. -/
def resQiGm : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
      ring
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
      ring
  inv_mem' {a} ha := by
    set A : Matrix (Fin 2) (Fin 2) ℂ := (a : Matrix (Fin 2) (Fin 2) ℂ)
    set B : Matrix (Fin 2) (Fin 2) ℂ := ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    have hmul : B * A = 1 := by simp [A, B]
    have h00 := congr_fun (congr_fun hmul 0) 0
    have h01 := congr_fun (congr_fun hmul 0) 1
    have h10 := congr_fun (congr_fun hmul 1) 0
    have h11 := congr_fun (congr_fun hmul 1) 1
    have ha00 : A 0 0 = A 1 1 := ha.1
    have ha01 : A 0 1 = -A 1 0 := ha.2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha00, ha01, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    have hdet : A 1 1 ^ 2 + A 1 0 ^ 2 ≠ 0 := by
      have hd : A.det ≠ 0 := a.det.isUnit.ne_zero
      rw [Matrix.det_fin_two, ha00, ha01] at hd
      intro h0
      apply hd
      linear_combination h0
    set x := B 0 0 - B 1 1
    set y := B 0 1 + B 1 0
    have eq1 : x * A 1 1 + y * A 1 0 = 0 := by
      dsimp only [x, y]; linear_combination h00 - h11
    have eq2 : -x * A 1 0 + y * A 1 1 = 0 := by
      dsimp only [x, y]; linear_combination h01 + h10
    have hx : x * (A 1 1 ^ 2 + A 1 0 ^ 2) = 0 := by
      linear_combination A 1 1 * eq1 - A 1 0 * eq2
    have hy : y * (A 1 1 ^ 2 + A 1 0 ^ 2) = 0 := by
      linear_combination A 1 0 * eq1 + A 1 1 * eq2
    have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_right hdet
    have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_right hdet
    exact ⟨sub_eq_zero.mp hx0, eq_neg_of_add_eq_zero_left hy0⟩

theorem isQAlgebraicSubgroup_resQiGm : IsQAlgebraicSubgroup resQiGm := by
  let P1 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ :=
    MvPolynomial.X (Sum.inl (0, 0)) - MvPolynomial.X (Sum.inl (1, 1))
  let P2 : MvPolynomial (Fin 2 × Fin 2 ⊕ Unit) ℚ :=
    MvPolynomial.X (Sum.inl (0, 1)) + MvPolynomial.X (Sum.inl (1, 0))
  refine isQAlgebraicSubgroup_of_eq_zeroLocus resQiGm {P1, P2} fun g ↦ ?_
  simp only [resQiGm, Subgroup.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, evalGL, P1, P2, map_sub, map_add, MvPolynomial.aeval_X,
    Sum.elim_inl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨sub_eq_zero.mpr h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_eq_zero.mp h1, by linear_combination h2⟩

/-- Explicit `HodgeStructure` of weight `1` at `τ ∈ ℍ` on `ℂ²` with `F¹ = ℂ · (τ, 1)`. -/
def ellipticFiberHS (τ : HPlane) :
    HodgeStructure isBaseChange_vec2IntToComplex 1 where
  F p := ellipticF p τ
  F_antitone := by
    intro p q hpq
    change ellipticF q τ ≤ ellipticF p τ
    by_cases hp0 : p ≤ 0
    · simp [ellipticF, hp0]
    · by_cases hq1 : q = 1
      · have hp1 : p = 1 := by omega
        subst hp1; subst hq1; exact le_rfl
      · have hq0 : ¬(q ≤ 0) := by omega
        simp [ellipticF, hq0, hq1]
  F_top := ⟨0, by simp [ellipticF]⟩
  opposed p := by
    have hτ : 0 < τ.1.im := τ.2
    have hdet : τ.1 - star τ.1 ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      linarith
    by_cases hp0 : p ≤ 0
    · have h1 : ellipticF p τ = ⊤ := by simp [ellipticF, hp0]
      have h2 : ellipticF (1 + 1 - p) τ = ⊥ := by
        unfold ellipticF
        simp only [show ¬(1 + 1 - p ≤ 0) by omega, show (1 + 1 - p : ℤ) ≠ 1 by omega, ↓reduceIte]
      change IsCompl (ellipticF p τ)
        ((ellipticF (1 + 1 - p) τ).map (latticeConj isBaseChange_vec2IntToComplex))
      rw [h1, h2, Submodule.map_bot]
      exact isCompl_top_bot
    · by_cases hp1 : p = 1
      · subst hp1
        have hF1 : ellipticF 1 τ = Submodule.span ℂ {ellipticFrameVec τ} := by
          simp [ellipticF]
        have hconjF1 :
            (ellipticF (1 + 1 - 1) τ).map (latticeConj isBaseChange_vec2IntToComplex) =
              Submodule.span ℂ {![star τ.1, 1]} := by
          have heq : (1 + 1 - 1 : ℤ) = 1 := by norm_num
          rw [heq, hF1, Submodule.map_span, Set.image_singleton]
          congr 1
          ext v
          simp only [Set.mem_singleton_iff]
          constructor <;> (rintro rfl; ext j; fin_cases j <;>
            simp [vec2_latticeConj_apply, ellipticFrameVec])
        change IsCompl (ellipticF 1 τ)
          ((ellipticF (1 + 1 - 1) τ).map (latticeConj isBaseChange_vec2IntToComplex))
        rw [hF1, hconjF1, isCompl_iff]
        constructor
        · rw [Submodule.disjoint_def]
          intro x hx1 hx2
          rw [Submodule.mem_span_singleton] at hx1 hx2
          rcases hx1 with ⟨a, rfl⟩
          rcases hx2 with ⟨b, hb⟩
          have h1 := congr_fun hb 1
          have h0 := congr_fun hb 0
          simp only [Pi.smul_apply, smul_eq_mul, ellipticFrameVec, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one] at h0 h1
          subst h1
          have hmul : b * (τ.1 - star τ.1) = 0 := by linear_combination -h0
          have hb0 : b = 0 := (mul_eq_zero.mp hmul).resolve_right hdet
          simp [hb0]
        · rw [codisjoint_iff, eq_top_iff]
          intro w _
          let a : ℂ := (w 0 - star τ.1 * w 1) / (τ.1 - star τ.1)
          let b : ℂ := (τ.1 * w 1 - w 0) / (τ.1 - star τ.1)
          have hw : w = a • ellipticFrameVec τ + b • ![star τ.1, 1] := by
            ext i
            fin_cases i
            · change w 0 = a * τ.1 + b * star τ.1
              dsimp only [a, b]
              field_simp [hdet]
              ring
            · change w 1 = a * 1 + b * 1
              dsimp only [a, b]
              field_simp [hdet]
              ring
          rw [hw]
          exact Submodule.add_mem_sup
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      · have h1 : ellipticF p τ = ⊥ := by
          unfold ellipticF
          simp [hp0, hp1]
        have h2 : ellipticF (1 + 1 - p) τ = ⊤ := by
          unfold ellipticF
          simp only [show (1 + 1 - p : ℤ) ≤ 0 by omega, ↓reduceIte]
        change IsCompl (ellipticF p τ)
          ((ellipticF (1 + 1 - p) τ).map (latticeConj isBaseChange_vec2IntToComplex))
        rw [h1, h2]
        have htop : (⊤ : Submodule ℂ (Fin 2 → ℂ)).map (latticeConj isBaseChange_vec2IntToComplex) = ⊤ := by
          rw [eq_top_iff]
          intro y _
          exact ⟨latticeConj isBaseChange_vec2IntToComplex y, trivial, latticeConj_involutive _ y⟩
        rw [htop]
        exact isCompl_bot_top

/-- The pure weight-1 mixed Hodge structure at `τ ∈ ℍ`. -/
def ellipticFiberMHS (τ : HPlane) :
    MixedHodgeStructure isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex :=
  MixedHodgeStructure.ofPure isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex
    (ellipticFiberHS τ)

theorem subsingleton_ellipticGraded (τ : HPlane) {k : ℤ} (hk : k ≠ 1) :
    Subsingleton (weightGradedRat (ellipticFiberMHS τ).WQ k) := by
  have hle : (ellipticFiberMHS τ).WQ k ≤ (ellipticFiberMHS τ).WQ (k - 1) :=
    concentratedWeightFiltration_le_pred hk
  exact Submodule.Quotient.subsingleton_iff.mpr (by
    rw [eq_top_iff]
    intro ⟨x, hx⟩ _
    exact hle hx)

/-- The canonical isomorphism `weightGradedRat (ellipticFiberMHS τ).WQ 1 ≃ₗ[ℚ] (Fin 2 → ℚ)`. -/
def ellipticGradedOneEquiv (τ : HPlane) :
    weightGradedRat (ellipticFiberMHS τ).WQ 1 ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  ((Submodule.quotEquivOfEqBot _ (by
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ hx0
    have hbot : (ellipticFiberMHS τ).WQ (1 - 1) = ⊥ := by
      change concentratedWeightFiltration (Fin 2 → ℚ) 1 (1 - 1) = ⊥
      exact concentratedWeightFiltration_of_lt (by omega)
    have hx' : x ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := hbot ▸ hx0
    exact Subtype.ext hx')).trans
    (LinearEquiv.ofEq ((ellipticFiberMHS τ).WQ 1) ⊤ (by
      change concentratedWeightFiltration (Fin 2 → ℚ) 1 1 = ⊤
      exact concentratedWeightFiltration_of_le le_rfl))).trans
    Submodule.topEquiv

/-- Symplectic bilinear form on `weightGradedRat (ellipticFiberMHS τ).WQ k` (`symp2Rat` for `k = 1`,
and `0` for `k ≠ 1`). -/
def ellipticPolForm (τ : HPlane) (k : ℤ) :
    LinearMap.BilinForm ℚ (weightGradedRat (ellipticFiberMHS τ).WQ k) :=
  if h : k = 1 then
    h ▸ symp2Rat.comp (ellipticGradedOneEquiv τ).toLinearMap (ellipticGradedOneEquiv τ).toLinearMap
  else 0

theorem ellipticFiber_isPolarized (τ : HPlane) (k : ℤ) :
    IsRationalPolarization ((ellipticFiberMHS τ).gradedHodgeStructure k) (ellipticPolForm τ k) := by
  by_cases hk : k = 1
  · subst hk
    simp only [ellipticPolForm, ↓reduceDIte]
    have hbotW : (ellipticFiberMHS τ).WQ (1 - 1) = ⊥ := by
      change concentratedWeightFiltration (Fin 2 → ℚ) 1 (1 - 1) = ⊥
      exact concentratedWeightFiltration_of_lt (by omega)
    have htopW : (ellipticFiberMHS τ).WQ 1 = ⊤ := by
      change concentratedWeightFiltration (Fin 2 → ℚ) 1 1 = ⊤
      exact concentratedWeightFiltration_of_le le_rfl
    set e := ellipticGradedOneEquiv τ
    set eC : (ℂ ⊗[ℚ] weightGradedRat (ellipticFiberMHS τ).WQ 1) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      gradedEquivOfEqBotOfEqTop isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex
        (ellipticFiberMHS τ).WQ (ellipticFiberMHS τ).WQ_monotone hbotW htopW
    have heC_tmul : ∀ (a : ℂ) (x : weightGradedRat (ellipticFiberMHS τ).WQ 1) (i : Fin 2),
        eC (a ⊗ₜ[ℚ] x) i = a * (e x i : ℂ) := by
      intro a x i
      obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [Submodule.mkQ_apply]
      have h1 : eC (a ⊗ₜ[ℚ] Submodule.Quotient.mk ⟨q, hq⟩) =
          a • rationalToComplexMap isBaseChange_vec2IntToRat vec2IntToComplex' q := by
        dsimp only [eC]
        rw [gradedEquivOfEqBotOfEqTop_tmul_mk]
        have : a ⊗ₜ[ℚ] q = a • (1 ⊗ₜ[ℚ] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this, map_smul, rationalToComplexLinearEquiv_one_tmul]
      rw [h1, Pi.smul_apply, smul_eq_mul, vec2_rationalToComplexMap_apply]
      rfl
    have hQ : ∀ u v, (symp2Rat.comp e.toLinearMap e.toLinearMap).baseChange ℂ u v =
        (eC u) 1 * (eC v) 0 - (eC u) 0 * (eC v) 1 := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | tmul a x =>
          induction v using TensorProduct.inductionOn with
          | tmul b y =>
              rw [LinearMap.BilinForm.baseChange_tmul, heC_tmul, heC_tmul, heC_tmul, heC_tmul]
              simp only [LinearMap.BilinForm.comp_apply, symp2Rat, LinearMap.mk₂_apply]
              rw [Rat.smul_def]
              push_cast
              ring
          | add v₁ v₂ ih₁ ih₂ =>
              simp only [map_add, Pi.add_apply, ih₁, ih₂]; ring
      | add u₁ u₂ ih₁ ih₂ =>
          simp only [map_add, LinearMap.add_apply, Pi.add_apply, ih₁, ih₂]; ring
    have hconj : ∀ u, eC (latticeConj (TauCeti.isBaseChange_ratTensorMap ℂ _) u) =
        fun i ↦ star (eC u i) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a x =>
          rw [latticeConj_ratTensorMap_tmul]
          ext i
          rw [heC_tmul, heC_tmul]
          simp
      | add u₁ u₂ ih₁ ih₂ =>
          ext i; simp [map_add, ih₁, ih₂]
    have hF : ∀ p u, u ∈ ((ellipticFiberMHS τ).gradedHodgeStructure 1).F p ↔
        eC u ∈ ellipticF p τ := by
      intro p u
      rw [MixedHodgeStructure.gradedHodgeStructure_F,
        gradedF_eq_comap isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex
          (ellipticFiberMHS τ).WQ (ellipticFiberMHS τ).WQ_monotone hbotW htopW
          (ellipticFiberMHS τ).F p]
      rfl
    refine
      { symm_weight := fun x y ↦ by simp [symp2Rat]; ring
        nondegenerate := by
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · apply e.injective
            rw [map_zero]
            ext i
            fin_cases i
            · have h := hx (e.symm ![0, 1]); simp [symp2Rat] at h; exact h
            · have h := hx (e.symm ![1, 0]); simp [symp2Rat] at h; exact h
          · apply e.injective
            rw [map_zero]
            ext i
            fin_cases i
            · have h := hy (e.symm ![0, 1]); simp [symp2Rat] at h; exact h
            · have h := hy (e.symm ![1, 0]); simp [symp2Rat] at h; exact h
        orthogonal := fun p x hx y hy ↦ by
          rw [hF] at hx hy
          rw [hQ]
          by_cases hp0 : p ≤ 0
          · have h2 : ellipticF (1 + 1 - p) τ = ⊥ := by
              unfold ellipticF
              simp only [show ¬(1 + 1 - p ≤ 0) by omega, show (1 + 1 - p : ℤ) ≠ 1 by omega, ↓reduceIte]
            rw [h2] at hy
            have hy0 : eC y = 0 := hy
            simp [hy0]
          · by_cases hp1 : p = 1
            · subst hp1
              have hF1 : ellipticF 1 τ = Submodule.span ℂ {ellipticFrameVec τ} := by
                simp [ellipticF]
              have heq : (1 + 1 - 1 : ℤ) = 1 := by norm_num
              rw [hF1, Submodule.mem_span_singleton] at hx
              rw [heq, hF1, Submodule.mem_span_singleton] at hy
              rcases hx with ⟨a, ha⟩
              rcases hy with ⟨b, hb⟩
              rw [← ha, ← hb]
              simp [ellipticFrameVec]; ring
            · have h1 : ellipticF p τ = ⊥ := by unfold ellipticF; simp [hp0, hp1]
              rw [h1] at hx
              have hx0 : eC x = 0 := hx
              simp [hx0]
        positive := fun p x hx hne ↦ by
          have hτ : 0 < τ.1.im := τ.2
          rw [hQ, hconj]
          have hmemF : x ∈ ((ellipticFiberMHS τ).gradedHodgeStructure 1).F p := hx.1
          have hmemConj : latticeConj (TauCeti.isBaseChange_ratTensorMap ℂ _) x ∈
              ((ellipticFiberMHS τ).gradedHodgeStructure 1).F (1 - p) := by
            have h2 := hx.2
            change x ∈ (((ellipticFiberMHS τ).gradedHodgeStructure 1).F (1 - p)).map
                (latticeConj (TauCeti.isBaseChange_ratTensorMap ℂ _)) at h2
            rcases h2 with ⟨y, hy, rfl⟩
            simpa [latticeConj_involutive] using hy
          rw [hF] at hmemF hmemConj
          by_cases hp1 : p = 1
          · subst hp1
            have hF1 : ellipticF 1 τ = Submodule.span ℂ {ellipticFrameVec τ} := by simp [ellipticF]
            rw [hF1, Submodule.mem_span_singleton] at hmemF
            rcases hmemF with ⟨a, ha⟩
            have ha0 : a ≠ 0 := by
              intro h0
              apply hne
              apply eC.injective
              rw [map_zero, ← ha, h0, zero_smul]
            rw [← ha]
            have hval :
                Complex.I ^ (2 * (1 : ℤ) - 1) *
                  ((a • ellipticFrameVec τ) 1 * star ((a • ellipticFrameVec τ) 0) -
                   (a • ellipticFrameVec τ) 0 * star ((a • ellipticFrameVec τ) 1)) =
                ((2 * (Complex.normSq a * τ.1.im) : ℝ) : ℂ) := by
              simp only [ellipticFrameVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
                Matrix.cons_val_one, mul_one, star_mul']
              apply Complex.ext
              · simp [Complex.normSq_apply]; ring
              · simp [Complex.normSq_apply]; ring
            rw [hval]
            have hpos : (0 : ℝ) < 2 * (Complex.normSq a * τ.1.im) :=
              mul_pos (by norm_num) (mul_pos (Complex.normSq_pos.mpr ha0) hτ)
            exact Complex.zero_lt_real.mpr hpos
          · by_cases hp0 : p = 0
            · subst hp0
              have hF1 : ellipticF (1 - 0) τ = Submodule.span ℂ {ellipticFrameVec τ} := by
                simp [ellipticF]
              rw [hF1, Submodule.mem_span_singleton] at hmemConj
              rcases hmemConj with ⟨a, ha⟩
              rw [hconj] at ha
              have hx_eq : eC x = fun i ↦ star (a * ellipticFrameVec τ i) := by
                ext i
                have hi := congr_fun ha i
                have := congrArg star hi
                simpa using this.symm
              have ha0 : a ≠ 0 := by
                intro h0
                apply hne
                apply eC.injective
                rw [map_zero, hx_eq, h0]
                ext i; simp
              rw [hx_eq]
              have hval :
                  Complex.I ^ (2 * (0 : ℤ) - 1) *
                    (star (a * ellipticFrameVec τ 1) * star (star (a * ellipticFrameVec τ 0)) -
                     star (a * ellipticFrameVec τ 0) * star (star (a * ellipticFrameVec τ 1))) =
                  ((2 * (Complex.normSq a * τ.1.im) : ℝ) : ℂ) := by
                have hI : Complex.I ^ (2 * (0 : ℤ) - 1) = -Complex.I := by
                  rw [show (2 * (0 : ℤ) - 1 : ℤ) = -1 by norm_num, zpow_neg_one, Complex.inv_I]
                rw [hI]
                simp only [star_star, ellipticFrameVec, Matrix.cons_val_zero, Matrix.cons_val_one,
                  mul_one]
                apply Complex.ext
                · simp [Complex.normSq_apply]; ring
                · simp [Complex.normSq_apply]; ring
              rw [hval]
              have hpos : (0 : ℝ) < 2 * (Complex.normSq a * τ.1.im) :=
                mul_pos (by norm_num) (mul_pos (Complex.normSq_pos.mpr ha0) hτ)
              exact Complex.zero_lt_real.mpr hpos
            · exfalso
              by_cases hlt : p ≤ 0
              · have hbot : ellipticF (1 - p) τ = ⊥ := by
                  unfold ellipticF
                  have h1 : ¬(1 - p ≤ 0) := by omega
                  have h2 : (1 - p : ℤ) ≠ 1 := by omega
                  simp [h1, h2]
                rw [hbot] at hmemConj
                have hx0 : eC x = 0 := by
                  rw [hconj] at hmemConj
                  ext i
                  have := congrArg star (congr_fun hmemConj i)
                  simpa using this
                exact hne (eC.injective (by simpa using hx0))
              · have hbot : ellipticF p τ = ⊥ := by unfold ellipticF; simp [hlt, hp1]
                rw [hbot] at hmemF
                exact hne (eC.injective (by simpa using hmemF)) }
  · simp only [ellipticPolForm, hk, ↓reduceDIte]
    have : Subsingleton (weightGradedRat (ellipticFiberMHS τ).WQ k) :=
      subsingleton_ellipticGraded τ hk
    exact isRationalPolarization_zero_of_subsingleton _

/-- **Concrete Non-Constant Example:** The universal elliptic weight-1 polarized integral variation
of Hodge structure over the upper half-plane `ℍ`. -/
def upperHalfPlaneEllipticIVHS : GradedPolarizableIVMHS ℂ HPlane where
  L := constZ2LocalSystem HPlane
  fiberMHS τ :=
    { mhs := ellipticFiberMHS τ
      polForm := ellipticPolForm τ
      isPolarized := ellipticFiber_isPolarized τ }
  WQ_flat b b' γ k := by
    rw [constZ2_qTransport_eq_refl]
    exact Submodule.map_id _
  holomorphic p := by
    intro b₁
    refine ⟨Set.univ, simplyConnected_univ_HPlane, Set.mem_univ _, isOpen_univ, ?_⟩
    by_cases hp0 : p ≤ 0
    · refine ⟨2, fun i _ ↦ Pi.single i (1 : ℂ), ?_, ?_⟩
      · intro i
        have hconst : (constZ2LocalSystem HPlane).flatCoord Set.univ
            simplyConnected_univ_HPlane ⟨b₁, Set.mem_univ _⟩
            (fun _ ↦ Pi.single i (1 : ℂ)) = fun _ ↦ Pi.single i (1 : ℂ) := by
          funext τ
          simp only [IntegralLocalSystem.flatCoord, IntegralLocalSystem.flatTransport,
            Set.mem_univ, ↓reduceDIte, constZ2_cTransport_eq_refl]
          rfl
        show IsHolomorphicOn ℂ _ Set.univ
        rw [hconst]
        exact contMDiffOn_const
      · intro τ _
        have hpi : (fun i : Fin 2 ↦ (Pi.single i (1 : ℂ) : Fin 2 → ℂ)) = Pi.basisFun ℂ (Fin 2) := by
          ext i j; simp
        constructor
        · change LinearIndependent ℂ (fun i : Fin 2 ↦ (Pi.single i (1 : ℂ) : Fin 2 → ℂ))
          rw [hpi]
          exact (Pi.basisFun ℂ (Fin 2)).linearIndependent
        · change Submodule.span ℂ (Set.range fun i : Fin 2 ↦ (Pi.single i (1 : ℂ) : Fin 2 → ℂ)) =
            ellipticF p τ
          rw [hpi, (Pi.basisFun ℂ (Fin 2)).span_eq]
          simp [ellipticF, hp0]
    · by_cases hp1 : p = 1
      · subst hp1
        refine ⟨1, fun _ τ ↦ ellipticFrameVec τ, ?_, ?_⟩
        · intro _
          have hcoord_eq :
              coordEquiv ((constZ2LocalSystem HPlane).cFiber b₁) ∘
                (constZ2LocalSystem HPlane).flatCoord Set.univ
                  simplyConnected_univ_HPlane ⟨b₁, Set.mem_univ _⟩
                  (fun τ ↦ ellipticFrameVec τ) =
              fun τ : HPlane ↦ coordEquiv (Fin 2 → ℂ) ![τ.1, 1] := by
            funext τ
            simp only [Function.comp_apply, IntegralLocalSystem.flatCoord,
              IntegralLocalSystem.flatTransport, Set.mem_univ, ↓reduceDIte,
              constZ2_cTransport_eq_refl]
            rfl
          show IsHolomorphicOn ℂ _ Set.univ
          unfold IsHolomorphicOn
          rw [hcoord_eq]
          let e0 := coordEquiv (Fin 2 → ℂ) ![1, 0]
          let e1 := coordEquiv (Fin 2 → ℂ) ![0, 1]
          have hlin : (fun τ : HPlane ↦ coordEquiv (Fin 2 → ℂ) ![τ.1, 1]) =
              fun τ : HPlane ↦ τ.1 • e0 + e1 := by
            funext τ
            have hv : ![τ.1, (1 : ℂ)] = τ.1 • ![1, 0] + ![0, 1] := by
              ext i; fin_cases i <;> simp
            rw [hv, map_add, map_smul]
          rw [hlin]
          have hval : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Subtype.val : HPlane → ℂ) Set.univ :=
            contMDiff_subtype_val.contMDiffOn
          exact (hval.smul contMDiffOn_const).add contMDiffOn_const
        · intro τ _
          constructor
          · change LinearIndependent ℂ (fun _ : Fin 1 ↦ ellipticFrameVec τ)
            rw [linearIndependent_unique_iff]
            intro h0
            have h1 := congr_fun h0 1
            simp [ellipticFrameVec] at h1
          · change Submodule.span ℂ (Set.range fun _ : Fin 1 ↦ ellipticFrameVec τ) = ellipticF 1 τ
            simp [ellipticF, Set.range_const]
      · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun τ _ ↦ ?_⟩
        refine ⟨linearIndependent_empty_type, ?_⟩
        have hbot : ellipticF p τ = ⊥ := by unfold ellipticF; simp [hp0, hp1]
        change Submodule.span ℂ (Set.range fun i : Fin 0 ↦ (Fin.elim0 i : HPlane → Fin 2 → ℂ) τ) =
          ellipticF p τ
        simp [hbot]
  transversal := by
    intro p U hU b₀ _ s _ hs b v
    by_cases hp : p ≤ 1
    · have htop : ellipticF (p - 1) b = ⊤ := by
        unfold ellipticF
        have hle : p - 1 ≤ 0 := by omega
        simp [hle]
      change _ ∈ ellipticF (p - 1) b
      rw [htop]; trivial
    · have hbot : ellipticF p = fun _ ↦ ⊥ := by
        funext τ
        unfold ellipticF
        have h1 : ¬(p ≤ 0) := by omega
        have h2 : p ≠ 1 := by omega
        simp [h1, h2]
      have hs0 : (constZ2LocalSystem HPlane).flatCoord U hU b₀ s = 0 := by
        funext τ
        by_cases hτ : τ ∈ U
        · have hsb : s τ = 0 := by
            have hmem : s τ ∈ ellipticF p τ := hs τ hτ
            rw [hbot] at hmem
            exact hmem
          simp [IntegralLocalSystem.flatCoord, hτ, hsb]
        · simp [IntegralLocalSystem.flatCoord, hτ]
      have hconn0 : (constZ2LocalSystem HPlane).connection ℂ U hU b₀ s b v = 0 := by
        unfold IntegralLocalSystem.connection flatDeriv
        rw [hs0]
        have hcomp : coordEquiv ((constZ2LocalSystem HPlane).cFiber b₀) ∘
            (0 : HPlane → (constZ2LocalSystem HPlane).cFiber b₀) = fun _ ↦ 0 := by
          funext _; simp
        rw [hcomp, mfderiv_const]
        change ((constZ2LocalSystem HPlane).flatTransport U hU b b₀).symm
          ((coordEquiv ((constZ2LocalSystem HPlane).cFiber b₀)).symm 0) = 0
        rw [map_zero, map_zero]
      rw [hconn0]
      exact Submodule.zero_mem _
  pol_flat b b' γ k x y := by
    have htr : ∀ z : weightGradedRat (ellipticFiberMHS b).WQ k,
        gradedQTransport (constZ2LocalSystem HPlane)
          (fun j c ↦ (ellipticFiberMHS c).WQ j)
          (fun c c' γ' j ↦ by
            rw [constZ2_qTransport_eq_refl]
            exact Submodule.map_id _)
          γ k z = z := by
      intro z
      obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hq : ((constZ2LocalSystem HPlane).qTransport γ) u = u := by
        rw [constZ2_qTransport_eq_refl]; rfl
      change Submodule.Quotient.mk
          (⟨((constZ2LocalSystem HPlane).qTransport γ) u, _⟩ : (ellipticFiberMHS b').WQ k) =
        Submodule.Quotient.mk (⟨u, hu⟩ : (ellipticFiberMHS b).WQ k)
      congr 1
      exact Subtype.ext hq
    rw [htr x, htr y]
    rfl

theorem elliptic_deligneSplitting_10 (τ : HPlane) :
    ellipticFrameVec τ ∈ (ellipticFiberMHS τ).deligneSplitting 1 0 := by
  rw [ellipticFiberMHS, MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq _ _ _
    (by norm_num)]
  refine ⟨?_, ?_⟩
  · change ellipticFrameVec τ ∈ ellipticF 1 τ
    simp [ellipticF]
  · change ellipticFrameVec τ ∈
      (ellipticF (1 - 1) τ).map (latticeConj isBaseChange_vec2IntToComplex)
    have htop : ellipticF (1 - 1) τ = ⊤ := by simp [ellipticF]
    rw [htop]
    exact ⟨latticeConj isBaseChange_vec2IntToComplex (ellipticFrameVec τ), trivial,
      latticeConj_involutive _ _⟩

theorem elliptic_deligneSplitting_01 (τ : HPlane) :
    ![star τ.1, 1] ∈ (ellipticFiberMHS τ).deligneSplitting 0 1 := by
  rw [ellipticFiberMHS, MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq _ _ _
    (by norm_num)]
  refine ⟨?_, ?_⟩
  · change ![star τ.1, 1] ∈ ellipticF 0 τ
    simp [ellipticF]
  · change ![star τ.1, 1] ∈
      (ellipticF (1 - 0) τ).map (latticeConj isBaseChange_vec2IntToComplex)
    refine ⟨ellipticFrameVec τ, by simp [ellipticF], ?_⟩
    ext j; fin_cases j <;> simp [vec2_latticeConj_apply, ellipticFrameVec]

/-- **Concrete Hodge Locus Theorem for variation of mixed Hodge structure:**
In the non-constant universal elliptic weight-1 IVHS over `ℍ`, the CM point `τ₀ = i` lies in
the **Hodge locus** (`M_i < M_ℍ`). -/
theorem i_isHodgeLocusPoint_upperHalfPlane :
    let τ₀ : HPlane := ⟨Complex.I, by simp [HPlane]⟩
    upperHalfPlaneEllipticIVHS.IsHodgeLocusPoint Set.univ simplyConnected_univ_HPlane
      ⟨τ₀, Set.mem_univ _⟩ vec2RatBasis ⟨τ₀, Set.mem_univ _⟩ := by
  intro τ₀
  let b₀ : (Set.univ : Set HPlane) := ⟨τ₀, Set.mem_univ _⟩
  have hle :
      upperHalfPlaneEllipticIVHS.markedFiberMT Set.univ simplyConnected_univ_HPlane
        b₀ vec2RatBasis b₀ ≤
      upperHalfPlaneEllipticIVHS.genericMumfordTateGroupOn Set.univ simplyConnected_univ_HPlane
        b₀ vec2RatBasis Set.univ :=
    upperHalfPlaneEllipticIVHS.markedFiberMT_le_generic Set.univ simplyConnected_univ_HPlane
      b₀ vec2RatBasis (Set.mem_univ b₀)
  refine lt_of_le_of_ne hle ?_
  have hmb : ∀ b : (Set.univ : Set HPlane),
      upperHalfPlaneEllipticIVHS.markedBasis Set.univ simplyConnected_univ_HPlane
        b₀ vec2RatBasis b = vec2RatBasis := by
    intro b
    ext j
    simp only [GradedPolarizableIVMHS.markedBasis, IntegralLocalSystem.qFlatTransport,
      upperHalfPlaneEllipticIVHS, constZ2_qTransport_eq_refl]
    rfl
  have hcb : complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis =
      Pi.basisFun ℂ (Fin 2) := by
    ext j k
    change (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis j) k =
      Pi.basisFun ℂ (Fin 2) j k
    rw [vec2_complexBasis_apply]
    simp
  have hval : ∀ (b : (Set.univ : Set HPlane)) (zw : ℂˣ × ℂˣ) (i j : Fin 2),
      ((autToGL (upperHalfPlaneEllipticIVHS.L.hℚ b.1) (upperHalfPlaneEllipticIVHS.L.hℂ b.1)
        (upperHalfPlaneEllipticIVHS.markedBasis Set.univ simplyConnected_univ_HPlane
          b₀ vec2RatBasis b)
        (deligneBigradingHom (upperHalfPlaneEllipticIVHS.fiberMHS b.1).mhs zw) :
        Matrix (Fin 2) (Fin 2) ℂ) i j) =
      deligneBigradingHom (ellipticFiberMHS b.1) zw (Pi.single j 1) i := by
    intro b zw i j
    rw [hmb b]
    change LinearMap.toMatrix
      (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis)
      (complexBasis isBaseChange_vec2IntToRat isBaseChange_vec2IntToComplex vec2RatBasis)
      (deligneBigradingHom (ellipticFiberMHS b.1) zw).toLinearMap i j = _
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, hcb]
    simp
  -- Step 1: `markedFiberMT b₀ ≤ resQiGm`.
  have hM_le_res :
      upperHalfPlaneEllipticIVHS.markedFiberMT Set.univ simplyConnected_univ_HPlane
        b₀ vec2RatBasis b₀ ≤ resQiGm := by
    apply smallestQAlgebraicSubgroup_le isQAlgebraicSubgroup_resQiGm
    rintro _ ⟨⟨z, w⟩, rfl⟩
    dsimp only
    have hv1 := deligneBigradingHom_apply_mem (ellipticFiberMHS τ₀) z w
      (elliptic_deligneSplitting_10 τ₀)
    have hv2 := deligneBigradingHom_apply_mem (ellipticFiberMHS τ₀) z w
      (elliptic_deligneSplitting_01 τ₀)
    have he0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) =
        (-(Complex.I / 2)) • ellipticFrameVec τ₀ + (Complex.I / 2) • ![star τ₀.1, 1] := by
      ext k; fin_cases k
      · simp [ellipticFrameVec, τ₀]; ring_nf; simp [Complex.I_sq]
      · simp [ellipticFrameVec, τ₀]
    have he1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) =
        ((1 / 2 : ℂ)) • ellipticFrameVec τ₀ + ((1 / 2 : ℂ)) • ![star τ₀.1, 1] := by
      ext k; fin_cases k <;> (simp [ellipticFrameVec, τ₀]; try ring)
    refine ⟨?_, ?_⟩
    · rw [hval b₀ (z, w) 0 0, hval b₀ (z, w) 1 1]
      change deligneBigradingHom (ellipticFiberMHS τ₀) (z, w) (Pi.single 0 1) 0 =
        deligneBigradingHom (ellipticFiberMHS τ₀) (z, w) (Pi.single 1 1) 1
      rw [he0, he1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hv1, hv2]
      simp [ellipticFrameVec, τ₀]
      ring_nf
      simp [Complex.I_sq]
      ring
    · rw [hval b₀ (z, w) 0 1, hval b₀ (z, w) 1 0]
      change deligneBigradingHom (ellipticFiberMHS τ₀) (z, w) (Pi.single 1 1) 0 =
        -(deligneBigradingHom (ellipticFiberMHS τ₀) (z, w) (Pi.single 0 1) 1)
      rw [he0, he1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hv1, hv2]
      simp [ellipticFrameVec, τ₀]
      ring
  -- Step 2: At `τ₁ = 2i`, `deligneBigradingHom (2, 1)` leaves `resQiGm`.
  let τ₁ : HPlane := ⟨2 * Complex.I, by simp [HPlane]⟩
  let b₁ : (Set.univ : Set HPlane) := ⟨τ₁, Set.mem_univ _⟩
  let u2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let g₁ := autToGL (upperHalfPlaneEllipticIVHS.L.hℚ b₁.1) (upperHalfPlaneEllipticIVHS.L.hℂ b₁.1)
    (upperHalfPlaneEllipticIVHS.markedBasis Set.univ simplyConnected_univ_HPlane
      b₀ vec2RatBasis b₁)
    (deligneBigradingHom (upperHalfPlaneEllipticIVHS.fiberMHS b₁.1).mhs (u2, 1))
  have hg₁_mem : g₁ ∈ upperHalfPlaneEllipticIVHS.genericMumfordTateGroupOn Set.univ
      simplyConnected_univ_HPlane b₀ vec2RatBasis Set.univ := by
    apply upperHalfPlaneEllipticIVHS.markedFiberMT_le_generic Set.univ simplyConnected_univ_HPlane
      b₀ vec2RatBasis (Set.mem_univ b₁)
    exact subset_smallestQAlgebraicSubgroup _ ⟨(u2, 1), rfl⟩
  have hg₁_not_res : g₁ ∉ resQiGm := by
    intro hmem
    have h01_eq := hmem.2
    have hv1 := deligneBigradingHom_apply_mem (ellipticFiberMHS τ₁) u2 1
      (elliptic_deligneSplitting_10 τ₁)
    have hv2 := deligneBigradingHom_apply_mem (ellipticFiberMHS τ₁) u2 1
      (elliptic_deligneSplitting_01 τ₁)
    have he0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) =
        (-(Complex.I / 4)) • ellipticFrameVec τ₁ + (Complex.I / 4) • ![star τ₁.1, 1] := by
      ext k; fin_cases k
      · simp [ellipticFrameVec, τ₁]; ring_nf; simp [Complex.I_sq]
      · simp [ellipticFrameVec, τ₁]
    have he1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) =
        ((1 / 2 : ℂ)) • ellipticFrameVec τ₁ + ((1 / 2 : ℂ)) • ![star τ₁.1, 1] := by
      ext k; fin_cases k <;> (simp [ellipticFrameVec, τ₁]; try ring)
    have h01 := hval b₁ (u2, 1) 0 1
    have h10 := hval b₁ (u2, 1) 1 0
    rw [h01, h10] at h01_eq
    change deligneBigradingHom (ellipticFiberMHS τ₁) (u2, 1) (Pi.single 1 1) 0 =
      -(deligneBigradingHom (ellipticFiberMHS τ₁) (u2, 1) (Pi.single 0 1) 1) at h01_eq
    rw [he0, he1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hv1, hv2] at h01_eq
    simp only [ellipticFrameVec, τ₁, u2, zpow_one, zpow_zero, mul_one, one_mul,
      Units.val_mk0, Units.val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_ofNat,
      Complex.star_def, Complex.conj_I] at h01_eq
    have him := congrArg Complex.im h01_eq
    simp at him
    norm_num at him
  intro heq
  exact hg₁_not_res (hM_le_res (heq.symm ▸ hg₁_mem))

end Example2_UpperHalfPlane

end MixedHodgeZP
