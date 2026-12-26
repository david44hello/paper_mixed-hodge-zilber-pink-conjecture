-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import MixedHodgeZP.VariationMHS

@[expose] public section

/-!
# smooth quasi-projective variety for the paper: Smooth Complex Quasi-Projective Varieties, Zariski Topology,
Strict Special Subvarieties, Base Defect, and Hodge Loci

Built directly on Mathlib's `Projectivization`, `MvPolynomial.IsHomogeneous`, and
`IsManifold 𝓘(ℂ, Fin d → ℂ) ω`, and connecting to `MixedHodgeZP.MumfordTate` and
`MixedHodgeZP.VariationMHS`.

## Definitions (matching the paper §§1.1, 6, 7; Hartshorne Ch. I; Khelifa §4)

* `CP n`: complex projective space `ℙ^n(ℂ) = Projectivization ℂ (Fin (n + 1) → ℂ)` equipped with
  its complex analytic quotient topology (`instTopologicalSpaceCP`) and its projective Zariski
  topology (`projZariskiTopology`), cut out by homogeneous polynomials `HomogPoly n`.
* `isClosed_analytic_of_isProjZariskiClosed`: every projective Zariski-closed subset of `ℙ^n(ℂ)`
  is closed in the complex analytic topology.
* `IsQuasiProjective S`: `S = V \ W ⊂ ℙ^n(ℂ)` for projective Zariski-closed sets `V, W`.
* `zariskiTopology S`, `IsRelZariskiClosed S`, `IsZariskiIrreducible S`, `IsZariskiDense S`,
  `zariskiDim S`: relative Zariski topology, irreducibility, Zariski density (proved equivalent to
  meeting the complement of every proper Zariski-closed subset), and Krull dimension.
* `SmoothQuasiProjectiveVariety n d`: a smooth irreducible `d`-dimensional complex
  quasi-projective variety `S ⊂ ℙ^n(ℂ)` with complex manifold structure
  `IsManifold 𝓘(ℂ, Fin d → ℂ) ω S` compatible with the standard affine charts of `ℙ^n(ℂ)`.
* `subvarietyMT`, `subvarietyFlagOrbitDim`, `baseDefect` (`e(Z) = d(Z) - dim Z`),
  `periodDefect` (`δ(Z) = d(Z) - r(Z)`), `IsStrictSpecialOn`, `fullHodgeLocusOn`,
  `pointwiseHodgeLocusOn`, `IsAtypicalSpecial`, `IsTypicalSpecial`, `typicalHodgeLocusOn`.

## Concrete Compiled Examples

1. **Affine line `𝔸¹ = ℙ¹ \ {[1 : 0]} ⊂ ℙ¹(ℂ)`** (`affineLineVariety`):
   proved `IsQuasiProjective`, `IsZariskiIrreducible`, `SmoothQuasiProjectiveVariety 1 1`,
   `zariskiDim = 1`, and `isZariskiDense_of_infinite_affineLine` (every infinite subset of `𝔸¹`
   is Zariski dense).
2. **Thrice-punctured projective line `ℙ¹ \ {0, 1, ∞} ⊂ ℙ¹(ℂ)`** (`thricePuncturedP1Variety`):
   proved `IsQuasiProjective`, `IsZariskiIrreducible`, `SmoothQuasiProjectiveVariety 1 1`,
   and `zariskiDim = 1`.
-/

noncomputable section

open Manifold Topology Filter
open scoped ContDiff

namespace MixedHodgeZP

/-! ### 1. Complex Projective Space `ℙ^n(ℂ)` and Its Two Topologies -/

section ProjectiveSpace

/-- Scaling property of a homogeneous polynomial: `P(c · v) = c^d P(v)`. -/
theorem mvPolynomial_isHomogeneous_eval_smul {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℂ} {d : ℕ} (hP : P.IsHomogeneous d) (c : ℂ) (v : σ → ℂ) :
    MvPolynomial.eval (c • v) P = c ^ d * MvPolynomial.eval v P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i : σ, m i = d := by
    have hcoeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hsum : ∑ i ∈ m.support, m i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hP hcoeff
    rw [← hsum]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simpa [Finsupp.mem_support_iff] using hi).symm
  have hprod : (∏ i : σ, (c • v) i ^ m i) =
      c ^ (∑ i : σ, m i) * ∏ i : σ, v i ^ m i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, hdeg]
  ring

/-- Evaluation of any multivariate polynomial on `ℂ^{n+1}` is continuous. -/
theorem continuous_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) :
    Continuous (fun v : Fin (n + 1) → ℂ ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hfun : (fun v : Fin (n + 1) → ℂ ↦ MvPolynomial.eval v (p + q)) =
        fun v ↦ MvPolynomial.eval v p + MvPolynomial.eval v q := by
      funext v; exact map_add _ _ _
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun v : Fin (n + 1) → ℂ ↦ MvPolynomial.eval v (p * MvPolynomial.X i)) =
        fun v ↦ MvPolynomial.eval v p * v i := by
      funext v; simp [map_mul, MvPolynomial.eval_X]
    rw [hfun]
    exact hp.mul (continuous_apply i)

/-- Vanishing of a homogeneous polynomial is independent of the homogeneous representative. -/
theorem homogVanishes_mk {n : ℕ} (P : HomogPoly n) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    homogVanishes P (Projectivization.mk ℂ v hv) ↔ MvPolynomial.eval v P.1 = 0 := by
  unfold homogVanishes
  set x := Projectivization.mk ℂ v hv
  have hmk : Projectivization.mk ℂ x.rep x.rep_nonzero = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep x
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨a, ha⟩
  rcases P.2 with ⟨d, hPd⟩
  have hscaled : MvPolynomial.eval x.rep P.1 = (a : ℂ) ^ d * MvPolynomial.eval v P.1 := by
    rw [← ha]
    exact mvPolynomial_isHomogeneous_eval_smul hPd (a : ℂ) v
  rw [hscaled, mul_eq_zero]
  simp [Units.ne_zero]

theorem isProjZariskiClosed_univ (n : ℕ) :
    IsProjZariskiClosed (Set.univ : Set (CP n)) :=
  ⟨∅, by ext x; simp [projZeroLocus]⟩

/-- A linear homogeneous equation `c₁ X_j - c₂ X_i` vanishes on `[v]` iff `c₁ v_j = c₂ v_i`. -/
def homogLinear2 {n : ℕ} (a b : ℂ) (i j : Fin (n + 1)) : HomogPoly n :=
  ⟨MvPolynomial.C a * MvPolynomial.X j - MvPolynomial.C b * MvPolynomial.X i,
    ⟨1, by
      have h1 : (MvPolynomial.C a * MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
        simpa [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin (n + 1)) a).mul (MvPolynomial.isHomogeneous_X ℂ j)
      have h2 : (MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
        simpa [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin (n + 1)) b).mul (MvPolynomial.isHomogeneous_X ℂ i)
      exact h1.sub h2⟩⟩

/-- Every singleton `{p} ⊆ ℙ^n(ℂ)` is projective Zariski-closed. -/
theorem isProjZariskiClosed_singleton {n : ℕ} (p : CP n) :
    IsProjZariskiClosed ({p} : Set (CP n)) := by
  let v : Fin (n + 1) → ℂ := p.rep
  refine ⟨{ P : HomogPoly n | ∃ i j : Fin (n + 1), P = homogLinear2 (v i) (v j) i j }, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, projZeroLocus, Set.mem_ofPred_eq]
  constructor
  · rintro rfl P ⟨i, j, rfl⟩
    simp [homogVanishes, homogLinear2, v]
    ring
  · intro hall
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact p.rep_nonzero (funext h)
    have hx_i₀ : x.rep i₀ ≠ 0 := by
      intro hzero
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), x.rep j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact x.rep_nonzero (funext h)
      have hlin := hall (homogLinear2 (v i₀) (v j₀) i₀ j₀) ⟨i₀, j₀, rfl⟩
      simp only [homogVanishes, homogLinear2, map_sub, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, hzero, mul_zero, sub_zero, mul_eq_zero] at hlin
      exact hj₀ (hlin.resolve_left hi₀)
    let u : ℂˣ := Units.mk0 (x.rep i₀ / v i₀) (div_ne_zero hx_i₀ hi₀)
    have hvec : (u : ℂ) • v = x.rep := by
      ext j
      have hlin := hall (homogLinear2 (v i₀) (v j) i₀ j) ⟨i₀, j, rfl⟩
      simp only [homogVanishes, homogLinear2, map_sub, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, sub_eq_zero] at hlin
      change (x.rep i₀ / v i₀) * v j = x.rep j
      rw [div_mul_eq_mul_div, div_eq_iff hi₀]
      linear_combination -hlin
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
    exact ⟨u, hvec⟩

theorem isProjZariskiClosed_finite {n : ℕ} {F : Set (CP n)} (hF : F.Finite) :
    IsProjZariskiClosed F := by
  classical
  rcases hF.exists_finset_coe with ⟨s, rfl⟩
  clear hF
  induction s using Finset.induction_on with
  | empty => simpa using isProjZariskiClosed_empty n
  | insert a t _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact isProjZariskiClosed_union (isProjZariskiClosed_singleton a) ih

theorem isClosed_projZariski_iff {n : ℕ} {Z : Set (CP n)} :
    @IsClosed (CP n) (projZariskiTopology n) Z ↔ IsProjZariskiClosed Z := by
  let _ : TopologicalSpace (CP n) := projZariskiTopology n
  rw [← isOpen_compl_iff]
  change (Zᶜ)ᶜ ∈ { W : Set (CP n) | IsProjZariskiClosed W } ↔ IsProjZariskiClosed Z
  simp

/-- Every projective Zariski-closed subset of `ℙ^n(ℂ)` is closed in the complex analytic
(Euclidean quotient) topology. -/
theorem isClosed_analytic_of_isProjZariskiClosed {n : ℕ} {Z : Set (CP n)}
    (hZ : IsProjZariskiClosed Z) : IsClosed Z := by
  rcases hZ with ⟨F, rfl⟩
  rw [isClosed_coinduced]
  have hpre : cpQuotMap n ⁻¹' projZeroLocus F =
      ⋂ P ∈ F, { v : {w : Fin (n + 1) → ℂ // w ≠ 0} | MvPolynomial.eval v.1 P.1 = 0 } := by
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, projZeroLocus, Set.mem_ofPred_eq, Set.mem_iInter, cpQuotMap,
      homogVanishes_mk]
  rw [hpre]
  refine isClosed_biInter fun P _ ↦ ?_
  have hcont : Continuous (fun v : {w : Fin (n + 1) → ℂ // w ≠ 0} ↦ MvPolynomial.eval v.1 P.1) :=
    (continuous_mvPolynomial_eval P.1).comp continuous_subtype_val
  exact isClosed_eq hcont continuous_const

theorem affineOpen_eq_compl_zeroLocus {n : ℕ} (i : Fin (n + 1)) :
    affineOpen i = (projZeroLocus {homogPolyX i})ᶜ := by
  ext x
  simp [affineOpen, projZeroLocus, homogVanishes, homogPolyX, MvPolynomial.eval_X]

theorem isOpen_affineOpen {n : ℕ} (i : Fin (n + 1)) : IsOpen (affineOpen i) := by
  rw [affineOpen_eq_compl_zeroLocus]
  exact (isClosed_analytic_of_isProjZariskiClosed ⟨{homogPolyX i}, rfl⟩).isOpen_compl

theorem affineCoord_mk {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    affineCoord i (Projectivization.mk ℂ v hv) = fun j ↦ v j / v i := by
  ext j
  unfold affineCoord
  set x := Projectivization.mk ℂ v hv
  have hmk : Projectivization.mk ℂ x.rep x.rep_nonzero = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep x
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨a, ha⟩
  have hrep : ∀ k, x.rep k = (a : ℂ) * v k := fun k ↦ by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congr_fun ha.symm k
  rw [hrep j, hrep i, mul_div_mul_left _ _ (Units.ne_zero a)]

end ProjectiveSpace

/-! ### 2. Quasi-Projective Sets, Relative Zariski Topology, Irreducibility, Dimension, Density -/

section QuasiProjective

theorem isClosed_zariskiTopology_iff {n : ℕ} {S : Set (CP n)} {Z : Set S} :
    @IsClosed S (zariskiTopology S) Z ↔ IsRelZariskiClosed S Z := by
  let _ : TopologicalSpace (CP n) := projZariskiTopology n
  change @IsClosed S (TopologicalSpace.induced Subtype.val (projZariskiTopology n)) Z ↔ _
  rw [isClosed_induced_iff]
  simp only [IsRelZariskiClosed, isClosed_projZariski_iff]
  exact ⟨fun ⟨V, hV, hEq⟩ ↦ ⟨V, hV, hEq.symm⟩, fun ⟨V, hV, hEq⟩ ↦ ⟨V, hV, hEq.symm⟩⟩

theorem isRelZariskiClosed_univ {n : ℕ} (S : Set (CP n)) :
    IsRelZariskiClosed S Set.univ :=
  ⟨Set.univ, isProjZariskiClosed_univ n, rfl⟩

theorem isRelZariskiClosed_empty {n : ℕ} (S : Set (CP n)) :
    IsRelZariskiClosed S ∅ :=
  ⟨∅, isProjZariskiClosed_empty n, rfl⟩

/-- Every relative Zariski-closed subset of `S ⊆ ℙ^n(ℂ)` is closed in the subspace complex
analytic topology on `S`. -/
theorem isClosed_analytic_of_isRelZariskiClosed {n : ℕ} {S : Set (CP n)} {Z : Set S}
    (hZ : IsRelZariskiClosed S Z) : IsClosed Z := by
  rcases hZ with ⟨V, hV, rfl⟩
  exact (isClosed_analytic_of_isProjZariskiClosed hV).preimage continuous_subtype_val

/-- A subset `A ⊆ S` is Zariski dense iff it meets the complement of every proper
relatively Zariski-closed subset `Z ⊂ S`. -/
theorem isZariskiDense_iff {n : ℕ} {S : Set (CP n)} {A : Set S} :
    IsZariskiDense S A ↔
      ∀ Z : Set S, IsRelZariskiClosed S Z → Z ≠ Set.univ → ∃ x ∈ A, x ∉ Z := by
  unfold IsZariskiDense
  let _ : TopologicalSpace S := zariskiTopology S
  constructor
  · intro hA Z hZ hne
    have hopen : IsOpen Zᶜ := (isClosed_zariskiTopology_iff.mpr hZ).isOpen_compl
    have hnonempty : Zᶜ.Nonempty := Set.nonempty_compl.mpr hne
    rcases hA.inter_open_nonempty Zᶜ hopen hnonempty with ⟨x, hxZ, hxA⟩
    exact ⟨x, hxA, hxZ⟩
  · intro h
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hZ : IsRelZariskiClosed S Uᶜ := isClosed_zariskiTopology_iff.mp hU.isClosed_compl
    have hne : Uᶜ ≠ Set.univ := by
      intro heq
      rcases hUne with ⟨x, hx⟩
      have : x ∈ Uᶜ := heq ▸ Set.mem_univ x
      exact this hx
    rcases h Uᶜ hZ hne with ⟨x, hxA, hxU⟩
    exact ⟨x, by simpa using hxU, hxA⟩

/-- Every singleton `{x} ⊆ S` is relatively Zariski-closed and Zariski-irreducible. -/
theorem isRelZariskiClosed_singleton {n : ℕ} {S : Set (CP n)} (x : S) :
    IsRelZariskiClosed S ({x} : Set S) := by
  refine ⟨{x.1}, isProjZariskiClosed_singleton x.1, ?_⟩
  ext y
  simp [Subtype.ext_iff]

theorem isZariskiIrreducible_singleton {n : ℕ} {S : Set (CP n)} (x : S) :
    IsZariskiIrreducible S ({x} : Set S) := by
  let _ : TopologicalSpace S := zariskiTopology S
  exact isIrreducible_singleton

theorem isRelZariskiClosed_finite {n : ℕ} {S : Set (CP n)} {F : Set S} (hF : F.Finite) :
    IsRelZariskiClosed S F := by
  refine ⟨Subtype.val '' F, isProjZariskiClosed_finite (hF.image Subtype.val), ?_⟩
  ext y
  simp

/-- Every finite Zariski-irreducible subset of `S` is a singleton. -/
theorem eq_singleton_of_finite_isZariskiIrreducible {n : ℕ} {S : Set (CP n)} {Z : Set S}
    (hfin : Z.Finite) (hirr : IsZariskiIrreducible S Z) :
    ∃ x : S, Z = {x} := by
  rcases hirr.1 with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  by_contra hne
  let _ : TopologicalSpace S := zariskiTopology S
  have hcl1 : IsClosed ({x} : Set S) :=
    isClosed_zariskiTopology_iff.mpr (isRelZariskiClosed_singleton x)
  have hcl2 : IsClosed (Z \ {x}) :=
    isClosed_zariskiTopology_iff.mpr (isRelZariskiClosed_finite (hfin.sdiff))
  have hsub : Z ⊆ ({x} : Set S) ∪ (Z \ {x}) := fun y hy ↦ by
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ⟨hy, hyx⟩
  have hpre : IsPreirreducible Z := hirr.2
  rw [isPreirreducible_iff_isClosed_union_isClosed] at hpre
  rcases hpre ({x} : Set S) (Z \ {x}) hcl1 hcl2 hsub with h1 | h2
  · exact hne (Set.Subset.antisymm h1 (Set.singleton_subset_iff.mpr hx))
  · exact (h2 hx).2 rfl

theorem zariskiDim_mono {n : ℕ} {S : Set (CP n)} {Z₁ Z₂ : Set S} (h : Z₁ ⊆ Z₂) :
    zariskiDim S Z₁ ≤ zariskiDim S Z₂ := by
  refine sSup_le_sSup ?_
  rintro d ⟨k, rfl, c, hmono, hcl, hirr, hsub⟩
  exact ⟨k, rfl, c, hmono, hcl, hirr, fun i ↦ (hsub i).trans h⟩

theorem zariskiDim_singleton {n : ℕ} {S : Set (CP n)} (x : S) :
    zariskiDim S ({x} : Set S) = 0 := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro d ⟨k, rfl, c, hmono, _, hirr, hsub⟩
    cases k with
    | zero => exact le_refl 0
    | succ m =>
      exfalso
      have h0ne : (c 0).Nonempty := (hirr 0).1
      have h0eq : c 0 = {x} := Set.Subset.antisymm (hsub 0) (by
        rcases h0ne with ⟨y, hy⟩
        have hyx : y = x := Set.mem_singleton_iff.mp (hsub 0 hy)
        subst hyx
        exact Set.singleton_subset_iff.mpr hy)
      have hlt : c 0 ⊂ c ⟨1, by omega⟩ :=
        hmono (show (⟨0, by omega⟩ : Fin (m + 2)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have hsub1 : c ⟨1, by omega⟩ ⊆ c 0 := h0eq.symm ▸ hsub ⟨1, by omega⟩
      exact hlt.not_subset hsub1
  · exact bot_le

/-- If `Z₁ ⊂ Z₂` with `Z₁` nonempty, `Z₂` irreducible Zariski-closed, and `dim Z₁ < ⊤`,
then `dim Z₁ < dim Z₂`. -/
theorem zariskiDim_lt_of_ssubset {n : ℕ} {S : Set (CP n)} {Z₁ Z₂ : Set S}
    (hZ₁_ne : Z₁.Nonempty)
    (hZ₂_cl : IsRelZariskiClosed S Z₂) (hZ₂_irr : IsZariskiIrreducible S Z₂)
    (hss : Z₁ ⊂ Z₂) (hfin : zariskiDim S Z₁ ≠ ⊤) :
    zariskiDim S Z₁ < zariskiDim S Z₂ := by
  lift zariskiDim S Z₁ to ℕ using hfin with k hk
  have hex : ∃ c : Fin (k + 1) → Set S,
      StrictMono c ∧
      (∀ i, IsRelZariskiClosed S (c i)) ∧
      (∀ i, IsZariskiIrreducible S (c i)) ∧
      (∀ i, c i ⊆ Z₁) := by
    by_cases hk0 : k = 0
    · subst hk0
      rcases hZ₁_ne with ⟨x, hx⟩
      refine ⟨fun _ ↦ {x}, fun i j hij ↦ by omega,
        fun _ ↦ isRelZariskiClosed_singleton x,
        fun _ ↦ isZariskiIrreducible_singleton x,
        fun _ ↦ Set.singleton_subset_iff.mpr hx⟩
    · by_contra hno
      have hle : zariskiDim S Z₁ ≤ ((k - 1 : ℕ) : ℕ∞) := by
        refine sSup_le ?_
        rintro d ⟨m, rfl, c, hmono, hcl, hirr, hsub⟩
        have hm_le : (m : ℕ∞) ≤ (k : ℕ∞) := by
          rw [hk]
          exact le_sSup ⟨m, rfl, c, hmono, hcl, hirr, hsub⟩
        have hm_le_nat : m ≤ k := Nat.cast_le.mp hm_le
        have hm_ne : m ≠ k := by
          rintro rfl
          exact hno ⟨c, hmono, hcl, hirr, hsub⟩
        exact Nat.cast_le.mpr (by omega)
      rw [← hk] at hle
      have hle_nat : k ≤ k - 1 := Nat.cast_le.mp hle
      omega
  rcases hex with ⟨c, hmono, hcl, hirr, hsub⟩
  let c' : Fin (k + 2) → Set S := Fin.snoc (α := fun _ ↦ Set S) c Z₂
  have hmono' : StrictMono c' := by
    intro i j hij
    by_cases hj : j.val < k + 1
    · have hi : i.val < k + 1 := lt_trans hij hj
      change (Fin.snoc (α := fun _ ↦ Set S) c Z₂ i : Set S) ⊂
        (Fin.snoc (α := fun _ ↦ Set S) c Z₂ j : Set S)
      rw [show i = Fin.castSucc ⟨i.val, hi⟩ by ext; rfl,
          show j = Fin.castSucc ⟨j.val, hj⟩ by ext; rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hmono hij
    · have hjlast : j = Fin.last (k + 1) := by ext; simp only [Fin.val_last]; omega
      have hi : i.val < k + 1 := lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
      rw [hjlast, show i = Fin.castSucc ⟨i.val, hi⟩ by ext; rfl]
      change (Fin.snoc (α := fun _ ↦ Set S) c Z₂ (Fin.castSucc ⟨i.val, hi⟩) : Set S) ⊂
        (Fin.snoc (α := fun _ ↦ Set S) c Z₂ (Fin.last (k + 1)) : Set S)
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact lt_of_le_of_lt (hsub ⟨i.val, hi⟩) hss
  have hcl' : ∀ i, IsRelZariskiClosed S (c' i) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [c'] using hZ₂_cl
    · simpa [c'] using hcl j
  have hirr' : ∀ i, IsZariskiIrreducible S (c' i) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [c'] using hZ₂_irr
    · simpa [c'] using hirr j
  have hsub' : ∀ i, c' i ⊆ Z₂ := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [c']
    · simpa [c'] using (hsub j).trans hss.subset
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤ zariskiDim S Z₂ :=
    le_sSup ⟨k + 1, rfl, c', hmono', hcl', hirr', hsub'⟩
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hge

end QuasiProjective

/-! ### 3. Smooth Complex Quasi-Projective Varieties -/

section SmoothVariety


end SmoothVariety

/-! ### 4. the paper §1.1: Strict Special Subvarieties, Defects, and Hodge Loci on `S` -/

section HodgeLocusOnVariety

variable {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)

/-- Generic Mumford–Tate group `M_Z ≤ GL ι ℂ` of a subset `Z ⊆ S.carrier` evaluated in a flat
local marking on a simply connected open subset `U ⊆ S.carrier`.
Source: the paper §1.1. -/
def subvarietyMT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (_hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))
    (Z : Set S.carrier) : Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
  V.genericMumfordTateGroupOn U hU b₀ basis₀ (Subtype.val ⁻¹' Z)

/-- Flag-orbit dimension `d(Z) = dim_ℂ (M_Z(ℂ) · F_z)` at a marked point `z ∈ U`.
Source: the paper §1.1 & Lemma 2.1. -/
def subvarietyFlagOrbitDim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))
    (Z : Set S.carrier) (z : U) : ℕ :=
  flagOrbitDim (subvarietyMT S V U hU_open hU b₀ basis₀ Z)
    (coordFiltration (V.markedBasis U hU b₀ basis₀ z) (V.fiberMHS z).mhs)

/-- A **strict special subvariety** `Z ⊂ S` (evaluated in a marked simply connected open `U ⊆ S`
meeting `Z`): a proper, relatively Zariski-closed, Zariski-irreducible subset `Z ⊂ S` meeting `U`
that is maximal for its generic Mumford–Tate group `M_Z` among irreducible Zariski-closed
enlargements `Z ⊂ Z' ⊆ S` (including `Z' = S`, so `M_Z < M_S`).
Source: the paper §1.1; Khelifa Def. 4.8 & Cor. 4.10. -/
def IsStrictSpecialOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))
    (Z : Set S.carrier) : Prop :=
  IsRelZariskiClosed S.carrier Z ∧
  IsZariskiIrreducible S.carrier Z ∧
  Z ≠ Set.univ ∧
  (Z ∩ U).Nonempty ∧
  ∀ Z' : Set S.carrier,
    IsRelZariskiClosed S.carrier Z' →
    IsZariskiIrreducible S.carrier Z' →
    Z ⊂ Z' →
    subvarietyMT S V U hU_open hU b₀ basis₀ Z < subvarietyMT S V U hU_open hU b₀ basis₀ Z'

/-- A strict special subvariety `Z` has generic Mumford–Tate group strictly smaller than `M_S`. -/
theorem IsStrictSpecialOn.mt_lt_ambient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier}
    {U : Set S.carrier} {hU_open : IsOpen U} {hU : SimplyConnectedSpace U}
    {b₀ : U} {basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)} {Z : Set S.carrier}
    (hZ : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z) :
    subvarietyMT S V U hU_open hU b₀ basis₀ Z <
      subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ :=
  hZ.2.2.2.2 Set.univ (isRelZariskiClosed_univ S.carrier) S.irreducible
    (Set.ssubset_univ_iff.mpr hZ.2.2.1)

/-- The **full Hodge locus** on `U`: union of all strict special subvarieties meeting `U`.
Source: the paper §1.1; Khelifa Def. 4.8. -/
def fullHodgeLocusOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) : Set S.carrier :=
  ⋃ (Z : Set S.carrier) (_hZ : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z), Z

/-- The pointwise Hodge locus on `U`: points `s ∈ U` where `M_s < M_U`. -/
def pointwiseHodgeLocusOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) : Set S.carrier :=
  { s : S.carrier | ∃ hs : s ∈ U, V.IsHodgeLocusPoint U hU b₀ basis₀ ⟨s, hs⟩ }

/-- Every point of `U` lying on a strict special subvariety belongs to the pointwise Hodge locus
(`M_s ≤ M_Z < M_S`). -/
theorem fullHodgeLocusOn_inter_subset_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀)) :
    fullHodgeLocusOn S V U hU_open hU b₀ basis₀ ∩ U ⊆
      pointwiseHodgeLocusOn S V U hU b₀ basis₀ := by
  rintro s ⟨hsHL, hsU⟩
  simp only [fullHodgeLocusOn, Set.mem_iUnion, exists_prop] at hsHL
  rcases hsHL with ⟨Z, hZ, hsZ⟩
  refine ⟨hsU, ?_⟩
  have hle : V.markedFiberMT U hU b₀ basis₀ ⟨s, hsU⟩ ≤
      subvarietyMT S V U hU_open hU b₀ basis₀ Z :=
    V.markedFiberMT_le_generic U hU b₀ basis₀ (S := Subtype.val ⁻¹' Z) hsZ
  have hlt := hZ.mt_lt_ambient S
  simpa [GradedPolarizableIVMHS.IsHodgeLocusPoint, subvarietyMT] using lt_of_le_of_lt hle hlt

/-- **Atypical** strict special subvariety: `δ(Z) < δ(S)` or its period image lies in the singular
locus of the period image of `S` (the paper §1.1; Khelifa Def. 4.16; BKU Def. 2.2). -/
def IsAtypicalSpecial (dZ rZ dS rS : ℕ) (inPeriodSing : Prop) : Prop :=
  periodDefect dZ rZ < periodDefect dS rS ∨ inPeriodSing

/-- **Typical** strict special subvariety: strict special and not atypical (the paper §1.1). -/
def IsTypicalSpecial (dZ rZ dS rS : ℕ) (inPeriodSing : Prop) : Prop :=
  ¬ IsAtypicalSpecial dZ rZ dS rS inPeriodSing

/-- The **typical Hodge locus** on `U` given period-image dimension `r` and period-singularity
predicate `inPeriodSing` on subvarieties. -/
def typicalHodgeLocusOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))
    (dS rS : ℕ)
    (dOf rOf : Set S.carrier → ℕ) (inPeriodSing : Set S.carrier → Prop) : Set S.carrier :=
  ⋃ (Z : Set S.carrier)
    (_hZ : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z ∧
      IsTypicalSpecial (dOf Z) (rOf Z) dS rS (inPeriodSing Z)), Z

end HodgeLocusOnVariety

/-! ### 5. Concrete Compiled Examples: `𝔸¹ ⊂ ℙ¹(ℂ)` and `ℙ¹ \ {0, 1, ∞} ⊂ ℙ¹(ℂ)` -/

section Examples_P1

/-- The affine line `𝔸¹ = ℙ¹ \ {[1 : 0]} = U₁ ⊂ ℙ¹(ℂ)`. -/
def affineLine : Set (CP 1) := affineOpen (1 : Fin 2)

/-- The point at infinity `∞ = [1 : 0] ∈ ℙ¹(ℂ)`. -/
def p1Inf : CP 1 :=
  Projectivization.mk ℂ ![1, 0] (by intro h; have := congr_fun h 0; simp at this)

/-- The affine embedding `z ↦ [z : 1]` of `ℂ` into `ℙ¹(ℂ)`. -/
def p1OfComplex (z : ℂ) : CP 1 :=
  Projectivization.mk ℂ ![z, 1] (by intro h; have := congr_fun h 1; simp at this)

theorem p1OfComplex_mem_affineLine (z : ℂ) : p1OfComplex z ∈ affineLine := by
  change (p1OfComplex z).rep 1 ≠ 0
  have h := (homogVanishes_mk (homogPolyX (1 : Fin 2)) ![z, 1]
    (by intro h; have := congr_fun h 1; simp at this)).not.mpr (by
      simp [homogPolyX, MvPolynomial.eval_X])
  simpa [homogVanishes, homogPolyX, MvPolynomial.eval_X, p1OfComplex] using h

theorem affineLine_eq_univ_diff_inf :
    affineLine = (Set.univ : Set (CP 1)) \ {p1Inf} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff, affineLine, affineOpen,
    Set.mem_ofPred_eq]
  constructor
  · intro hx1 hinf
    rw [hinf] at hx1
    have h0 := (homogVanishes_mk (homogPolyX (1 : Fin 2)) ![1, 0]
      (by intro h; have := congr_fun h 0; simp at this)).mpr (by
        simp [homogPolyX, MvPolynomial.eval_X])
    exact hx1 (by simpa [homogVanishes, homogPolyX, MvPolynomial.eval_X, p1Inf] using h0)
  · intro hne hx1
    apply hne
    have hx0 : x.rep 0 ≠ 0 := by
      intro h0
      apply x.rep_nonzero
      ext i
      fin_cases i
      · exact h0
      · exact hx1
    rw [← Projectivization.mk_rep x, p1Inf, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (x.rep 0) hx0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [hx1]

/-- `𝔸¹ = ℙ¹ \ {[1 : 0]}` is quasi-projective. -/
theorem isQuasiProjective_affineLine : IsQuasiProjective affineLine :=
  ⟨Set.univ, {p1Inf}, isProjZariskiClosed_univ 1, isProjZariskiClosed_singleton p1Inf,
    affineLine_eq_univ_diff_inf⟩

/-- Coordinate homeomorphism `𝔸¹ ≃ₜ (Fin 1 → ℂ)` given by `[z : 1] ↔ ![z]`. -/
def affineLineHomeomorph : affineLine ≃ₜ (Fin 1 → ℂ) where
  toFun x := ![x.1.rep 0 / x.1.rep 1]
  invFun w := ⟨p1OfComplex (w 0), p1OfComplex_mem_affineLine (w 0)⟩
  left_inv x := by
    ext
    change p1OfComplex (x.1.rep 0 / x.1.rep 1) = x.1
    have hx1 : x.1.rep 1 ≠ 0 := x.2
    set r0 := x.1.rep 0
    set r1 := x.1.rep 1
    have hr : x.1 = Projectivization.mk ℂ x.1.rep x.1.rep_nonzero := (Projectivization.mk_rep x.1).symm
    rw [p1OfComplex, hr, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 r1⁻¹ (inv_ne_zero hx1), ?_⟩
    ext i
    fin_cases i
    · change r1⁻¹ * r0 = r0 / r1
      ring
    · change r1⁻¹ * r1 = 1
      exact inv_mul_cancel₀ hx1
  right_inv w := by
    ext i
    fin_cases i
    have hcoord := congr_fun
      (affineCoord_mk (1 : Fin 2) ![w 0, 1] (by intro h; have := congr_fun h 1; simp at this)) 0
    simpa [affineCoord, p1OfComplex] using hcoord
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    have hUopen : IsOpen affineLine := isOpen_affineOpen (1 : Fin 2)
    have himg : IsOpen (Subtype.val '' ((fun x : affineLine ↦ ![x.1.rep 0 / x.1.rep 1]) ⁻¹' W)) := by
      rw [isOpen_coinduced]
      have hpre : cpQuotMap 1 ⁻¹'
          (Subtype.val '' ((fun x : affineLine ↦ ![x.1.rep 0 / x.1.rep 1]) ⁻¹' W)) =
          { v : {u : Fin 2 → ℂ // u ≠ 0} | v.1 1 ≠ 0 ∧ ![v.1 0 / v.1 1] ∈ W } := by
        ext ⟨v, hv⟩
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, cpQuotMap]
        constructor
        · rintro ⟨⟨x, hx⟩, hxW, hxEq⟩
          have hcoord0 := congr_fun (affineCoord_mk (1 : Fin 2) v hv) 0
          rw [← hxEq] at hcoord0
          have hv1 : v 1 ≠ 0 := by
            intro hv1
            have h0 := (homogVanishes_mk (homogPolyX (1 : Fin 2)) v hv).mpr (by
              simp [homogPolyX, MvPolynomial.eval_X, hv1])
            rw [← hxEq] at h0
            exact hx (by simpa [homogVanishes, homogPolyX, MvPolynomial.eval_X] using h0)
          refine ⟨hv1, ?_⟩
          have heq : (![v 0 / v 1] : Fin 1 → ℂ) = ![x.rep 0 / x.rep 1] := by
            ext i; fin_cases i; exact hcoord0.symm
          rw [heq]
          exact hxW
        · rintro ⟨hv1, hvW⟩
          have hmem : Projectivization.mk ℂ v hv ∈ affineLine := by
            change (Projectivization.mk ℂ v hv).rep 1 ≠ 0
            have h0 := (homogVanishes_mk (homogPolyX (1 : Fin 2)) v hv).not.mpr (by
              simp [homogPolyX, MvPolynomial.eval_X, hv1])
            simpa [homogVanishes, homogPolyX, MvPolynomial.eval_X] using h0
          refine ⟨⟨Projectivization.mk ℂ v hv, hmem⟩, ?_, rfl⟩
          have hcoord0 := congr_fun (affineCoord_mk (1 : Fin 2) v hv) 0
          have heq : (![(Projectivization.mk ℂ v hv).rep 0 / (Projectivization.mk ℂ v hv).rep 1] :
              Fin 1 → ℂ) = ![v 0 / v 1] := by
            ext i; fin_cases i; exact hcoord0
          rw [heq]
          exact hvW
      rw [hpre]
      have hopen1 : IsOpen { v : {u : Fin 2 → ℂ // u ≠ 0} | v.1 1 ≠ 0 } :=
        isOpen_ne.preimage ((continuous_apply 1).comp continuous_subtype_val)
      have hcont_div : ContinuousOn
          (fun v : {u : Fin 2 → ℂ // u ≠ 0} ↦ (![v.1 0 / v.1 1] : Fin 1 → ℂ))
          { v : {u : Fin 2 → ℂ // u ≠ 0} | v.1 1 ≠ 0 } := by
        refine continuousOn_pi.mpr fun i ↦ ?_
        fin_cases i
        exact (((continuous_apply 0).comp continuous_subtype_val).continuousOn).div
          (((continuous_apply 1).comp continuous_subtype_val).continuousOn) (fun _ hv ↦ hv)
      exact hcont_div.isOpen_inter_preimage hopen1 hW
    have hpre_eq : Subtype.val ⁻¹'
        (Subtype.val '' ((fun x : affineLine ↦ ![x.1.rep 0 / x.1.rep 1]) ⁻¹' W)) =
        (fun x : affineLine ↦ ![x.1.rep 0 / x.1.rep 1]) ⁻¹' W :=
      Set.preimage_image_eq _ Subtype.val_injective
    rw [← hpre_eq]
    exact himg.preimage continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hlift : Continuous (fun w : Fin 1 → ℂ ↦
        (⟨![w 0, 1], by intro h; have := congr_fun h 1; simp at this⟩ :
          {v : Fin 2 → ℂ // v ≠ 0})) := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_apply 0
      · exact continuous_const
    exact continuous_coinduced_rng.comp hlift

/-- Univariate specialization `z ↦ P(z, 1)` of a polynomial in two variables. -/
def evalAtOnePoly (P : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else (1 : Polynomial ℂ)) P

theorem eval_evalAtOnePoly (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    Polynomial.eval z (evalAtOnePoly P) = MvPolynomial.eval ![z, 1] P := by
  unfold evalAtOnePoly
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [map_mul, hp]

/-- Every proper relative Zariski-closed subset of `𝔸¹` is finite (roots of a nonzero univariate
polynomial). -/
theorem finite_of_isRelZariskiClosed_ne_univ_affineLine {Z : Set affineLine}
    (hZ : IsRelZariskiClosed affineLine Z) (hne : Z ≠ Set.univ) : Z.Finite := by
  rcases hZ with ⟨V, ⟨F, rfl⟩, rfl⟩
  have hex : ∃ x : affineLine, x ∉ (Subtype.val ⁻¹' projZeroLocus F : Set affineLine) := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨x, hx⟩
  simp only [Set.mem_preimage, projZeroLocus, Set.mem_ofPred_eq, not_forall] at hx
  rcases hx with ⟨P, hP, hPx⟩
  let q : Polynomial ℂ := evalAtOnePoly P.1
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hPx
    have hxeq : x.1 = p1OfComplex (affineLineHomeomorph x 0) := by
      simpa [affineLineHomeomorph] using congr_arg Subtype.val (affineLineHomeomorph.left_inv x).symm
    rw [hxeq, p1OfComplex, homogVanishes_mk, ← eval_evalAtOnePoly, show evalAtOnePoly P.1 = q from rfl,
      hq0, Polynomial.eval_zero]
  have hsub : (Subtype.val ⁻¹' projZeroLocus F : Set affineLine) ⊆
      affineLineHomeomorph.symm '' { w : Fin 1 → ℂ | q.eval (w 0) = 0 } := by
    intro y hy
    refine ⟨affineLineHomeomorph y, ?_, affineLineHomeomorph.left_inv y⟩
    have hyeq : y.1 = p1OfComplex (affineLineHomeomorph y 0) := by
      simpa [affineLineHomeomorph] using congr_arg Subtype.val (affineLineHomeomorph.left_inv y).symm
    have hPy : homogVanishes P y.1 := hy P hP
    rw [hyeq, p1OfComplex, homogVanishes_mk, ← eval_evalAtOnePoly] at hPy
    exact hPy
  have hroots_fin : ({ w : Fin 1 → ℂ | q.eval (w 0) = 0 } : Set (Fin 1 → ℂ)).Finite := by
    have hfin0 : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hsub0 : { w : Fin 1 → ℂ | q.eval (w 0) = 0 } ⊆
        (fun z : ℂ ↦ (![z] : Fin 1 → ℂ)) '' (q.roots.toFinset : Set ℂ) := by
      intro w hw
      refine ⟨w 0, ?_, by ext i; fin_cases i; rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne,
        Polynomial.IsRoot]
      exact hw
    exact (hfin0.image _).subset hsub0
  exact (hroots_fin.image _).subset hsub

/-- `𝔸¹` is infinite. -/
theorem infinite_affineLine : (Set.univ : Set affineLine).Infinite := by
  have hinf : (Set.univ : Set (Fin 1 → ℂ)).Infinite := Set.infinite_univ
  simpa [Set.image_univ_of_surjective affineLineHomeomorph.symm.surjective] using
    hinf.image affineLineHomeomorph.symm.injective.injOn

/-- `𝔸¹` is Zariski-irreducible. -/
theorem isZariskiIrreducible_affineLine :
    IsZariskiIrreducible affineLine Set.univ := by
  let _ : TopologicalSpace affineLine := zariskiTopology affineLine
  refine ⟨⟨⟨p1OfComplex 0, p1OfComplex_mem_affineLine 0⟩, Set.mem_univ _⟩, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro Z₁ Z₂ h₁ h₂ hunion
  by_contra hnot
  push Not at hnot
  have h1ne : Z₁ ≠ Set.univ := fun heq ↦ hnot.1 (by simp [heq])
  have h2ne : Z₂ ≠ Set.univ := fun heq ↦ hnot.2 (by simp [heq])
  have hfin1 := finite_of_isRelZariskiClosed_ne_univ_affineLine
    (isClosed_zariskiTopology_iff.mp h₁) h1ne
  have hfin2 := finite_of_isRelZariskiClosed_ne_univ_affineLine
    (isClosed_zariskiTopology_iff.mp h₂) h2ne
  exact infinite_affineLine ((hfin1.union hfin2).subset hunion)

/-- Every infinite subset of `𝔸¹` is Zariski dense (e.g. `ℤ ⊂ 𝔸¹`). -/
theorem isZariskiDense_of_infinite_affineLine {A : Set affineLine} (hA : A.Infinite) :
    IsZariskiDense affineLine A := by
  rw [isZariskiDense_iff]
  intro Z hZ hne
  have hfin := finite_of_isRelZariskiClosed_ne_univ_affineLine hZ hne
  rcases (hA.sdiff hfin).nonempty with ⟨x, hxA, hxZ⟩
  exact ⟨x, hxA, hxZ⟩

/-- `𝔸¹` has Krull / algebraic dimension `1`. -/
theorem zariskiDim_affineLine : zariskiDim affineLine Set.univ = 1 := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro d ⟨k, rfl, c, hmono, hcl, hirr, _⟩
    cases k with
    | zero => exact bot_le
    | succ m =>
      cases m with
      | zero => exact le_refl 1
      | succ r =>
        exfalso
        have hlt01 : c 0 ⊂ c ⟨1, by omega⟩ :=
          hmono (show (⟨0, by omega⟩ : Fin (r + 3)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hlt12 : c ⟨1, by omega⟩ ⊂ c ⟨2, by omega⟩ :=
          hmono (show (⟨1, by omega⟩ : Fin (r + 3)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h1ne : c ⟨1, by omega⟩ ≠ Set.univ := by
          intro heq
          rw [heq] at hlt12
          exact hlt12.not_subset (Set.subset_univ _)
        have h1fin := finite_of_isRelZariskiClosed_ne_univ_affineLine (hcl ⟨1, by omega⟩) h1ne
        rcases eq_singleton_of_finite_isZariskiIrreducible h1fin (hirr ⟨1, by omega⟩) with ⟨x, hx⟩
        have h0ne : (c 0).Nonempty := (hirr 0).1
        rcases h0ne with ⟨y, hy⟩
        have hyx : y = x := by
          have : y ∈ ({x} : Set affineLine) := hx ▸ hlt01.subset hy
          exact Set.mem_singleton_iff.mp this
        subst hyx
        have hsub : c ⟨1, by omega⟩ ⊆ c 0 := by
          rw [hx]; exact Set.singleton_subset_iff.mpr hy
        exact hlt01.not_subset hsub
  · let p0 : affineLine := ⟨p1OfComplex 0, p1OfComplex_mem_affineLine 0⟩
    let c : Fin 2 → Set affineLine := ![({p0} : Set affineLine), Set.univ]
    have hlt : ({p0} : Set affineLine) ⊂ Set.univ := by
      rw [Set.ssubset_univ_iff]
      intro heq
      have h1 : (⟨p1OfComplex 1, p1OfComplex_mem_affineLine 1⟩ : affineLine) ∈ ({p0} : Set affineLine) :=
        heq ▸ Set.mem_univ _
      have hval := congr_arg (fun y : affineLine ↦ affineLineHomeomorph y 0)
        (Set.mem_singleton_iff.mp h1)
      have h0 : affineLineHomeomorph p0 0 = 0 :=
        congr_fun (affineLineHomeomorph.right_inv ![0]) 0
      have h1' : affineLineHomeomorph ⟨p1OfComplex 1, p1OfComplex_mem_affineLine 1⟩ 0 = 1 :=
        congr_fun (affineLineHomeomorph.right_inv ![1]) 0
      rw [h0, h1'] at hval
      exact one_ne_zero hval
    have hmono : StrictMono c := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · simpa [c] using hlt
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
    have hcl : ∀ i, IsRelZariskiClosed affineLine (c i) := fun i ↦ by
      fin_cases i
      · exact isRelZariskiClosed_singleton p0
      · exact isRelZariskiClosed_univ affineLine
    have hirr : ∀ i, IsZariskiIrreducible affineLine (c i) := fun i ↦ by
      fin_cases i
      · exact isZariskiIrreducible_singleton p0
      · exact isZariskiIrreducible_affineLine
    exact le_sSup ⟨1, rfl, c, hmono, hcl, hirr, fun _ ↦ Set.subset_univ _⟩

/-- `ChartedSpace` structure on `𝔸¹` induced by the global homeomorphism `𝔸¹ ≃ₜ (Fin 1 → ℂ)`. -/
@[instance_reducible]
def affineLineChartedSpace : ChartedSpace (Fin 1 → ℂ) affineLine :=
  affineLineHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- **Compiled Example 1:** The affine line `𝔸¹ = ℙ¹ \ {∞} ⊂ ℙ¹(ℂ)` as a `SmoothQuasiProjectiveVariety 1 1`. -/
def affineLineVariety : SmoothQuasiProjectiveVariety 1 1 where
  carrier := affineLine
  isQuasiProjective := isQuasiProjective_affineLine
  irreducible := isZariskiIrreducible_affineLine
  chartedSpace := affineLineChartedSpace
  isManifold := by
    let _ : ChartedSpace (Fin 1 → ℂ) affineLine := affineLineChartedSpace
    have : HasGroupoid affineLine (contDiffGroupoid ω 𝓘(ℂ, Fin 1 → ℂ)) :=
      OpenPartialHomeomorph.singleton_hasGroupoid affineLineHomeomorph.toOpenPartialHomeomorph rfl _
    exact IsManifold.mk
  holomorphic_in_affineCharts := by
    let _ : ChartedSpace (Fin 1 → ℂ) affineLine := affineLineChartedSpace
    have : HasGroupoid affineLine (contDiffGroupoid ω 𝓘(ℂ, Fin 1 → ℂ)) :=
      OpenPartialHomeomorph.singleton_hasGroupoid affineLineHomeomorph.toOpenPartialHomeomorph rfl _
    have : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω affineLine := IsManifold.mk
    intro i
    rw [contMDiffOn_iff]
    refine ⟨?_, ?_⟩
    · -- Continuity of `affineCoord i` on `Subtype.val ⁻¹' affineOpen i`
      have hfun : ∀ x ∈ (Subtype.val ⁻¹' affineOpen i : Set affineLine),
          affineCoord i x.1 =
            fun j : Fin 2 ↦
              if i = 1 then (if j = 0 then affineLineHomeomorph x 0 else 1)
              else (if j = 0 then 1 else (affineLineHomeomorph x 0)⁻¹) := by
        intro x hx
        have hxeq : x.1 = p1OfComplex (affineLineHomeomorph x 0) := by
          simpa [affineLineHomeomorph] using
            congr_arg Subtype.val (affineLineHomeomorph.left_inv x).symm
        rw [hxeq, p1OfComplex, affineCoord_mk]
        ext j
        fin_cases i <;> fin_cases j
        · have hz : affineLineHomeomorph x 0 ≠ 0 := by
            intro hz0
            have h0 : x.1.rep 0 = 0 := by
              have hc : x.1.rep 0 / x.1.rep 1 = 0 := hz0
              exact (div_eq_zero_iff.mp hc).resolve_right x.2
            exact hx h0
          simp [hz]
        · simp
        · simp
        · simp
      have hcont_rhs : ContinuousOn
          (fun x : affineLine ↦ fun j : Fin 2 ↦
            if i = 1 then (if j = 0 then affineLineHomeomorph x 0 else 1)
            else (if j = 0 then 1 else (affineLineHomeomorph x 0)⁻¹))
          (Subtype.val ⁻¹' affineOpen i) := by
        refine continuousOn_pi.mpr fun j ↦ ?_
        fin_cases i <;> fin_cases j
        · exact continuousOn_const
        · refine (((continuous_apply 0).comp affineLineHomeomorph.continuous).continuousOn).inv₀ ?_
          intro x hx hz0
          have h0 : x.1.rep 0 = 0 := (div_eq_zero_iff.mp hz0).resolve_right x.2
          exact hx h0
        · exact ((continuous_apply 0).comp affineLineHomeomorph.continuous).continuousOn
        · exact continuousOn_const
      exact hcont_rhs.congr hfun
    · intro x y
      rw [extChartAt_model_space_eq_id]
      refine ContDiffOn.congr (f := fun w : Fin 1 → ℂ ↦
          fun j : Fin 2 ↦
            if i = 1 then (if j = 0 then w 0 else 1)
            else (if j = 0 then 1 else (w 0)⁻¹)) ?_ ?_
      · refine contDiffOn_pi.mpr fun j ↦ ?_
        fin_cases i <;> fin_cases j
        · exact contDiffOn_const
        · refine (contDiff_apply ℂ (fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).contDiffOn.inv ?_
          rintro w ⟨_, ⟨hw1, _⟩⟩
          have hw_eq : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) x).symm w = affineLineHomeomorph.symm w := rfl
          rw [Set.mem_preimage, hw_eq] at hw1
          change (p1OfComplex (w 0)).rep 0 ≠ 0 at hw1
          intro hw0
          apply hw1
          have h0 := (homogVanishes_mk (homogPolyX (0 : Fin 2)) ![w 0, 1]
            (by intro h; have := congr_fun h 1; simp at this)).mpr (by
              simp [homogPolyX, MvPolynomial.eval_X, hw0])
          simpa [homogVanishes, homogPolyX, MvPolynomial.eval_X, p1OfComplex] using h0
        · exact (contDiff_apply ℂ (fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).contDiffOn
        · exact contDiffOn_const
      · rintro w ⟨_, ⟨hw1, _⟩⟩
        have hw_eq : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) x).symm w = affineLineHomeomorph.symm w := rfl
        have hval : ((PartialEquiv.refl (Fin 2 → ℂ)) ∘ (fun s : affineLine ↦ affineCoord i s.1) ∘
            (extChartAt 𝓘(ℂ, Fin 1 → ℂ) x).symm) w = affineCoord i (p1OfComplex (w 0)) := rfl
        rw [hval, p1OfComplex, affineCoord_mk]
        ext j
        fin_cases i <;> fin_cases j
        · have hw0 : w 0 ≠ 0 := by
            rw [Set.mem_preimage, hw_eq] at hw1
            change (p1OfComplex (w 0)).rep 0 ≠ 0 at hw1
            intro h0
            apply hw1
            have hv := (homogVanishes_mk (homogPolyX (0 : Fin 2)) ![w 0, 1]
              (by intro h; have := congr_fun h 1; simp at this)).mpr (by
                simp [homogPolyX, MvPolynomial.eval_X, h0])
            simpa [homogVanishes, homogPolyX, MvPolynomial.eval_X, p1OfComplex] using hv
          simp [hw0]
        · simp
        · simp
        · simp

/-- The thrice-punctured projective line `ℙ¹ \ {0, 1, ∞} ⊂ ℙ¹(ℂ)`. -/
def thricePuncturedP1 : Set (CP 1) :=
  (Set.univ : Set (CP 1)) \ {p1OfComplex 0, p1OfComplex 1, p1Inf}

/-- `ℙ¹ \ {0, 1, ∞}` is quasi-projective (`V = ℙ¹`, `W = {0, 1, ∞}`). -/
theorem isQuasiProjective_thricePuncturedP1 : IsQuasiProjective thricePuncturedP1 :=
  ⟨Set.univ, {p1OfComplex 0, p1OfComplex 1, p1Inf},
    isProjZariskiClosed_univ 1,
    isProjZariskiClosed_finite (by simp),
    rfl⟩

theorem thricePuncturedP1_subset_affineLine : thricePuncturedP1 ⊆ affineLine := by
  intro x hx
  rw [affineLine_eq_univ_diff_inf]
  exact ⟨Set.mem_univ _, fun h ↦ hx.2 (by simp [h])⟩

theorem isOpen_thricePuncturedP1 : IsOpen thricePuncturedP1 := by
  have hcl : IsClosed ({p1OfComplex 0, p1OfComplex 1, p1Inf} : Set (CP 1)) :=
    isClosed_analytic_of_isProjZariskiClosed (isProjZariskiClosed_finite (by simp))
  simpa [thricePuncturedP1, Set.compl_eq_univ_sdiff] using hcl.isOpen_compl

theorem p1OfComplex_injective : Function.Injective p1OfComplex := by
  intro z₁ z₂ h
  have h0 := congr_arg (fun y : affineLine ↦ affineLineHomeomorph y 0)
    (Subtype.ext h : (⟨p1OfComplex z₁, p1OfComplex_mem_affineLine z₁⟩ : affineLine) =
      ⟨p1OfComplex z₂, p1OfComplex_mem_affineLine z₂⟩)
  have h1 : affineLineHomeomorph ⟨p1OfComplex z₁, p1OfComplex_mem_affineLine z₁⟩ 0 = z₁ :=
    congr_fun (affineLineHomeomorph.right_inv ![z₁]) 0
  have h2 : affineLineHomeomorph ⟨p1OfComplex z₂, p1OfComplex_mem_affineLine z₂⟩ 0 = z₂ :=
    congr_fun (affineLineHomeomorph.right_inv ![z₂]) 0
  rwa [h1, h2] at h0

theorem p1OfComplex_ne_p1Inf (z : ℂ) : p1OfComplex z ≠ p1Inf := by
  have hmem := p1OfComplex_mem_affineLine z
  rw [affineLine_eq_univ_diff_inf] at hmem
  exact hmem.2

theorem p1OfComplex_mem_thricePuncturedP1 {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    p1OfComplex z ∈ thricePuncturedP1 := by
  refine ⟨Set.mem_univ _, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun h ↦ hz0 (p1OfComplex_injective h),
    fun h ↦ hz1 (p1OfComplex_injective h),
    p1OfComplex_ne_p1Inf z⟩

/-- Open embedding of `ℙ¹ \ {0, 1, ∞}` into `Fin 1 → ℂ` with image `{w | w 0 ≠ 0 ∧ w 0 ≠ 1}`. -/
def thricePuncturedP1Chart : OpenPartialHomeomorph thricePuncturedP1 (Fin 1 → ℂ) where
  toFun x := affineLineHomeomorph ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩
  invFun w :=
    if h : w 0 ≠ 0 ∧ w 0 ≠ 1 then
      ⟨p1OfComplex (w 0), p1OfComplex_mem_thricePuncturedP1 h.1 h.2⟩
    else
      ⟨p1OfComplex 2, p1OfComplex_mem_thricePuncturedP1 (by norm_num) (by norm_num)⟩
  source := Set.univ
  target := { w : Fin 1 → ℂ | w 0 ≠ 0 ∧ w 0 ≠ 1 }
  map_source' := by
    intro x _
    have hx := x.2.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hxeq : x.1 = p1OfComplex (affineLineHomeomorph ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩ 0) := by
      simpa [affineLineHomeomorph] using congr_arg Subtype.val
        (affineLineHomeomorph.left_inv ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩).symm
    exact ⟨fun h0 ↦ hx.1 (by rw [hxeq, h0]), fun h1 ↦ hx.2.1 (by rw [hxeq, h1])⟩
  map_target' := fun _ _ ↦ Set.mem_univ _
  left_inv' := by
    intro x _
    have hx := x.2.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hxeq : x.1 = p1OfComplex (affineLineHomeomorph ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩ 0) := by
      simpa [affineLineHomeomorph] using congr_arg Subtype.val
        (affineLineHomeomorph.left_inv ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩).symm
    have hcond : affineLineHomeomorph ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩ 0 ≠ 0 ∧
        affineLineHomeomorph ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩ 0 ≠ 1 :=
      ⟨fun h0 ↦ hx.1 (by rw [hxeq, h0]), fun h1 ↦ hx.2.1 (by rw [hxeq, h1])⟩
    apply Subtype.ext
    change (if h : _ then _ else _ : thricePuncturedP1).1 = x.1
    split_ifs
    exact hxeq.symm
  right_inv' := by
    intro w hw
    have hw' : w 0 ≠ 0 ∧ w 0 ≠ 1 := hw
    change affineLineHomeomorph ⟨(if h : w 0 ≠ 0 ∧ w 0 ≠ 1 then _ else _ : thricePuncturedP1).1, _⟩ = w
    split_ifs
    exact affineLineHomeomorph.right_inv w
  open_source := isOpen_univ
  open_target := by
    have hproj : Continuous (fun w : Fin 1 → ℂ ↦ w 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).continuous
    exact ((isOpen_ne (x := (0 : ℂ))).preimage hproj).inter
      ((isOpen_ne (x := (1 : ℂ))).preimage hproj)
  continuousOn_toFun :=
    (affineLineHomeomorph.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp
      (affineLineHomeomorph.symm.continuous.comp continuous_subtype_val)).congr fun w ↦ ?_
    have hw' : w.1 0 ≠ 0 ∧ w.1 0 ≠ 1 := w.2
    change (affineLineHomeomorph.symm w.1).1 =
      (if h : w.1 0 ≠ 0 ∧ w.1 0 ≠ 1 then _ else _ : thricePuncturedP1).1
    split_ifs
    rfl

/-- Every proper relative Zariski-closed subset of `ℙ¹ \ {0, 1, ∞}` is finite. -/
theorem finite_of_isRelZariskiClosed_ne_univ_thricePuncturedP1 {Z : Set thricePuncturedP1}
    (hZ : IsRelZariskiClosed thricePuncturedP1 Z) (hne : Z ≠ Set.univ) : Z.Finite := by
  rcases hZ with ⟨V, hV, rfl⟩
  let Z' : Set affineLine := Subtype.val ⁻¹' V
  have hZ' : IsRelZariskiClosed affineLine Z' := ⟨V, hV, rfl⟩
  have hZ'ne : Z' ≠ Set.univ := by
    intro heq
    apply hne
    ext x
    have : (⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩ : affineLine) ∈ Z' :=
      heq ▸ Set.mem_univ _
    simpa [Z'] using this
  have hfin' := finite_of_isRelZariskiClosed_ne_univ_affineLine hZ' hZ'ne
  let incl : thricePuncturedP1 → affineLine :=
    fun x ↦ ⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩
  have hinj : Function.Injective incl :=
    fun _ _ h ↦ Subtype.ext (congr_arg (fun z : affineLine ↦ z.1) h)
  have hpre : (Subtype.val ⁻¹' V : Set thricePuncturedP1) = incl ⁻¹' Z' := rfl
  rw [hpre]
  exact hfin'.preimage hinj.injOn

/-- `ℙ¹ \ {0, 1, ∞}` is infinite. -/
theorem infinite_thricePuncturedP1 : (Set.univ : Set thricePuncturedP1).Infinite := by
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  let f : ℕ → thricePuncturedP1 := fun k ↦
    ⟨p1OfComplex ((k : ℂ) + 2), p1OfComplex_mem_thricePuncturedP1
      (by exact_mod_cast (show k + 2 ≠ 0 by omega))
      (by exact_mod_cast (show k + 2 ≠ 1 by omega))⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := p1OfComplex_injective (congr_arg Subtype.val hab)
    have h2 : (a : ℂ) = (b : ℂ) := add_right_cancel h1
    exact_mod_cast h2
  exact (hinf.image hinj.injOn).mono (Set.subset_univ _)

/-- `ℙ¹ \ {0, 1, ∞}` is Zariski-irreducible. -/
theorem isZariskiIrreducible_thricePuncturedP1 :
    IsZariskiIrreducible thricePuncturedP1 Set.univ := by
  let _ : TopologicalSpace thricePuncturedP1 := zariskiTopology thricePuncturedP1
  refine ⟨⟨⟨p1OfComplex 2, p1OfComplex_mem_thricePuncturedP1 (by norm_num) (by norm_num)⟩,
    Set.mem_univ _⟩, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro Z₁ Z₂ h₁ h₂ hunion
  by_contra hnot
  push Not at hnot
  have h1ne : Z₁ ≠ Set.univ := fun heq ↦ hnot.1 (by simp [heq])
  have h2ne : Z₂ ≠ Set.univ := fun heq ↦ hnot.2 (by simp [heq])
  have hfin1 := finite_of_isRelZariskiClosed_ne_univ_thricePuncturedP1
    (isClosed_zariskiTopology_iff.mp h₁) h1ne
  have hfin2 := finite_of_isRelZariskiClosed_ne_univ_thricePuncturedP1
    (isClosed_zariskiTopology_iff.mp h₂) h2ne
  exact infinite_thricePuncturedP1 ((hfin1.union hfin2).subset hunion)

/-- `ℙ¹ \ {0, 1, ∞}` has Krull / algebraic dimension `1`. -/
theorem zariskiDim_thricePuncturedP1 : zariskiDim thricePuncturedP1 Set.univ = 1 := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro d ⟨k, rfl, c, hmono, hcl, hirr, _⟩
    cases k with
    | zero => exact bot_le
    | succ m =>
      cases m with
      | zero => exact le_refl 1
      | succ r =>
        exfalso
        have hlt01 : c 0 ⊂ c ⟨1, by omega⟩ :=
          hmono (show (⟨0, by omega⟩ : Fin (r + 3)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hlt12 : c ⟨1, by omega⟩ ⊂ c ⟨2, by omega⟩ :=
          hmono (show (⟨1, by omega⟩ : Fin (r + 3)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h1ne : c ⟨1, by omega⟩ ≠ Set.univ := by
          intro heq; rw [heq] at hlt12; exact hlt12.not_subset (Set.subset_univ _)
        have h1fin := finite_of_isRelZariskiClosed_ne_univ_thricePuncturedP1 (hcl ⟨1, by omega⟩) h1ne
        rcases eq_singleton_of_finite_isZariskiIrreducible h1fin (hirr ⟨1, by omega⟩) with ⟨x, hx⟩
        rcases (hirr 0).1 with ⟨y, hy⟩
        have hyx : y = x := Set.mem_singleton_iff.mp (hx ▸ hlt01.subset hy)
        subst hyx
        exact hlt01.not_subset (hx.symm ▸ Set.singleton_subset_iff.mpr hy)
  · let p2 : thricePuncturedP1 :=
      ⟨p1OfComplex 2, p1OfComplex_mem_thricePuncturedP1 (by norm_num) (by norm_num)⟩
    let p3 : thricePuncturedP1 :=
      ⟨p1OfComplex 3, p1OfComplex_mem_thricePuncturedP1 (by norm_num) (by norm_num)⟩
    let c : Fin 2 → Set thricePuncturedP1 := ![({p2} : Set thricePuncturedP1), Set.univ]
    have hlt : ({p2} : Set thricePuncturedP1) ⊂ Set.univ := by
      rw [Set.ssubset_univ_iff]
      intro heq
      have hmem : p3 ∈ ({p2} : Set thricePuncturedP1) := heq ▸ Set.mem_univ _
      have h23 : (3 : ℂ) = 2 := p1OfComplex_injective (congr_arg Subtype.val (Set.mem_singleton_iff.mp hmem))
      norm_num at h23
    have hmono : StrictMono c := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · simpa [c] using hlt
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
    have hcl : ∀ i, IsRelZariskiClosed thricePuncturedP1 (c i) := fun i ↦ by
      fin_cases i
      · exact isRelZariskiClosed_singleton p2
      · exact isRelZariskiClosed_univ thricePuncturedP1
    have hirr : ∀ i, IsZariskiIrreducible thricePuncturedP1 (c i) := fun i ↦ by
      fin_cases i
      · exact isZariskiIrreducible_singleton p2
      · exact isZariskiIrreducible_thricePuncturedP1
    exact le_sSup ⟨1, rfl, c, hmono, hcl, hirr, fun _ ↦ Set.subset_univ _⟩

/-- `ChartedSpace` structure on `ℙ¹ \ {0, 1, ∞}` from `thricePuncturedP1Chart`. -/
@[instance_reducible]
def thricePuncturedP1ChartedSpace : ChartedSpace (Fin 1 → ℂ) thricePuncturedP1 :=
  thricePuncturedP1Chart.singletonChartedSpace rfl

/-- **Compiled Example 2:** The thrice-punctured projective line `ℙ¹ \ {0, 1, ∞} ⊂ ℙ¹(ℂ)` as a
`SmoothQuasiProjectiveVariety 1 1`. -/
def thricePuncturedP1Variety : SmoothQuasiProjectiveVariety 1 1 where
  carrier := thricePuncturedP1
  isQuasiProjective := isQuasiProjective_thricePuncturedP1
  irreducible := isZariskiIrreducible_thricePuncturedP1
  chartedSpace := thricePuncturedP1ChartedSpace
  isManifold := by
    let _ : ChartedSpace (Fin 1 → ℂ) thricePuncturedP1 := thricePuncturedP1ChartedSpace
    have : HasGroupoid thricePuncturedP1 (contDiffGroupoid ω 𝓘(ℂ, Fin 1 → ℂ)) :=
      OpenPartialHomeomorph.singleton_hasGroupoid thricePuncturedP1Chart rfl _
    exact IsManifold.mk
  holomorphic_in_affineCharts := by
    let _ : ChartedSpace (Fin 1 → ℂ) thricePuncturedP1 := thricePuncturedP1ChartedSpace
    have : HasGroupoid thricePuncturedP1 (contDiffGroupoid ω 𝓘(ℂ, Fin 1 → ℂ)) :=
      OpenPartialHomeomorph.singleton_hasGroupoid thricePuncturedP1Chart rfl _
    have : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω thricePuncturedP1 := IsManifold.mk
    intro i
    rw [contMDiffOn_iff]
    refine ⟨?_, ?_⟩
    · have hcont_incl : Continuous (fun x : thricePuncturedP1 ↦
          (⟨x.1, thricePuncturedP1_subset_affineLine x.2⟩ : affineLine)) :=
        Continuous.subtype_mk continuous_subtype_val _
      have hcont_aff := (contMDiffOn_iff.mp (affineLineVariety.holomorphic_in_affineCharts i)).1
      exact hcont_aff.comp hcont_incl.continuousOn (fun _ hx ↦ hx)
    · intro x y
      rw [extChartAt_model_space_eq_id]
      refine ContDiffOn.congr (f := fun w : Fin 1 → ℂ ↦
          fun j : Fin 2 ↦
            if i = 1 then (if j = 0 then w 0 else 1)
            else (if j = 0 then 1 else (w 0)⁻¹)) ?_ ?_
      · refine contDiffOn_pi.mpr fun j ↦ ?_
        fin_cases i <;> fin_cases j
        · exact contDiffOn_const
        · refine (contDiff_apply ℂ (fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).contDiffOn.inv ?_
          rintro w ⟨⟨_, hw_tgt⟩, _⟩
          exact hw_tgt.1
        · exact (contDiff_apply ℂ (fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).contDiffOn
        · exact contDiffOn_const
      · rintro w ⟨⟨_, hw_tgt⟩, _⟩
        have hw_cond : w 0 ≠ 0 ∧ w 0 ≠ 1 := hw_tgt
        have hw_symm : ((extChartAt 𝓘(ℂ, Fin 1 → ℂ) x).symm w).1 = p1OfComplex (w 0) := by
          change (if h : w 0 ≠ 0 ∧ w 0 ≠ 1 then _ else _ : thricePuncturedP1).1 = p1OfComplex (w 0)
          split_ifs
          rfl
        have hval : ((PartialEquiv.refl (Fin 2 → ℂ)) ∘ (fun s : thricePuncturedP1 ↦ affineCoord i s.1) ∘
            (extChartAt 𝓘(ℂ, Fin 1 → ℂ) x).symm) w = affineCoord i (p1OfComplex (w 0)) := by
          simp only [Function.comp_apply, hw_symm]
          rfl
        rw [hval, p1OfComplex, affineCoord_mk]
        ext j
        fin_cases i <;> fin_cases j
        · simp [hw_cond.1]
        · simp
        · simp
        · simp

end Examples_P1

end MixedHodgeZP
