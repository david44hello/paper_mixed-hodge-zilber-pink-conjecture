-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import MixedHodgeZP.DensitySufficiency

@[expose] public section

/-!
# the paper Section 6 and Section 7: Section 6 (Atypical Finiteness) & Section 7.1–7.2 (Full Theorem 5 & Corollary 6)

Formalizes **the paper §6** (`lem:period`, `lem:local`, `thm:finite`) and **§7.1–7.2**
(full **Theorem 5** `thm:typical` `(1) ⇔ (2) ⇔ (3)` + pure-case complex-analytic density on
`GradedPolarizableIVMHS` + both parts of **Corollary 6** `cor:typical-repair`) **directly on
graded-polarizable variations over smooth quasi-projective varieties** (`SmoothQuasiProjectiveVariety n d`, `GradedPolarizableIVMHS`,
`subvarietyMT`, `subvarietyFlagOrbitDim`, `zariskiDim`, `baseDefect`, `periodDefect`,
`IsStrictSpecialOn`, `fullHodgeLocusOn`, `typicalHodgeLocusOn`, `pointwiseHodgeLocusOn`,
`IsAtypicalSpecial`, `IsTypicalSpecial`, `IsZariskiDense`, `Dense`).

## What Is Proved Unconditionally in Lean (the paper's Own Arguments)

1. **Mumford-Tate & smooth quasi-projective variety Foundations (Section 1):**
   - `flagOrbitDim_mono`: `G₁ ≤ G₂ → flagOrbitDim G₁ F ≤ flagOrbitDim G₂ F` (proved directly from
     injectivity of `lieAlgebra G₁ / (lieAlgebra G₁ ∩ F⁰) → lieAlgebra G₂ / (lieAlgebra G₂ ∩ F⁰)`).
   - `subvarietyMT_mono`: `Z₁ ⊆ Z₂ → subvarietyMT ... Z₁ ≤ subvarietyMT ... Z₂`.
   - `natDim_mono`, `natDim_lt_of_ssubset`, `exists_max_irredClosed_enlargement` (well-founded
     enlargement directly on `Set S.carrier` by induction on `d - natDim S Z`).
   - `isRelZariskiClosed_biUnion_finset`, `biUnion_proper_ne_univ` (finite union of proper
     Zariski-closed subsets of an irreducible variety `S` is proper Zariski-closed).
   - `exists_strictSpecial_enlargement_of_mt_lt`: every irreducible closed `Z` with `M_Z < M_S`
     enlarges to a strict special `W` with `M_W = M_Z`.
2. **Section 6 — From Optima to the Atypical Locus (Section 2):**
   - `lemma_6_1_deltaOpt_is_eOpt` (`lem:period`): every `δ`-optimum on a closed input `X` is an
     `e`-optimum on `X`.
   - `lemma_6_2_local_codim_ineq` (`lem:local`): for every strict special `Z` and irreducible
     closed enlargement `Z ⊆ Y`, `dim Y - dim Z ≤ d(Y) - d(Z)` and `e(Z) ≤ e(Y)`.
   - `thm3_finite_max_numerically_atypical`, `thm3_finite_max_special_in_closed`,
     `thm3_atypical_locus_finite_union` (`thm:finite`): given finiteness of `e`-optima (`thm:all`),
     there are finitely many maximal numerically atypical special subvarieties, finitely many
     maximal strict special subvarieties in any proper Zariski-closed subset `A ⊂ S`, and the
     full atypical locus (`δ(Z) < δ(S)` or `Z ⊆ SingLoc`) is a finite union of proper strict
     special subvarieties (hence a proper Zariski-closed subset of `S`).
3. **Section 7.1 — Full Theorem 5 (`thm:typical`) & Pure Analytic Density (Section 3):**
   - `thm5_full_equivalence`: `(1) IsZariskiDense fullHodgeLocusOn ↔ (2) IsZariskiDense typicalHodgeLocusOn ↔ (3) ∃ Z strict special, e(Z) = e(S)`
     (wiring the density-sufficiency module's `thm5_sufficiency_zariski_dense` for `(3) ⇒ (1)`!).
   - `thm5_pure_analytic_dense_on_IVMHS`: instantiates the density-sufficiency module's `thm5_pure_analytic_dense`
     directly on `GradedPolarizableIVMHS` with `GReal = {g ∈ M_S | IsRealGL g}`, `Flag = ℤ → Submodule ℂ (ι → ℂ)`,
     and proves complex-analytic density of BOTH `fullHodgeLocusOn` and `typicalHodgeLocusOn`
     on `S.carrier`.
4. **Section 7.2 — Corollary 6 (`cor:typical-repair`, Both Parts, Section 4):**
   - `cor6_part1_equidimensional`: a typical strict special `Z` with equidimensional period
     fibers satisfies `e(Z) = e(S)` and implies full & typical Zariski density.
   - `cor6_part2_image_intersection_component`: a smooth period-image intersection component of
     expected codimension `c = d(S) - d(Z)` implies full & typical Zariski density and existence
     of a strict special `W` with `e(W) = e(S)` (directly invoking the density-sufficiency module's
     `exists_transverse_linear_slice_avoiding`, `exists_real_open_avoiding_holomorphic_zero_locus`,
     `mt_le_conjSubgroup_of_translated_tensors`, and `conjSubgroup_lt_of_lt`!).
-/

noncomputable section

open Topology Filter
open scoped Matrix

namespace MixedHodgeZP

/-! ### 1. Unconditional Mumford-Tate & smooth quasi-projective variety Foundations -/

section QuasiProjectiveDimensionAndEnlargement

/-- **Unconditional Mumford-Tate Monotonicity of `flagOrbitDim`:**
If `G₁ ≤ G₂ ≤ GL(ι, ℂ)`, then `flagOrbitDim G₁ F ≤ flagOrbitDim G₂ F`!
Proof: `lieAlgebra G₁ ≤ lieAlgebra G₂`, and the induced map
`lieAlgebra G₁ ⧸ (F0End F ∩ lieAlgebra G₁) → lieAlgebra G₂ ⧸ (F0End F ∩ lieAlgebra G₂)`
is injective! -/
theorem flagOrbitDim_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G₁ G₂ : Subgroup (Matrix.GeneralLinearGroup ι ℂ)} (hG : G₁ ≤ G₂)
    (F : ℤ → Submodule ℂ (ι → ℂ)) :
    flagOrbitDim G₁ F ≤ flagOrbitDim G₂ F := by
  unfold flagOrbitDim
  have hle : lieAlgebra G₁ ≤ lieAlgebra G₂ := fun X hX P hP ↦
    hX P (fun g hg ↦ hP g (hG hg))
  let incl : lieAlgebra G₁ →ₗ[ℂ] lieAlgebra G₂ := Submodule.inclusion hle
  let qMap : (lieAlgebra G₁ ⧸ (F0End F).comap (lieAlgebra G₁).subtype) →ₗ[ℂ]
      (lieAlgebra G₂ ⧸ (F0End F).comap (lieAlgebra G₂).subtype) :=
    Submodule.mapQ ((F0End F).comap (lieAlgebra G₁).subtype)
      ((F0End F).comap (lieAlgebra G₂).subtype) incl (fun X hX ↦ hX)
  have hinj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H X =>
      have h0 : Submodule.Quotient.mk (p := (F0End F).comap (lieAlgebra G₂).subtype) (incl X) = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero] at h0
      have hX : X ∈ (F0End F).comap (lieAlgebra G₁).subtype := h0
      rw [Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hX
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **Unconditional quasi-projective Monotonicity of `subvarietyMT`:**
If `Z₁ ⊆ Z₂ ⊆ S`, then `subvarietyMT ... Z₁ ≤ subvarietyMT ... Z₂`. -/
theorem subvarietyMT_mono {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))
    {Z₁ Z₂ : Set S.carrier} (hsub : Z₁ ⊆ Z₂) :
    subvarietyMT S V U hU_open hU b₀ basis₀ Z₁ ≤
      subvarietyMT S V U hU_open hU b₀ basis₀ Z₂ := by
  unfold subvarietyMT GradedPolarizableIVMHS.genericMumfordTateGroupOn
  refine smallestQAlgebraicSubgroup_le (isQAlgebraicSubgroup_smallest _) ?_
  rintro g hg
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hg
  rcases hg with ⟨b, hbZ₁, hgb⟩
  exact subset_smallestQAlgebraicSubgroup _ (Set.mem_iUnion₂.mpr ⟨b, hsub hbZ₁, hgb⟩)

theorem zariskiDim_ne_top_of_dim_eq {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d) (Z : Set S.carrier) :
    zariskiDim S.carrier Z ≠ ⊤ := by
  have hle : zariskiDim S.carrier Z ≤ (d : ℕ∞) := by
    rw [← hDimS]; exact zariskiDim_mono (Set.subset_univ Z)
  intro htop
  rw [htop] at hle
  exact (WithTop.coe_lt_top d).not_ge hle

theorem natDim_univ {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d) :
    natDim S Set.univ = d := by
  simp [natDim, hDimS]

theorem natDim_le_ambient {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d) (Z : Set S.carrier) :
    natDim S Z ≤ d := by
  have hle : zariskiDim S.carrier Z ≤ (d : ℕ∞) := by
    rw [← hDimS]; exact zariskiDim_mono (Set.subset_univ Z)
  have hcoe : ((natDim S Z : ℕ) : ℕ∞) = zariskiDim S.carrier Z :=
    ENat.natCast_toNat (zariskiDim_ne_top_of_dim_eq S hDimS Z)
  rw [← hcoe] at hle
  exact Nat.cast_le.mp hle

theorem natDim_mono {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d) {Z₁ Z₂ : Set S.carrier} (h : Z₁ ⊆ Z₂) :
    natDim S Z₁ ≤ natDim S Z₂ := by
  have hle := zariskiDim_mono (S := S.carrier) h
  rw [← ENat.natCast_toNat (zariskiDim_ne_top_of_dim_eq S hDimS Z₁),
      ← ENat.natCast_toNat (zariskiDim_ne_top_of_dim_eq S hDimS Z₂)] at hle
  exact Nat.cast_le.mp hle

theorem natDim_lt_of_ssubset {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d) {Z₁ Z₂ : Set S.carrier}
    (hZ₁_ne : Z₁.Nonempty)
    (hZ₂_cl : IsRelZariskiClosed S.carrier Z₂) (hZ₂_irr : IsZariskiIrreducible S.carrier Z₂)
    (hss : Z₁ ⊂ Z₂) :
    natDim S Z₁ < natDim S Z₂ := by
  have hlt := zariskiDim_lt_of_ssubset hZ₁_ne hZ₂_cl hZ₂_irr hss
    (zariskiDim_ne_top_of_dim_eq S hDimS Z₁)
  rw [← ENat.natCast_toNat (zariskiDim_ne_top_of_dim_eq S hDimS Z₁),
      ← ENat.natCast_toNat (zariskiDim_ne_top_of_dim_eq S hDimS Z₂)] at hlt
  exact Nat.cast_lt.mp hlt

/-- **Unconditional Well-Founded Maximal Enlargement on smooth quasi-projective variety:**
For any predicate `Q : Set S.carrier → Prop` holding only on irreducible relatively Zariski-closed
subsets of `S` (where `zariskiDim S.carrier Set.univ = d`), every `Z₀` satisfying `Q Z₀` enlarges
to a `Q`-maximal `W ⊇ Z₀`! -/
theorem exists_max_irredClosed_enlargement {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d)
    (Q : Set S.carrier → Prop)
    (hQ_ic : ∀ Z, Q Z → IsRelZariskiClosed S.carrier Z ∧ IsZariskiIrreducible S.carrier Z)
    {Z₀ : Set S.carrier} (hZ₀ : Q Z₀) :
    ∃ W : Set S.carrier, Z₀ ⊆ W ∧ Q W ∧ ∀ Y : Set S.carrier, Q Y → ¬ W ⊂ Y := by
  have haux : ∀ k : ℕ, ∀ Z : Set S.carrier, Q Z → d - natDim S Z ≤ k →
      ∃ W : Set S.carrier, Z ⊆ W ∧ Q W ∧ ∀ Y : Set S.carrier, Q Y → ¬ W ⊂ Y := by
    intro k
    induction k with
    | zero =>
      intro Z hZ hk
      have hdimZ : natDim S Z = d := by
        have hle := natDim_le_ambient S hDimS Z; omega
      refine ⟨Z, Set.Subset.rfl, hZ, fun Y hY hZY ↦ ?_⟩
      have hlt := natDim_lt_of_ssubset S hDimS (hQ_ic Z hZ).2.1 (hQ_ic Y hY).1 (hQ_ic Y hY).2 hZY
      have hleY := natDim_le_ambient S hDimS Y
      omega
    | succ k ih =>
      intro Z hZ hk
      by_cases hmax : ∀ Y : Set S.carrier, Q Y → ¬ Z ⊂ Y
      · exact ⟨Z, Set.Subset.rfl, hZ, hmax⟩
      · push Not at hmax
        rcases hmax with ⟨Y, hY, hZY⟩
        have hlt := natDim_lt_of_ssubset S hDimS (hQ_ic Z hZ).2.1 (hQ_ic Y hY).1 (hQ_ic Y hY).2 hZY
        have hleY := natDim_le_ambient S hDimS Y
        rcases ih Y hY (by omega) with ⟨W, hYW, hQW, hWmax⟩
        exact ⟨W, hZY.subset.trans hYW, hQW, hWmax⟩
  exact haux (d - natDim S Z₀) Z₀ hZ₀ le_rfl

/-- A finite union of relatively Zariski-closed subsets of `S` is relatively Zariski-closed. -/
theorem isRelZariskiClosed_biUnion_finset {n : ℕ} {S : Set (CP n)}
    (F : Finset (Set S)) (hF : ∀ Z ∈ F, IsRelZariskiClosed S Z) :
    IsRelZariskiClosed S (⋃ Z ∈ F, Z) := by
  classical
  let _ : TopologicalSpace S := zariskiTopology S
  rw [← isClosed_zariskiTopology_iff]
  induction F using Finset.induction_on with
  | empty => simp
  | insert A T _ ih =>
    have heq : (⋃ Z ∈ insert A T, Z) = A ∪ ⋃ Z ∈ T, Z := by ext x; simp
    rw [heq]
    exact (isClosed_zariskiTopology_iff.mpr (hF A (Finset.mem_insert_self A T))).union
      (ih fun Z hZ ↦ hF Z (Finset.mem_insert_of_mem hZ))

/-- **Unconditional Irreducibility Finite-Union Lemma on smooth quasi-projective variety:**
On a Zariski-irreducible variety `S`, a finite union of proper relatively Zariski-closed subsets
is NEVER equal to `Set.univ`! -/
theorem biUnion_proper_ne_univ {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (F : Finset (Set S.carrier))
    (hF_cl : ∀ Z ∈ F, IsRelZariskiClosed S.carrier Z)
    (hF_ne : ∀ Z ∈ F, Z ≠ Set.univ) :
    (⋃ Z ∈ F, Z) ≠ Set.univ := by
  classical
  let _ : TopologicalSpace S.carrier := zariskiTopology S.carrier
  induction F using Finset.induction_on with
  | empty =>
    intro h
    rcases S.irreducible.1 with ⟨x, _⟩
    have hx : x ∈ (⋃ Z ∈ (∅ : Finset (Set S.carrier)), Z) := h ▸ Set.mem_univ x
    simp at hx
  | insert A T hAT ih =>
    intro heq
    have hclA : IsClosed A :=
      isClosed_zariskiTopology_iff.mpr (hF_cl A (Finset.mem_insert_self A T))
    have hclT : IsClosed (⋃ Z ∈ T, Z) :=
      isClosed_zariskiTopology_iff.mpr
        (isRelZariskiClosed_biUnion_finset T fun Z hZ ↦ hF_cl Z (Finset.mem_insert_of_mem hZ))
    have hsub : (Set.univ : Set S.carrier) ⊆ A ∪ (⋃ Z ∈ T, Z) := by
      rw [← heq]
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at hx
      rcases hx with ⟨Z, rfl | hZT, hxZ⟩
      · exact Or.inl hxZ
      · exact Or.inr (Set.mem_biUnion hZT hxZ)
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp S.irreducible.2) A _ hclA hclT hsub with
      hA | hT
    · exact hF_ne A (Finset.mem_insert_self A T) (Set.eq_univ_of_univ_subset hA)
    · exact ih (fun Z hZ ↦ hF_cl Z (Finset.mem_insert_of_mem hZ))
        (fun Z hZ ↦ hF_ne Z (Finset.mem_insert_of_mem hZ))
        (Set.eq_univ_of_univ_subset hT)

/-- The union of two proper relatively Zariski-closed subsets of an irreducible `S` is proper. -/
theorem union_proper_ne_univ {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    {A B : Set S.carrier}
    (hA_cl : IsRelZariskiClosed S.carrier A) (hA_ne : A ≠ Set.univ)
    (hB_cl : IsRelZariskiClosed S.carrier B) (hB_ne : B ≠ Set.univ) :
    A ∪ B ≠ Set.univ := by
  classical
  have h := biUnion_proper_ne_univ S ({A, B} : Finset (Set S.carrier))
    (fun Z hZ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption)
    (fun Z hZ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption)
  have heq : (⋃ Z ∈ ({A, B} : Finset (Set S.carrier)), Z) = A ∪ B := by
    ext x; simp
  rwa [heq] at h

/-- **Unconditional quasi-projective Strict-Special Enlargement:**
Every irreducible closed `Z` meeting `U` with `subvarietyMT ... Z < subvarietyMT ... Set.univ`
enlarges to a strict special `W ⊇ Z` with `subvarietyMT ... W = subvarietyMT ... Z`! -/
theorem exists_strictSpecial_enlargement_of_mt_lt {n d : ℕ}
    (S : SmoothQuasiProjectiveVariety n d)
    (hDimS : zariskiDim S.carrier Set.univ = d)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
    (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
    (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))
    {Z : Set S.carrier}
    (hZ_cl : IsRelZariskiClosed S.carrier Z)
    (hZ_irr : IsZariskiIrreducible S.carrier Z)
    (hZ_meets : (Z ∩ U).Nonempty)
    (hZ_lt : subvarietyMT S V U hU_open hU b₀ basis₀ Z <
      subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ) :
    ∃ W : Set S.carrier, Z ⊆ W ∧
      subvarietyMT S V U hU_open hU b₀ basis₀ W = subvarietyMT S V U hU_open hU b₀ basis₀ Z ∧
      IsStrictSpecialOn S V U hU_open hU b₀ basis₀ W := by
  let Q : Set S.carrier → Prop := fun Y ↦
    IsRelZariskiClosed S.carrier Y ∧ IsZariskiIrreducible S.carrier Y ∧
    (Y ∩ U).Nonempty ∧
    subvarietyMT S V U hU_open hU b₀ basis₀ Y = subvarietyMT S V U hU_open hU b₀ basis₀ Z
  rcases exists_max_irredClosed_enlargement S hDimS Q (fun _ h ↦ ⟨h.1, h.2.1⟩)
      ⟨hZ_cl, hZ_irr, hZ_meets, rfl⟩ with ⟨W, hZW, ⟨hWcl, hWirr, hWmeets, hWmt⟩, hWmax⟩
  have hWne : W ≠ Set.univ := by
    intro h
    rw [h] at hWmt
    exact hZ_lt.ne' hWmt
  refine ⟨W, hZW, hWmt, hWcl, hWirr, hWne, hWmeets, fun Y hYcl hYirr hWY ↦ ?_⟩
  have hle : subvarietyMT S V U hU_open hU b₀ basis₀ W ≤
      subvarietyMT S V U hU_open hU b₀ basis₀ Y :=
    subvarietyMT_mono S V U hU_open hU b₀ basis₀ hWY.subset
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  exact hWmax Y ⟨hYcl, hYirr, hWmeets.mono (Set.inter_subset_inter_left _ hWY.subset),
    heq.symm.trans hWmt⟩ hWY

end QuasiProjectiveDimensionAndEnlargement

/-! ### 2. the paper Section 6: Optima (`e`, `δ`), Lemmas 6.1–6.2, and Theorem 3 (`thm:finite`) -/

section Section6AtypicalFiniteness

variable {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
variable (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
variable (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))

/-- A **numerically atypical** strict special subvariety: `IsStrictSpecialOn` and `δ(Z) < δ(S)`. -/
def IsNumericallyAtypicalOn (dOf rOf : Set S.carrier → ℕ) (Z : Set S.carrier) : Prop :=
  IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z ∧
  periodDefect (dOf Z) (rOf Z) < periodDefect (dOf Set.univ) (rOf Set.univ)

/-- A **maximal numerically atypical** strict special subvariety of `S`. -/
def IsMaxNumericallyAtypicalOn (dOf rOf : Set S.carrier → ℕ) (Z : Set S.carrier) : Prop :=
  IsNumericallyAtypicalOn S V U hU_open hU b₀ basis₀ dOf rOf Z ∧
  ∀ Y : Set S.carrier, IsNumericallyAtypicalOn S V U hU_open hU b₀ basis₀ dOf rOf Y → ¬ Z ⊂ Y

/-- A **maximal strict special** subvariety contained in a fixed closed subset `A ⊂ S`. -/
def IsMaxStrictSpecialInOn (A Z : Set S.carrier) : Prop :=
  IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z ∧
  Z ⊆ A ∧
  ∀ Y : Set S.carrier, IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Y → Y ⊆ A → ¬ Z ⊂ Y

/-- The **atypical Hodge locus** on `U` with respect to a prescribed closed singularity locus
`SingLoc ⊂ S` (such as `p⁻¹(Sing T)` or `p⁻¹(Sing T ∪ \overline{T \ p(S)})`):
union of all strict special subvarieties `Z` that are atypical (`δ(Z) < δ(S) ∨ Z ⊆ SingLoc`).
Source: the paper §1.1 & §6 (`thm:finite`). -/
def atypicalHodgeLocusOn (dOf rOf : Set S.carrier → ℕ) (SingLoc : Set S.carrier) : Set S.carrier :=
  ⋃ (Z : Set S.carrier)
    (_hZ : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z ∧
      IsAtypicalSpecial (dOf Z) (rOf Z) (dOf Set.univ) (rOf Set.univ) (Z ⊆ SingLoc)), Z

/-- **External-input Period-Map & Local-Hodge-Locus Package for the paper §6 (`lem:period`, `lem:local`,
`thm:finite`):**
Clearly separates published external theorems from the paper's own arguments:
- **Published theorems of others:**
  1. Algebraic factorization of the period map `p : S → T` (`[BBT, Thm 1.1]` / `[Khe, Thm 3.29]`)
     and Chevalley fiber-dimension inequality (`period_fiber_component`);
  2. Local conjugacy of Deligne cocharacters on a marked branch (`[OAI, Lem 6.2]`), so the
     Mumford-Tate flag-orbit dimension `subvarietyFlagOrbitDim S V U ... Z z` is independent of
     `z ∈ Z ∩ U` (`hdOf_eq`);
  3. Local Hodge-locus detecting equations (`[OAI, Lem 6.1–6.2]`, `[BPS, Thm 1 & Cor 2]`) and
     Grauert–Remmert analytic branch dimension theorem (`local_branch_dim_bound`).
- **Mathlib-gap bridge:** `hDimS : zariskiDim S.carrier Set.univ = d` (Krull dimension of a
  smooth irreducible `d`-dimensional complex variety equals its complex manifold dimension `d`).

the paper's OWN steps (`lemma_6_1_deltaOpt_is_eOpt`, `lemma_6_2_local_codim_ineq`,
`thm3_finite_max_numerically_atypical`, `thm3_finite_max_special_in_closed`,
`thm3_atypical_locus_finite_union`) are ALL genuinely proved below! -/
structure PeriodMapPrintedInputs where
  /-- Krull dimension of the smooth `d`-dimensional irreducible variety `S` equals `d`. -/
  hDimS : zariskiDim S.carrier Set.univ = d
  /-- Model-tied flag-orbit dimension `d(Z)` on subvarieties, literally equal to smooth quasi-projective variety's
  `subvarietyFlagOrbitDim` at every marked point `z ∈ Z ∩ U` (`[OAI, Lem 6.2]`). -/
  dOf : Set S.carrier → ℕ
  hdOf_eq : ∀ (Z : Set S.carrier) (z : U), z.1 ∈ Z →
    dOf Z = subvarietyFlagOrbitDim S V U hU_open hU b₀ basis₀ Z z
  /-- Period-image dimension `r(Z) = dim \overline{p(Z)}` (`[BBT, Thm 1.1]` / `[Khe, Thm 3.29]`). -/
  rOf : Set S.carrier → ℕ
  rOf_mono : ∀ {Z₁ Z₂ : Set S.carrier}, Z₁ ⊆ Z₂ → rOf Z₁ ≤ rOf Z₂
  /-- **`[BBT, Thm 1.1]` + Chevalley fiber-dimension inequality (`lem:period` setup):**
  For `Z ⊂ Y` in a closed input `X`, letting `C = \overline{p(Z)}`, there is an irreducible
  component `W` of `Y ∩ p⁻¹(C)` in `X` with `Z ⊆ W ⊆ Y`, `r(W) = r(Z)`, `M_W ≤ M_Z` (from
  same period in quotient + specialization on `Z`), and if `W = Z` then the fiber-dimension
  inequality gives `dim Y - r(Y) ≤ dim Z - r(Z)`. -/
  period_fiber_component :
    ∀ {X Z Y : Set S.carrier},
      IrredClosedOn S U X Z → IrredClosedOn S U X Y → Z ⊂ Y →
      ∃ W : Set S.carrier,
        IrredClosedOn S U X W ∧ Z ⊆ W ∧ W ⊆ Y ∧
        rOf W = rOf Z ∧
        subvarietyMT S V U hU_open hU b₀ basis₀ W ≤ subvarietyMT S V U hU_open hU b₀ basis₀ Z ∧
        (W = Z → (natDim S Y : ℤ) - (rOf Y : ℤ) ≤ (natDim S Z : ℤ) - (rOf Z : ℤ))
  /-- **`[OAI, Lem 6.1–6.2]` + `[BPS, Thm 1 & Cor 2]` + Grauert–Remmert analytic branch dimension
  theorem (`lem:local` setup):**
  For a strict special `Z` and any irreducible closed enlargement `Z ⊆ Y`, the detecting rational
  tensors for `M_Z` cut out an irreducible closed tensor-component image `I ⊇ Z` with `M_I ≤ M_Z`;
  once specialness forces `I = Z` (proved in `lemma_6_2_tensor_component_eq_of_strictSpecial`),
  the Grauert–Remmert branch dimension bound in `M_Y(ℂ) F(z)` gives
  `dim Y ≤ dim Z + (d(Y) - d(Z))`. -/
  local_branch_dim_bound :
    ∀ {Z Y : Set S.carrier},
      IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z →
      IrredClosedOn S U Set.univ Y →
      Z ⊆ Y →
      ∃ I : Set S.carrier,
        IsRelZariskiClosed S.carrier I ∧ IsZariskiIrreducible S.carrier I ∧
        Z ⊆ I ∧
        subvarietyMT S V U hU_open hU b₀ basis₀ I ≤ subvarietyMT S V U hU_open hU b₀ basis₀ Z ∧
        (I = Z → natDim S Y ≤ natDim S Z + (dOf Y - dOf Z))

/-- Helper: if `Z ⊆ Y` and `(Z ∩ U).Nonempty` and `M_Z ≤ M_Y` (automatic!), then `dOf Z ≤ dOf Y`,
and if `M_W ≤ M_Z` with `Z ⊆ W`, then `dOf W = dOf Z` — **PROVED** directly from `hdOf_eq` and
our unconditional Mumford-Tate `flagOrbitDim_mono`! -/
theorem PeriodMapPrintedInputs.dOf_mono
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {Z Y : Set S.carrier} (hZ_meets : (Z ∩ U).Nonempty) (hZY : Z ⊆ Y) :
    P.dOf Z ≤ P.dOf Y := by
  rcases hZ_meets with ⟨z, hzZ, hzU⟩
  rw [P.hdOf_eq Z ⟨z, hzU⟩ hzZ, P.hdOf_eq Y ⟨z, hzU⟩ (hZY hzZ)]
  exact flagOrbitDim_mono (subvarietyMT_mono S V U hU_open hU b₀ basis₀ hZY) _

theorem PeriodMapPrintedInputs.dOf_eq_of_mt_eq
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {Z Y : Set S.carrier} (hZ_meets : (Z ∩ U).Nonempty) (hZY : Z ⊆ Y)
    (hMT : subvarietyMT S V U hU_open hU b₀ basis₀ Z = subvarietyMT S V U hU_open hU b₀ basis₀ Y) :
    P.dOf Z = P.dOf Y := by
  rcases hZ_meets with ⟨z, hzZ, hzU⟩
  rw [P.hdOf_eq Z ⟨z, hzU⟩ hzZ, P.hdOf_eq Y ⟨z, hzU⟩ (hZY hzZ)]
  simp only [subvarietyFlagOrbitDim, hMT]

/-- **the paper Lemma 6.1 (`lem:period`, §6) — Proved on graded-polarizable variations over smooth quasi-projective varieties:**
Every `δ`-optimum on a closed input `X` is an `e`-optimum on `X`! -/
theorem lemma_6_1_deltaOpt_is_eOpt
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {X Z : Set S.carrier}
    (hZ : IsDeltaOptimumOn S U P.dOf P.rOf X Z) :
    IsEOptimumOn S U P.dOf X Z := by
  refine ⟨hZ.1, fun Y hYX hZY ↦ ?_⟩
  rcases P.period_fiber_component hZ.1 hYX hZY with ⟨W, hWX, hZW, _, hrW, hMT_W_le, hFiber⟩
  have hMT_eq : subvarietyMT S V U hU_open hU b₀ basis₀ Z =
      subvarietyMT S V U hU_open hU b₀ basis₀ W :=
    le_antisymm (subvarietyMT_mono S V U hU_open hU b₀ basis₀ hZW) hMT_W_le
  have hdW : P.dOf W = P.dOf Z := (P.dOf_eq_of_mt_eq S V U hU_open hU b₀ basis₀ hZ.1.2.2.1 hZW hMT_eq).symm
  have hWeq : W = Z := by
    by_contra hne
    have hltW : Z ⊂ W := ssubset_iff_subset_ne.mpr ⟨hZW, fun h ↦ hne h.symm⟩
    have hDeltaLt : periodDefect (P.dOf Z) (P.rOf Z) < periodDefect (P.dOf W) (P.rOf W) :=
      hZ.2 W hWX hltW
    rw [hdW, hrW] at hDeltaLt
    exact lt_irrefl _ hDeltaLt
  have hDimIneq : (natDim S Y : ℤ) - (P.rOf Y : ℤ) ≤ (natDim S Z : ℤ) - (P.rOf Z : ℤ) :=
    hFiber hWeq
  have hDeltaLtY : periodDefect (P.dOf Z) (P.rOf Z) < periodDefect (P.dOf Y) (P.rOf Y) :=
    hZ.2 Y hYX hZY
  unfold periodDefect at hDeltaLtY
  unfold baseDefect
  linarith

/-- **the paper Lemma 6.2, Part 1 (`lem:local`, §6) — Proved Unconditionally:**
If `Z` is strict special and `I` is any irreducible Zariski-closed component image containing `Z`
whose generic Mumford–Tate group satisfies `M_I ≤ M_Z` (e.g., from detecting rational tensors
fixing `I` and connectedness of `M_Z`), then **specialness forces `I = Z`**! -/
theorem lemma_6_2_tensor_component_eq_of_strictSpecial
    {Z I : Set S.carrier}
    (hZ : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z)
    (hI_cl : IsRelZariskiClosed S.carrier I) (hI_irr : IsZariskiIrreducible S.carrier I)
    (hZI : Z ⊆ I)
    (hMT_le : subvarietyMT S V U hU_open hU b₀ basis₀ I ≤
      subvarietyMT S V U hU_open hU b₀ basis₀ Z) :
    I = Z := by
  by_contra hne
  have hlt := hZ.2.2.2.2 I hI_cl hI_irr (ssubset_iff_subset_ne.mpr ⟨hZI, fun h ↦ hne h.symm⟩)
  exact (lt_of_lt_of_le hlt hMT_le).false

/-- **the paper Lemma 6.2, Part 2 (`lem:local`, §6) — Proved on graded-polarizable variations over smooth quasi-projective varieties:**
For every strict special `Z` and every irreducible closed enlargement `Z ⊆ Y`,
`dim Y - dim Z ≤ d(Y) - d(Z)` and `e(Z) ≤ e(Y)`! -/
theorem lemma_6_2_local_codim_ineq
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {Z Y : Set S.carrier}
    (hZ : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z)
    (hY : IrredClosedOn S U Set.univ Y)
    (hZY : Z ⊆ Y) :
    (natDim S Y : ℤ) - (natDim S Z : ℤ) ≤ (P.dOf Y : ℤ) - (P.dOf Z : ℤ) ∧
    baseDefect (P.dOf Z) (natDim S Z) ≤ baseDefect (P.dOf Y) (natDim S Y) := by
  have hd_le : P.dOf Z ≤ P.dOf Y := P.dOf_mono S V U hU_open hU b₀ basis₀ hZ.2.2.2.1 hZY
  rcases P.local_branch_dim_bound hZ hY hZY with ⟨I, hIcl, hIirr, hZI, hIMT, hBound⟩
  have hIeq : I = Z :=
    lemma_6_2_tensor_component_eq_of_strictSpecial S V U hU_open hU b₀ basis₀ hZ hIcl hIirr hZI hIMT
  have hdim_le := hBound hIeq
  have hineq : (natDim S Y : ℤ) - (natDim S Z : ℤ) ≤ (P.dOf Y : ℤ) - (P.dOf Z : ℤ) := by omega
  refine ⟨hineq, ?_⟩
  unfold baseDefect
  linarith

/-- **the paper Theorem 3(a) (`thm:finite`, §6) — Proved on graded-polarizable variations over smooth quasi-projective varieties:**
Given finiteness of `e`-optima on `S` (`thm:all`), there are finitely many maximal numerically
atypical strict special subvarieties, and every numerically atypical strict special `Z` lies in a
maximal one! -/
theorem thm3_finite_max_numerically_atypical
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite) :
    { Z : Set S.carrier | IsMaxNumericallyAtypicalOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf Z }.Finite ∧
    ∀ Z : Set S.carrier,
      IsNumericallyAtypicalOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf Z →
      ∃ W : Set S.carrier,
        IsMaxNumericallyAtypicalOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf W ∧ Z ⊆ W := by
  -- Every maximal numerically atypical `Z` is a `δ`-optimum on `S`, hence an `e`-optimum by Lemma 6.1!
  have hSub : { Z : Set S.carrier |
      IsMaxNumericallyAtypicalOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf Z } ⊆
      { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z } := by
    intro Z hMax
    -- Enlarge `Z` maximally among irreducible closed subsets meeting `U` with `δ ≤ δ(Z)`:
    let Q : Set S.carrier → Prop := fun Y ↦
      IrredClosedOn S U Set.univ Y ∧
      periodDefect (P.dOf Y) (P.rOf Y) ≤ periodDefect (P.dOf Z) (P.rOf Z)
    have hZ_ic : IrredClosedOn S U Set.univ Z :=
      ⟨hMax.1.1.1, hMax.1.1.2.1, hMax.1.1.2.2.2.1, Set.subset_univ _⟩
    rcases exists_max_irredClosed_enlargement S P.hDimS Q (fun _ h ↦ ⟨h.1.1, h.1.2.1⟩)
        ⟨hZ_ic, le_rfl⟩ with ⟨W, hZW, ⟨hWic, hWdelta_le⟩, hWmax⟩
    have hWdelta_lt : periodDefect (P.dOf W) (P.rOf W) <
        periodDefect (P.dOf Set.univ) (P.rOf Set.univ) :=
      lt_of_le_of_lt hWdelta_le hMax.1.2
    have hWne : W ≠ Set.univ := by
      intro h; rw [h] at hWdelta_lt; exact lt_irrefl _ hWdelta_lt
    -- `W` is a `δ`-optimum on `S`:
    have hWdeltaOpt : IsDeltaOptimumOn S U P.dOf P.rOf Set.univ W := by
      refine ⟨hWic, fun Y hYic hWY ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      exact hWmax Y ⟨hYic, le_trans hnot hWdelta_le⟩ hWY
    -- `W` is strict special (since enlarging with the same `M_W` preserves `d` and can only raise `r`, lowering `δ`!):
    have hWsp : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ W := by
      refine ⟨hWic.1, hWic.2.1, hWne, hWic.2.2.1, fun Y hYcl hYirr hWY ↦ ?_⟩
      have hle := subvarietyMT_mono S V U hU_open hU b₀ basis₀ hWY.subset
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hYic : IrredClosedOn S U Set.univ Y :=
        ⟨hYcl, hYirr, hWic.2.2.1.mono (Set.inter_subset_inter_left _ hWY.subset), Set.subset_univ _⟩
      have hdEq := P.dOf_eq_of_mt_eq S V U hU_open hU b₀ basis₀ hWic.2.2.1 hWY.subset heq
      have hrLe := P.rOf_mono hWY.subset
      have hDeltaLt := hWdeltaOpt.2 Y hYic hWY
      unfold periodDefect at hDeltaLt
      omega
    -- By maximality of `Z`, `W = Z`!
    have hWeq : Z = W := by
      by_contra hne
      exact hMax.2 W ⟨hWsp, hWdelta_lt⟩ (ssubset_iff_subset_ne.mpr ⟨hZW, hne⟩)
    rw [hWeq]
    exact lemma_6_1_deltaOpt_is_eOpt S V U hU_open hU b₀ basis₀ P hWdeltaOpt
  refine ⟨hfinS.subset hSub, fun Z hZ ↦ ?_⟩
  rcases exists_max_irredClosed_enlargement S P.hDimS
      (IsNumericallyAtypicalOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf)
      (fun _ h ↦ ⟨h.1.1, h.1.2.1⟩) hZ with ⟨W, hZW, hW, hWmax⟩
  exact ⟨W, ⟨hW, hWmax⟩, hZW⟩

/-- **the paper Theorem 3(b) (`thm:finite`, §6) — Proved on graded-polarizable variations over smooth quasi-projective varieties:**
For any proper relative Zariski-closed subset `A ⊂ S`, given finiteness of `e`-optima on `A`
(`thm:all`), there are finitely many maximal strict special subvarieties contained in `A`, and
every strict special `Z ⊆ A` lies in a maximal one! -/
theorem thm3_finite_max_special_in_closed
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {A : Set S.carrier} (hA_ne : A ≠ Set.univ)
    (hfinA : { Z : Set S.carrier | IsEOptimumOn S U P.dOf A Z }.Finite) :
    { Z : Set S.carrier | IsMaxStrictSpecialInOn S V U hU_open hU b₀ basis₀ A Z }.Finite ∧
    ∀ Z : Set S.carrier,
      IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z → Z ⊆ A →
      ∃ W : Set S.carrier,
        IsMaxStrictSpecialInOn S V U hU_open hU b₀ basis₀ A W ∧ Z ⊆ W := by
  have hSub : { Z : Set S.carrier | IsMaxStrictSpecialInOn S V U hU_open hU b₀ basis₀ A Z } ⊆
      { Z : Set S.carrier | IsEOptimumOn S U P.dOf A Z } := by
    intro Z hMax
    have hZ_ic : IrredClosedOn S U A Z :=
      ⟨hMax.1.1, hMax.1.2.1, hMax.1.2.2.2.1, hMax.2.1⟩
    refine ⟨hZ_ic, fun Y hYic hZY ↦ ?_⟩
    -- `Y` is NOT strict special (by maximality of `Z` in `A`), and `Y ≠ Set.univ` (since `Y ⊆ A ≠ Set.univ`):
    have hY_notSp : ¬ IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Y :=
      fun hYsp ↦ hMax.2.2 Y hYsp hYic.2.2.2 hZY
    have hY_ne : Y ≠ Set.univ := fun h ↦ hA_ne (Set.eq_univ_of_univ_subset (h ▸ hYic.2.2.2))
    -- Hence `Y` admits a strict irreducible closed enlargement `Y ⊂ W` with `M_W = M_Y` (so `d(W) = d(Y)`!):
    have hexW : ∃ W : Set S.carrier,
        IsRelZariskiClosed S.carrier W ∧ IsZariskiIrreducible S.carrier W ∧
        Y ⊂ W ∧
        subvarietyMT S V U hU_open hU b₀ basis₀ Y = subvarietyMT S V U hU_open hU b₀ basis₀ W := by
      by_contra hno
      push Not at hno
      apply hY_notSp
      refine ⟨hYic.1, hYic.2.1, hY_ne, hYic.2.2.1, fun W hWcl hWirr hYW ↦ ?_⟩
      exact lt_of_le_of_ne (subvarietyMT_mono S V U hU_open hU b₀ basis₀ hYW.subset)
        (hno W hWcl hWirr hYW)
    rcases hexW with ⟨W, hWcl, hWirr, hYW, hMT_eq⟩
    have hWic : IrredClosedOn S U Set.univ W :=
      ⟨hWcl, hWirr, hYic.2.2.1.mono (Set.inter_subset_inter_left _ hYW.subset), Set.subset_univ _⟩
    have heZW : baseDefect (P.dOf Z) (natDim S Z) ≤ baseDefect (P.dOf W) (natDim S W) :=
      (lemma_6_2_local_codim_ineq S V U hU_open hU b₀ basis₀ P hMax.1 hWic
        (hZY.subset.trans hYW.subset)).2
    have hdYW : P.dOf Y = P.dOf W :=
      P.dOf_eq_of_mt_eq S V U hU_open hU b₀ basis₀ hYic.2.2.1 hYW.subset hMT_eq
    have hdimLt : natDim S Y < natDim S W :=
      natDim_lt_of_ssubset S P.hDimS hYic.2.1.1 hWcl hWirr hYW
    have heWY : baseDefect (P.dOf W) (natDim S W) < baseDefect (P.dOf Y) (natDim S Y) := by
      unfold baseDefect; rw [hdYW]; omega
    exact lt_of_le_of_lt heZW heWY
  refine ⟨hfinA.subset hSub, fun Z hZ hZA ↦ ?_⟩
  rcases exists_max_irredClosed_enlargement S P.hDimS
      (fun Y ↦ IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Y ∧ Y ⊆ A)
      (fun _ h ↦ ⟨h.1.1, h.1.2.1⟩) ⟨hZ, hZA⟩ with ⟨W, hZW, ⟨hWsp, hWA⟩, hWmax⟩
  exact ⟨W, ⟨hWsp, hWA, fun Y hYsp hYA hWY ↦ hWmax Y ⟨hYsp, hYA⟩ hWY⟩, hZW⟩

/-- **the paper Theorem 3(c) (`thm:finite`, §6) — Proved on graded-polarizable variations over smooth quasi-projective varieties:**
For any proper relative Zariski-closed singularity locus `SingLoc ⊂ S` (e.g. `p⁻¹(Sing T)` or
`p⁻¹(Sing T ∪ \overline{T \ p(S)})`), given finiteness of `e`-optima on `S` and `SingLoc`
(`thm:all`), the **atypical Hodge locus** `atypicalHodgeLocusOn` is a **finite union of proper
strict special subvarieties**, and in particular is a **proper relative Zariski-closed subset**
of `S`! -/
theorem thm3_atypical_locus_finite_union
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {SingLoc : Set S.carrier} (hSing_ne : SingLoc ≠ Set.univ)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite)
    (hfinSing : { Z : Set S.carrier | IsEOptimumOn S U P.dOf SingLoc Z }.Finite) :
    ∃ F : Finset (Set S.carrier),
      (∀ W ∈ F, IsStrictSpecialOn S V U hU_open hU b₀ basis₀ W ∧
        IsAtypicalSpecial (P.dOf W) (P.rOf W) (P.dOf Set.univ) (P.rOf Set.univ) (W ⊆ SingLoc)) ∧
      atypicalHodgeLocusOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf SingLoc = (⋃ W ∈ F, W) ∧
      IsRelZariskiClosed S.carrier
        (atypicalHodgeLocusOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf SingLoc) ∧
      atypicalHodgeLocusOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf SingLoc ≠ Set.univ := by
  classical
  rcases thm3_finite_max_numerically_atypical S V U hU_open hU b₀ basis₀ P hfinS with
    ⟨hFinNum, hCovNum⟩
  rcases thm3_finite_max_special_in_closed S V U hU_open hU b₀ basis₀ P hSing_ne hfinSing with
    ⟨hFinSing, hCovSing⟩
  let F : Finset (Set S.carrier) := hFinNum.toFinset ∪ hFinSing.toFinset
  have hF_prop : ∀ W ∈ F, IsStrictSpecialOn S V U hU_open hU b₀ basis₀ W ∧
      IsAtypicalSpecial (P.dOf W) (P.rOf W) (P.dOf Set.univ) (P.rOf Set.univ) (W ⊆ SingLoc) := by
    intro W hW
    rcases Finset.mem_union.mp hW with h1 | h2
    · have hMax := hFinNum.mem_toFinset.mp h1
      exact ⟨hMax.1.1, Or.inl hMax.1.2⟩
    · have hMax := hFinSing.mem_toFinset.mp h2
      exact ⟨hMax.1, Or.inr hMax.2.1⟩
  have hEq : atypicalHodgeLocusOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf SingLoc = ⋃ W ∈ F, W := by
    ext x
    simp only [atypicalHodgeLocusOn, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Z, ⟨hZsp, hZnum | hZsing⟩, hxZ⟩
      · rcases hCovNum Z ⟨hZsp, hZnum⟩ with ⟨W, hWmax, hZW⟩
        exact ⟨W, Finset.mem_union_left _ (hFinNum.mem_toFinset.mpr hWmax), hZW hxZ⟩
      · rcases hCovSing Z hZsp hZsing with ⟨W, hWmax, hZW⟩
        exact ⟨W, Finset.mem_union_right _ (hFinSing.mem_toFinset.mpr hWmax), hZW hxZ⟩
    · rintro ⟨W, hWF, hxW⟩
      exact ⟨W, hF_prop W hWF, hxW⟩
  have hClosed : IsRelZariskiClosed S.carrier (⋃ W ∈ F, W) :=
    isRelZariskiClosed_biUnion_finset F fun W hW ↦ (hF_prop W hW).1.1
  have hProper : (⋃ W ∈ F, W) ≠ Set.univ :=
    biUnion_proper_ne_univ S F (fun W hW ↦ (hF_prop W hW).1.1) (fun W hW ↦ (hF_prop W hW).1.2.2.1)
  exact ⟨F, hF_prop, hEq, hEq ▸ hClosed, hEq ▸ hProper⟩

end Section6AtypicalFiniteness

/-! ### 3. the paper Section 7.1: Full Theorem 5 (`thm:typical`) & Pure Analytic Density on `GradedPolarizableIVMHS` -/

section FullTheorem5

variable {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
variable (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
variable (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))

/-- **Theorem 5 direction `(1) ⇒ (2)`:** Zariski density of `fullHodgeLocusOn` implies
Zariski density of `typicalHodgeLocusOn` (removing the proper closed atypical locus from
`thm3_atypical_locus_finite_union`; no `Thm5PrintedInputs` needed!). -/
theorem thm5_full_to_typical
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {SingLoc : Set S.carrier} (hSing_ne : SingLoc ≠ Set.univ)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite)
    (hfinSing : { Z : Set S.carrier | IsEOptimumOn S U P.dOf SingLoc Z }.Finite)
    (hfull : IsZariskiDense S.carrier (fullHodgeLocusOn S V U hU_open hU b₀ basis₀)) :
    IsZariskiDense S.carrier
      (typicalHodgeLocusOn S V U hU_open hU b₀ basis₀
        (P.dOf Set.univ) (P.rOf Set.univ) P.dOf P.rOf (fun Z ↦ Z ⊆ SingLoc)) := by
  rcases thm3_atypical_locus_finite_union S V U hU_open hU b₀ basis₀ P hSing_ne hfinS hfinSing with
    ⟨_, _, _, hAtyp_cl, hAtyp_ne⟩
  rw [isZariskiDense_iff] at hfull ⊢
  intro A hA_cl hA_ne
  let A_atyp := atypicalHodgeLocusOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf SingLoc
  have hU_cl : IsRelZariskiClosed S.carrier (A ∪ A_atyp) := by
    let _ : TopologicalSpace S.carrier := zariskiTopology S.carrier
    exact isClosed_zariskiTopology_iff.mp
      ((isClosed_zariskiTopology_iff.mpr hA_cl).union (isClosed_zariskiTopology_iff.mpr hAtyp_cl))
  have hU_ne : A ∪ A_atyp ≠ Set.univ :=
    union_proper_ne_univ S hA_cl hA_ne hAtyp_cl hAtyp_ne
  rcases hfull (A ∪ A_atyp) hU_cl hU_ne with ⟨s, hsFull, hsNot⟩
  rw [Set.mem_union] at hsNot; push Not at hsNot
  simp only [fullHodgeLocusOn, Set.mem_iUnion, exists_prop] at hsFull
  rcases hsFull with ⟨Z, hZsp, hsZ⟩
  have hZtyp : IsTypicalSpecial (P.dOf Z) (P.rOf Z) (P.dOf Set.univ) (P.rOf Set.univ) (Z ⊆ SingLoc) := by
    intro hAtyp
    exact hsNot.2 (Set.mem_iUnion₂.mpr ⟨Z, ⟨hZsp, hAtyp⟩, hsZ⟩)
  exact ⟨s, Set.mem_iUnion₂.mpr ⟨Z, ⟨hZsp, hZtyp⟩, hsZ⟩, hsNot.1⟩

/-- **Theorem 5 direction `(1) ⇒ (3)`:** Zariski density of `fullHodgeLocusOn` implies existence
of a strict special subvariety `Z` with `e(Z) = e(S)` (by `lemma_6_2_local_codim_ineq`,
`exists_max_irredClosed_enlargement`, and `hfinS`; no `Thm5PrintedInputs` needed!). -/
theorem thm5_full_to_exists_eq_defect
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite)
    (hfull : IsZariskiDense S.carrier (fullHodgeLocusOn S V U hU_open hU b₀ basis₀)) :
    ∃ Z : Set S.carrier,
      IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z ∧
      baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d := by
  by_contra hnone
  push Not at hnone
  classical
  let F := hfinS.toFinset.filter (fun W : Set S.carrier ↦ W ≠ Set.univ)
  have hF_cl : ∀ W ∈ F, IsRelZariskiClosed S.carrier W := fun W hW ↦
    (hfinS.mem_toFinset.mp (Finset.mem_filter.mp hW).1).1.1
  have hF_ne : ∀ W ∈ F, W ≠ Set.univ := fun W hW ↦ (Finset.mem_filter.mp hW).2
  have hUnion_cl : IsRelZariskiClosed S.carrier (⋃ W ∈ F, W) :=
    isRelZariskiClosed_biUnion_finset F hF_cl
  have hUnion_ne : (⋃ W ∈ F, W) ≠ Set.univ :=
    biUnion_proper_ne_univ S F hF_cl hF_ne
  rw [isZariskiDense_iff] at hfull
  rcases hfull (⋃ W ∈ F, W) hUnion_cl hUnion_ne with ⟨s, hsFull, hsNot⟩
  simp only [fullHodgeLocusOn, Set.mem_iUnion, exists_prop] at hsFull
  rcases hsFull with ⟨Z, hZsp, hsZ⟩
  have hSuniv_ic : IrredClosedOn S U Set.univ Set.univ :=
    ⟨isRelZariskiClosed_univ S.carrier, S.irreducible, ⟨b₀.1, Set.mem_univ _, b₀.2⟩, Set.Subset.rfl⟩
  have heZ_le : baseDefect (P.dOf Z) (natDim S Z) ≤ baseDefect (P.dOf Set.univ) d := by
    simpa [natDim_univ S P.hDimS] using
      (lemma_6_2_local_codim_ineq S V U hU_open hU b₀ basis₀ P hZsp hSuniv_ic (Set.subset_univ Z)).2
  have heZ_lt : baseDefect (P.dOf Z) (natDim S Z) < baseDefect (P.dOf Set.univ) d :=
    lt_of_le_of_ne heZ_le (hnone Z hZsp)
  let Q : Set S.carrier → Prop := fun W ↦
    IrredClosedOn S U Set.univ W ∧
    baseDefect (P.dOf W) (natDim S W) ≤ baseDefect (P.dOf Z) (natDim S Z)
  have hZ_ic : IrredClosedOn S U Set.univ Z :=
    ⟨hZsp.1, hZsp.2.1, hZsp.2.2.2.1, Set.subset_univ _⟩
  rcases exists_max_irredClosed_enlargement S P.hDimS Q (fun _ h ↦ ⟨h.1.1, h.1.2.1⟩)
      ⟨hZ_ic, le_rfl⟩ with ⟨W, hZW, ⟨hWic, hWe_le⟩, hWmax⟩
  have hWne : W ≠ Set.univ := by
    intro h; rw [h, natDim_univ S P.hDimS] at hWe_le; linarith
  have hWopt : IsEOptimumOn S U P.dOf Set.univ W := by
    refine ⟨hWic, fun Y hYic hWY ↦ ?_⟩
    by_contra hnot; push Not at hnot
    exact hWmax Y ⟨hYic, le_trans hnot hWe_le⟩ hWY
  have hWF : W ∈ F := Finset.mem_filter.mpr ⟨hfinS.mem_toFinset.mpr hWopt, hWne⟩
  exact hsNot (Set.mem_biUnion hWF (hZW hsZ))

/-- **the paper Main Theorem 5 (`thm:typical`, §7.1) — Full Equivalence
`(1) ⇔ (2) ⇔ (3)` Directly on graded-polarizable variations over smooth quasi-projective varieties!**
Wires:
- Section 6's `thm3_atypical_locus_finite_union` & `lemma_6_2_local_codim_ineq`,
- smooth quasi-projective variety's unconditional `exists_max_irredClosed_enlargement`, `isRelZariskiClosed_biUnion_finset`,
  `biUnion_proper_ne_univ`, and `union_proper_ne_univ`,
- the density-sufficiency module's ALREADY-PROVED **`thm5_sufficiency_zariski_dense`** for `(3) ⇒ (1)` (plus `[CDK]`/`[BBT]`
  algebraicity `pointwiseHodgeLocusOn ⊆ fullHodgeLocusOn`).

Concludes the full three-way equivalence:
1. `IsZariskiDense S.carrier (fullHodgeLocusOn ...)`
2. `IsZariskiDense S.carrier (typicalHodgeLocusOn ...)`
3. `∃ Z, IsStrictSpecialOn ... Z ∧ baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d`! -/
theorem thm5_full_equivalence
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {SingLoc : Set S.carrier} (hSing_ne : SingLoc ≠ Set.univ)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite)
    (hfinSing : { Z : Set S.carrier | IsEOptimumOn S U P.dOf SingLoc Z }.Finite)
    -- `[CDK]`/`[BBT]` algebraicity of Hodge loci: every pointwise Hodge-locus point in `U` lies
    -- on a strict special subvariety meeting `U`.
    (hCDK : pointwiseHodgeLocusOn S V U hU b₀ basis₀ ⊆
      fullHodgeLocusOn S V U hU_open hU b₀ basis₀)
    -- Local `Thm5PrintedInputs` supplier for any strict special `Z` achieving `e(Z) = e(S)`
    -- (needed ONLY for `(3) ⇒ (1)`, via the density-sufficiency module's `thm5_sufficiency_zariski_dense`!).
    (hLocalSlice : ∀ Z : Set S.carrier,
      IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z →
      baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d →
      Nonempty (Thm5PrintedInputs S V U hU_open hU b₀ basis₀ Z (natDim S Z))) :
    let fullHL := fullHodgeLocusOn S V U hU_open hU b₀ basis₀
    let typHL := typicalHodgeLocusOn S V U hU_open hU b₀ basis₀
      (P.dOf Set.univ) (P.rOf Set.univ) P.dOf P.rOf (fun Z ↦ Z ⊆ SingLoc)
    (IsZariskiDense S.carrier fullHL ↔ IsZariskiDense S.carrier typHL) ∧
    (IsZariskiDense S.carrier fullHL ↔
      ∃ Z : Set S.carrier,
        IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z ∧
        baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d) := by
  intro fullHL typHL
  have h12 : IsZariskiDense S.carrier fullHL ↔ IsZariskiDense S.carrier typHL := by
    constructor
    · exact thm5_full_to_typical S V U hU_open hU b₀ basis₀ P hSing_ne hfinS hfinSing
    · intro htyp
      rw [isZariskiDense_iff] at htyp ⊢
      intro A hA_cl hA_ne
      rcases htyp A hA_cl hA_ne with ⟨s, hsTyp, hsNot⟩
      simp only [typHL, typicalHodgeLocusOn, Set.mem_iUnion, exists_prop] at hsTyp
      rcases hsTyp with ⟨Z, ⟨hZsp, _⟩, hsZ⟩
      exact ⟨s, Set.mem_iUnion₂.mpr ⟨Z, hZsp, hsZ⟩, hsNot⟩
  have h13 : IsZariskiDense S.carrier fullHL ↔
      ∃ Z : Set S.carrier,
        IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z ∧
        baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d := by
    constructor
    · exact thm5_full_to_exists_eq_defect S V U hU_open hU b₀ basis₀ P hfinS
    · -- `(3) ⇒ (1)`: Directly invokes the density-sufficiency module's ALREADY-PROVED `thm5_sufficiency_zariski_dense`!
      rintro ⟨Z, hZsp, hEq⟩
      rcases hLocalSlice Z hZsp hEq with ⟨hIn⟩
      have hdS_eq : P.dOf Set.univ =
          subvarietyFlagOrbitDim S V U hU_open hU b₀ basis₀ Set.univ b₀ :=
        P.hdOf_eq Set.univ b₀ (Set.mem_univ _)
      have hdZ_eq : P.dOf Z =
          subvarietyFlagOrbitDim S V U hU_open hU b₀ basis₀ Z hIn.z :=
        P.hdOf_eq Z hIn.z hIn.hzZ
      have hEq_stage1 :
          baseDefect (subvarietyFlagOrbitDim S V U hU_open hU b₀ basis₀ Set.univ b₀) d =
            baseDefect (subvarietyFlagOrbitDim S V U hU_open hU b₀ basis₀ Z hIn.z) (natDim S Z) := by
        rw [← hdS_eq, ← hdZ_eq, hEq]
      have hPtDense : IsZariskiDense S.carrier (pointwiseHodgeLocusOn S V U hU b₀ basis₀) :=
        thm5_sufficiency_zariski_dense S V U hU_open hU b₀ basis₀ Z (natDim S Z) hZsp hIn hEq_stage1
      rw [isZariskiDense_iff] at hPtDense ⊢
      intro A hA_cl hA_ne
      rcases hPtDense A hA_cl hA_ne with ⟨s, hsPt, hsNot⟩
      exact ⟨s, hCDK hsPt, hsNot⟩
  exact ⟨h12, h13⟩

/-- **the paper Theorem 5 Pure-Case Complex-Analytic Density on `GradedPolarizableIVMHS`:**
Instantiates the density-sufficiency module's `thm5_pure_analytic_dense` directly on graded-polarizable variations over smooth quasi-projective varieties with a subgroup
`GReal ≤ M_S` (representing the real identity component `G(ℝ)^∘`), `Flag := ℤ → Submodule ℂ (ι → ℂ)`,
`act := fun g F ↦ flagAct g.1 F`, and `G_Q := { g | IsRationalGL g.1 }`, and removes the
proper Zariski-closed atypical locus (from `thm3_atypical_locus_finite_union`) to prove
**complex-analytic density** of BOTH `fullHodgeLocusOn` and `typicalHodgeLocusOn` on `S.carrier`! -/
theorem thm5_pure_analytic_dense_on_IVMHS
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {SingLoc : Set S.carrier} (hSing_ne : SingLoc ≠ Set.univ)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite)
    (hfinSing : { Z : Set S.carrier | IsEOptimumOn S U P.dOf SingLoc Z }.Finite)
    -- Pure-case universal cover `π_cov : Stilde → S.carrier` & lifted period map `Ftilde`:
    {Stilde : Type*} [TopologicalSpace Stilde] [PathConnectedSpace Stilde]
    (π_cov : Stilde → S.carrier) (hπ_cont : Continuous π_cov) (hπ_surj : Function.Surjective π_cov)
    (Ftilde : Stilde → (ℤ → Submodule ℂ (ι → ℂ)))
    (Z : Set S.carrier) (hZsp : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z)
    -- Pure period subdomain `D_H ⊆ Ď_H` and basepoint solution `(s₀, g₀) ∈ I_ℝ`:
    (D_H : Set (ℤ → Submodule ℂ (ι → ℂ)))
    (GReal : Subgroup (Matrix.GeneralLinearGroup ι ℂ))
    (hGReal_le : GReal ≤ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ)
    (hGQ_dense : Dense { g : GReal | IsRationalGL g.1 })
    (s₀ : Stilde) (g₀ : GReal)
    (h0 : flagAct g₀.1⁻¹ (Ftilde s₀) ∈ D_H)
    (hPathLift : ∀ (s : Stilde) (γ : Path s₀ s),
      ∃ (g₁ : GReal) (gpath : Path g₀ g₁),
        ∀ t : unitInterval, flagAct (gpath t).1⁻¹ (Ftilde (γ t)) = flagAct g₀.1⁻¹ (Ftilde s₀))
    (C_sub : Set { p : Stilde × GReal // flagAct p.2.1⁻¹ (Ftilde p.1) ∈ D_H })
    (hCsub_open : IsOpen C_sub)
    (hCsub_dense_in_C : ∀ U_I : Set { p : Stilde × GReal // flagAct p.2.1⁻¹ (Ftilde p.1) ∈ D_H },
      IsOpen U_I →
      (U_I ∩ connectedComponent
        (⟨(s₀, g₀), h0⟩ : { p : Stilde × GReal // flagAct p.2.1⁻¹ (Ftilde p.1) ∈ D_H })).Nonempty →
      (U_I ∩ C_sub).Nonempty)
    (hSubm_open : ∀ W_C : Set { p : Stilde × GReal // flagAct p.2.1⁻¹ (Ftilde p.1) ∈ D_H },
      IsOpen W_C → W_C ⊆ C_sub →
      IsOpen ((fun p : { p : Stilde × GReal // flagAct p.2.1⁻¹ (Ftilde p.1) ∈ D_H } ↦ p.1.2) '' W_C))
    -- Detecting rational tensors `𝒯` for `H = M_Z` (`[OAI, Lem 6.1–6.2]`):
    -- along the universal cover `Stilde`, any rational translate `g⁻¹ • F̃(s) ∈ D_H` forces the
    -- lifted fiberwise Mumford–Tate group `fiberMT_cov s` to fix all `g`-translated tensors `g · T`
    -- (hence `fiberMT_cov s ≤ g H g⁻¹ < M_S` — PROVED below via `mt_le_conjSubgroup_of_translated_tensors`
    -- and `conjSubgroup_lt_of_lt`!), and `[CDK]` algebraicity places every such point in `fullHodgeLocusOn`.
    (fiberMT_cov : Stilde → Subgroup (Matrix.GeneralLinearGroup ι ℂ))
    (detectingTensors : Set (Σ a b : ℕ, RatTensor ι a b))
    (hDetect_H : ∀ x : Matrix.GeneralLinearGroup ι ℂ,
      (∀ t ∈ detectingTensors,
        tensorAct t.1 t.2.1 x (ratTensorToComplex t.2.2) = ratTensorToComplex t.2.2) →
      x ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Z)
    (hTranslated_fixed : ∀ (s : Stilde) (g : GReal),
      IsRationalGL g.1 → flagAct g.1⁻¹ (Ftilde s) ∈ D_H →
      ∀ x ∈ fiberMT_cov s, ∀ t ∈ detectingTensors,
        tensorAct t.1 t.2.1 x (tensorAct t.1 t.2.1 g.1 (ratTensorToComplex t.2.2)) =
          tensorAct t.1 t.2.1 g.1 (ratTensorToComplex t.2.2))
    (hCDK_cov : ∀ s : Stilde,
      fiberMT_cov s < subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ →
      π_cov s ∈ fullHodgeLocusOn S V U hU_open hU b₀ basis₀)
    -- Analytic irreducibility of smooth irreducible `S`: no proper relative Zariski-closed subset
    -- contains a nonempty complex-analytic open set.
    (hAnalyticIrred : ∀ A : Set S.carrier, IsRelZariskiClosed S.carrier A → A ≠ Set.univ →
      ∀ W : Set S.carrier, IsOpen W → W.Nonempty → (W \ A).Nonempty) :
    let fullHL := fullHodgeLocusOn S V U hU_open hU b₀ basis₀
    let typHL := typicalHodgeLocusOn S V U hU_open hU b₀ basis₀
      (P.dOf Set.univ) (P.rOf Set.univ) P.dOf P.rOf (fun W ↦ W ⊆ SingLoc)
    Dense fullHL ∧ Dense typHL := by
  intro fullHL typHL
  -- Step 1: Apply the density-sufficiency module's ALREADY-PROVED `thm5_pure_analytic_dense`!
  have hPure := thm5_pure_analytic_dense π_cov hπ_cont hπ_surj Ftilde
    (fun (g : GReal) F ↦ flagAct g.1 F) D_H { g : GReal | IsRationalGL g.1 }
    hGQ_dense s₀ g₀ h0 hPathLift C_sub hCsub_open hCsub_dense_in_C hSubm_open
  -- Step 2 (the paper — PROVED!): Every rational hit `g⁻¹ • F̃(s) ∈ D_H` satisfies
  -- `fiberMT_cov s ≤ g H g⁻¹ < M_S` (via `mt_le_conjSubgroup_of_translated_tensors` + `conjSubgroup_lt_of_lt`),
  -- hence `π_cov s ∈ fullHodgeLocusOn`!
  have hSubFull : π_cov '' { s : Stilde | ∃ g : GReal, IsRationalGL g.1 ∧ flagAct g.1⁻¹ (Ftilde s) ∈ D_H } ⊆
      fullHL := by
    rintro _ ⟨s, ⟨g, hgQ, hDH⟩, rfl⟩
    have hle : fiberMT_cov s ≤ conjSubgroup g.1 (subvarietyMT S V U hU_open hU b₀ basis₀ Z) :=
      mt_le_conjSubgroup_of_translated_tensors detectingTensors hDetect_H
        (hTranslated_fixed s g hgQ hDH)
    have hlt : conjSubgroup g.1 (subvarietyMT S V U hU_open hU b₀ basis₀ Z) <
        subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ :=
      conjSubgroup_lt_of_lt (hGReal_le g.2) (hZsp.mt_lt_ambient S)
    exact hCDK_cov s (lt_of_le_of_lt hle hlt)
  have hFullDense : Dense fullHL := hPure.2.mono hSubFull
  -- Step 2: Removing the proper closed `atypicalHodgeLocusOn` (from Theorem 3!) retains analytic density!
  rcases thm3_atypical_locus_finite_union S V U hU_open hU b₀ basis₀ P hSing_ne hfinS hfinSing with
    ⟨_, _, _, hAtyp_cl, hAtyp_ne⟩
  have hTypDense : Dense typHL := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    let A_atyp := atypicalHodgeLocusOn S V U hU_open hU b₀ basis₀ P.dOf P.rOf SingLoc
    have hWA_open : IsOpen (W \ A_atyp) :=
      hW.sdiff (isClosed_analytic_of_isRelZariskiClosed hAtyp_cl)
    have hWA_ne : (W \ A_atyp).Nonempty := hAnalyticIrred A_atyp hAtyp_cl hAtyp_ne W hW hWne
    rcases hFullDense.inter_open_nonempty (W \ A_atyp) hWA_open hWA_ne with ⟨s, ⟨hsW, hsNotAtyp⟩, hsFull⟩
    simp only [fullHL, fullHodgeLocusOn, Set.mem_iUnion, exists_prop] at hsFull
    rcases hsFull with ⟨Z', hZ'sp, hsZ'⟩
    have hZ'typ : IsTypicalSpecial (P.dOf Z') (P.rOf Z') (P.dOf Set.univ) (P.rOf Set.univ) (Z' ⊆ SingLoc) := by
      intro hAtyp
      exact hsNotAtyp (Set.mem_iUnion₂.mpr ⟨Z', ⟨hZ'sp, hAtyp⟩, hsZ'⟩)
    exact ⟨s, hsW, Set.mem_iUnion₂.mpr ⟨Z', ⟨hZ'sp, hZ'typ⟩, hsZ'⟩⟩
  exact ⟨hFullDense, hTypDense⟩

end FullTheorem5

/-! ### 4. the paper Section 7.2: Corollary 6 (`cor:typical-repair`, Both Parts) on graded-polarizable variations over smooth quasi-projective varieties -/

section Corollary6RepairedSufficientConditions

variable {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (V : GradedPolarizableIVMHS (Fin d → ℂ) S.carrier)
variable (U : Set S.carrier) (hU_open : IsOpen U) (hU : SimplyConnectedSpace U)
variable (b₀ : U) (basis₀ : Module.Basis ι ℚ (V.L.qFiber b₀))

/-- **the paper Corollary 6, Part 1 (`cor:typical-repair`, §7.2) — Proved on
graded-polarizable variations over smooth quasi-projective varieties:**
If `Z` is a typical strict special subvariety AND the period map has equidimensional fibers over
its image (`dim Z - r(Z) ≤ dim S - r(S)`), then `e(Z) = e(S)` (proved directly from Lemma 6.2 +
typicality!) and BOTH `fullHodgeLocusOn` and `typicalHodgeLocusOn` are Zariski dense in `S`! -/
theorem cor6_part1_equidimensional
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {SingLoc : Set S.carrier} (hSing_ne : SingLoc ≠ Set.univ)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite)
    (hfinSing : { Z : Set S.carrier | IsEOptimumOn S U P.dOf SingLoc Z }.Finite)
    (hCDK : pointwiseHodgeLocusOn S V U hU b₀ basis₀ ⊆
      fullHodgeLocusOn S V U hU_open hU b₀ basis₀)
    (hLocalSlice : ∀ Z : Set S.carrier,
      IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z →
      baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d →
      Nonempty (Thm5PrintedInputs S V U hU_open hU b₀ basis₀ Z (natDim S Z)))
    {Z : Set S.carrier}
    (hZsp : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z)
    (hZtyp : IsTypicalSpecial (P.dOf Z) (P.rOf Z) (P.dOf Set.univ) (P.rOf Set.univ) (Z ⊆ SingLoc))
    (hEquidim : (natDim S Z : ℤ) - (P.rOf Z : ℤ) ≤ (d : ℤ) - (P.rOf Set.univ : ℤ)) :
    let fullHL := fullHodgeLocusOn S V U hU_open hU b₀ basis₀
    let typHL := typicalHodgeLocusOn S V U hU_open hU b₀ basis₀
      (P.dOf Set.univ) (P.rOf Set.univ) P.dOf P.rOf (fun W ↦ W ⊆ SingLoc)
    baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d ∧
    IsZariskiDense S.carrier fullHL ∧
    IsZariskiDense S.carrier typHL := by
  intro fullHL typHL
  have hSuniv_ic : IrredClosedOn S U Set.univ Set.univ :=
    ⟨isRelZariskiClosed_univ S.carrier, S.irreducible, ⟨b₀.1, Set.mem_univ _, b₀.2⟩, Set.Subset.rfl⟩
  have he_le : baseDefect (P.dOf Z) (natDim S Z) ≤ baseDefect (P.dOf Set.univ) d := by
    simpa [natDim_univ S P.hDimS] using
      (lemma_6_2_local_codim_ineq S V U hU_open hU b₀ basis₀ P hZsp hSuniv_ic (Set.subset_univ Z)).2
  have hdelta_ge : periodDefect (P.dOf Set.univ) (P.rOf Set.univ) ≤
      periodDefect (P.dOf Z) (P.rOf Z) := by
    by_contra hlt; push Not at hlt
    exact hZtyp (Or.inl hlt)
  have he_ge : baseDefect (P.dOf Set.univ) d ≤ baseDefect (P.dOf Z) (natDim S Z) := by
    unfold periodDefect at hdelta_ge
    unfold baseDefect
    linarith
  have he_eq : baseDefect (P.dOf Z) (natDim S Z) = baseDefect (P.dOf Set.univ) d :=
    le_antisymm he_le he_ge
  have ⟨h12, h13⟩ := thm5_full_equivalence S V U hU_open hU b₀ basis₀ P hSing_ne hfinS hfinSing
    hCDK hLocalSlice
  have hfull : IsZariskiDense S.carrier fullHL := h13.mpr ⟨Z, hZsp, he_eq⟩
  exact ⟨he_eq, hfull, h12.mp hfull⟩

/-- **External-input Period-Image Slice Package for the paper Corollary 6, Part 2 (`cor:typical-repair`,
§7.2):**
Packages the local smooth chart on the period image `T` (at neat level) where the special image
germ `\overline{p(Z)}` is an intersection component with its Hodge subdomain `Ď_H` of the expected
codimension `c = d(S) - d(Z) ≥ 1`, plus:
- `[Khe, Thm 3.29]` dominant algebraic factorization `p : S → T` (the image of any nonempty Zariski
  open `S \ A` contains a dense algebraic open `T \ B_T` whose complement `B_T` is closed and
  avoids the smooth chart `U_T`),
- `[OAI, Lem 6.1–6.2]` rational detecting tensors for `H = M_Z` whose rational translates stay
  fixed at any preimage `s ∈ p⁻¹(t)` (since changes of marking in the quotient are rational!),
- Grauert–Remmert Local Finite Mapping Theorem on the slice `L_M ⊂ U_T` (taking our **PROVED**
  isolated fiber `{(t₀, 1)}`) and Borel–Rosenlicht unirationality of `M_S`.

the paper's OWN steps (transverse linear slice in `U_T` avoiding `B_T`, proved isolated fiber
`{(t₀, 1)}`, proved real-form identity theorem avoiding the bad image `B_A`, choosing rational
`g ∈ M_S(ℚ)`, rational-conjugation `M_s ≤ g H g⁻¹ < M_S`, lifting back to `s ∈ S \ A`, and
deducing `(1)`, `(2)`, `(3)` of Theorem 5!) are ALL genuinely proved below! -/
structure Cor6ImageSliceInputs
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    (Z : Set S.carrier) (dimT dimWZ : ℕ) where
  /-- Smooth period-image chart space `T_sm` (at neat level), reference smooth point `t₀ ∈ W_Z`,
  and lifted flag map `F_T : T_sm → Flag` (inclusion of period image into `Ď_G`). -/
  Tsm : Type*
  [topTsm : TopologicalSpace Tsm]
  t₀ : Tsm
  F_T : Tsm → (ℤ → Submodule ℂ (ι → ℂ))
  hdim_lt : dimWZ < dimT
  /-- Expected codimension `c = dimT - dimWZ = d(S) - d(Z)` of the intersection component! -/
  hExpectedCodim : dimT - dimWZ = P.dOf Set.univ - P.dOf Z
  /-- Local coordinate chart `φ_T` on a neighborhood `U_T ∋ t₀` onto `ℂ^{dimWZ} × ℂ^{dimT - dimWZ}`
  sending `t₀ ↦ 0` and cutting out `F_T⁻¹(Ď_H) ∩ U_T` by `{y = 0}`. -/
  UT : Set Tsm
  hUT_open : IsOpen UT
  ht₀_mem : t₀ ∈ UT
  φT : OpenPartialHomeomorph Tsm ((Fin dimWZ → ℂ) × (Fin (dimT - dimWZ) → ℂ))
  hφT_source : φT.source = UT
  hφT_t₀ : φT t₀ = 0
  local_image_orbit_germ : ∀ t ∈ UT,
    (F_T t ∈ flagOrbit (subvarietyMT S V U hU_open hU b₀ basis₀ Z) (F_T t₀) ↔ (φT t).2 = 0)
  /-- `[Khe, Thm 3.29]` dominant algebraic factorization: for every proper Zariski-closed `A ⊂ S`,
  there is a closed bad subset `B_A ⊂ Tsm` with `¬ UT ⊆ B_A` such that every `t ∈ UT \ B_A`
  lifts to a point `s ∈ (S \ A) ∩ U` whose fiberwise MT group fixes all `g`-translated detecting
  tensors whenever `g⁻¹ • F_T(t) ∈ Ď_H` (changes of marking in the quotient are rational!). -/
  detectingTensors : Set (Σ a b : ℕ, RatTensor ι a b)
  detect_H : ∀ x : Matrix.GeneralLinearGroup ι ℂ,
    (∀ t ∈ detectingTensors,
      tensorAct t.1 t.2.1 x (ratTensorToComplex t.2.2) = ratTensorToComplex t.2.2) →
    x ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Z
  dominant_open_lift : ∀ A : Set S.carrier, IsRelZariskiClosed S.carrier A → A ≠ Set.univ →
    ∃ B_T : Set Tsm, IsClosed B_T ∧ ¬ UT ⊆ B_T ∧
      ∀ (t : Tsm) (_ : t ∈ UT) (_ : t ∉ B_T) (g : Matrix.GeneralLinearGroup ι ℂ),
        g ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ →
        IsRationalGL g →
        flagAct g⁻¹ (F_T t) ∈ flagOrbit (subvarietyMT S V U hU_open hU b₀ basis₀ Z) (F_T t₀) →
        ∃ s : U, s.1 ∉ A ∧
          ∀ x ∈ V.markedFiberMT U hU b₀ basis₀ s, ∀ τ ∈ detectingTensors,
            tensorAct τ.1 τ.2.1 x (tensorAct τ.1 τ.2.1 g (ratTensorToComplex τ.2.2)) =
              tensorAct τ.1 τ.2.1 g (ratTensorToComplex τ.2.2)
  /-- Grauert–Remmert Local Finite Mapping Theorem on the `c`-dimensional slice `L_M ⊂ U_T`: -/
  grauert_remmert_image_slice :
    ∀ (M : (Fin (dimT - dimWZ) → ℂ) →ₗ[ℂ] (Fin dimWZ → ℂ)) (B_T : Set Tsm),
      dimT - dimWZ = P.dOf Set.univ - P.dOf Z →
      (∀ t ∈ UT, (∃ y : Fin (dimT - dimWZ) → ℂ, φT t = (M y, y)) →
        F_T t ∈ flagOrbit (subvarietyMT S V U hU_open hU b₀ basis₀ Z) (F_T t₀) → t = t₀) →
      (∃ y₀ : Fin (dimT - dimWZ) → ℂ, (M y₀, y₀) ∈ φT.target ∧ φT.symm (M y₀, y₀) ∉ B_T) →
      IsClosed B_T →
      ∃ (V_G B_G : Set (Matrix.GeneralLinearGroup ι ℂ))
        (m : ℕ) (r : ℝ) (_ : 0 < r)
        (ψ : (Fin m → ℂ) → Matrix.GeneralLinearGroup ι ℂ)
        (f : (Fin m → ℂ) → ℂ),
        (∀ g ∈ V_G, g ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ →
          ∃ t ∈ UT, (∃ y : Fin (dimT - dimWZ) → ℂ, φT t = (M y, y)) ∧
            flagAct g⁻¹ (F_T t) ∈ flagOrbit (subvarietyMT S V U hU_open hU b₀ basis₀ Z) (F_T t₀) ∧
            (t ∈ B_T → g ∈ B_G)) ∧
        (∀ w ∈ openPolydisc m r, ψ w ∈ V_G ∧ ψ w ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ) ∧
        (∀ w ∈ openPolydisc m r, (∀ i : Fin m, (w i).im = 0) → IsRealGL (ψ w)) ∧
        (∀ W : Set (Fin m → ℂ), IsOpen W → W ⊆ openPolydisc m r →
          ∃ W_G : Set (Matrix.GeneralLinearGroup ι ℂ), IsOpen W_G ∧
            (∀ w ∈ W, ψ w ∈ W_G) ∧
            (W_G ∩ { g | g ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ ∧ IsRealGL g }) ⊆
              ψ '' W) ∧
        ContinuousOn f (openPolydisc m r) ∧
        (∀ (i : Fin m) (w : Fin m → ℂ), (∀ j ≠ i, ‖w j‖ < r) →
          AnalyticOnNhd ℂ (fun ζ : ℂ ↦ f (Function.update w i ζ)) (Metric.ball 0 r)) ∧
        (∃ w ∈ openPolydisc m r, f w ≠ 0) ∧
        (∀ w ∈ openPolydisc m r, ψ w ∈ B_G → f w = 0)
  /-- Borel–Rosenlicht rational density in `M_S(ℝ)^∘`: -/
  borel_rational_dense :
    ∀ W : Set (Matrix.GeneralLinearGroup ι ℂ), IsOpen W →
      (W ∩ { g | g ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ ∧ IsRealGL g }).Nonempty →
      ∃ g ∈ W, g ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ ∧ IsRationalGL g

attribute [instance] Cor6ImageSliceInputs.topTsm

/-- **the paper Corollary 6, Part 2 (`cor:typical-repair`, §7.2) — Proved on
graded-polarizable variations over smooth quasi-projective varieties:**
If at a smooth point of the period image, the special image germ of `Z` is a component of the
intersection with its Hodge subdomain of the expected codimension `c = d(S) - d(Z)`, then:
1. The pointwise and full Hodge loci are **Zariski dense** in `S` (proved directly by our
   transverse linear slice + isolated fiber + real-form identity theorem + rational conjugation +
   dominant open lift!),
2. The typical Hodge locus is **Zariski dense** in `S`, AND
3. There exists a strict special subvariety `W ⊂ S` satisfying `e(W) = e(S)` (by Theorem 5)! -/
theorem cor6_part2_image_intersection_component
    (P : PeriodMapPrintedInputs S V U hU_open hU b₀ basis₀)
    {SingLoc : Set S.carrier} (hSing_ne : SingLoc ≠ Set.univ)
    (hfinS : { Z : Set S.carrier | IsEOptimumOn S U P.dOf Set.univ Z }.Finite)
    (hfinSing : { Z : Set S.carrier | IsEOptimumOn S U P.dOf SingLoc Z }.Finite)
    (hCDK : pointwiseHodgeLocusOn S V U hU b₀ basis₀ ⊆
      fullHodgeLocusOn S V U hU_open hU b₀ basis₀)
    {Z : Set S.carrier} {dimT dimWZ : ℕ}
    (hZsp : IsStrictSpecialOn S V U hU_open hU b₀ basis₀ Z)
    (IS : Cor6ImageSliceInputs S V U hU_open hU b₀ basis₀ P Z dimT dimWZ) :
    let fullHL := fullHodgeLocusOn S V U hU_open hU b₀ basis₀
    let typHL := typicalHodgeLocusOn S V U hU_open hU b₀ basis₀
      (P.dOf Set.univ) (P.rOf Set.univ) P.dOf P.rOf (fun W ↦ W ⊆ SingLoc)
    IsZariskiDense S.carrier fullHL ∧
    IsZariskiDense S.carrier typHL ∧
    ∃ W : Set S.carrier,
      IsStrictSpecialOn S V U hU_open hU b₀ basis₀ W ∧
      baseDefect (P.dOf W) (natDim S W) = baseDefect (P.dOf Set.univ) d := by
  intro fullHL typHL
  have hPtDense : IsZariskiDense S.carrier (pointwiseHodgeLocusOn S V U hU b₀ basis₀) := by
    rw [isZariskiDense_iff]
    intro A hA_cl hA_ne
    -- Step 1 (`[Khe, Thm 3.29]`): Get the proper bad set `B_T ⊂ Tsm` complementary to the dense open in `p(S \ A)`:
    rcases IS.dominant_open_lift A hA_cl hA_ne with ⟨B_T, hBT_cl, hUT_not_sub, hLift⟩
    -- Step 2 (the paper — PROVED!): Build transverse `c`-dim linear slice `L_M` in `U_T` avoiding `B_T`!
    have hc_pos : 0 < dimT - dimWZ := Nat.sub_pos_of_lt IS.hdim_lt
    have hnot_sub : ¬ IS.φT.target ⊆ IS.φT.symm ⁻¹' B_T := by
      intro hsub
      apply hUT_not_sub
      intro t htUT
      have ht_src : t ∈ IS.φT.source := IS.hφT_source.symm ▸ htUT
      have hmem : IS.φT.symm (IS.φT t) ∈ B_T := hsub (IS.φT.map_source ht_src)
      rwa [IS.φT.left_inv ht_src] at hmem
    have hopen_diff : IsOpen (IS.φT.target ∩ (IS.φT.symm ⁻¹' B_T)ᶜ) :=
      IS.φT.continuousOn_invFun.isOpen_inter_preimage IS.φT.open_target hBT_cl.isOpen_compl
    let B_cl : Set ((Fin dimWZ → ℂ) × (Fin (dimT - dimWZ) → ℂ)) :=
      (IS.φT.target ∩ (IS.φT.symm ⁻¹' B_T)ᶜ)ᶜ
    have hnot_sub' : ¬ IS.φT.target ⊆ B_cl := by
      intro hsub; apply hnot_sub; intro w hw; by_contra hwB; exact hsub hw ⟨hw, hwB⟩
    rcases exists_transverse_linear_slice_avoiding hc_pos IS.φT.open_target hopen_diff.isClosed_compl
        hnot_sub' with ⟨M, hM_trans, y₀, hy₀_tgt, hy₀_notB⟩
    have hy₀_avoid : IS.φT.symm (M y₀, y₀) ∉ B_T := fun hmem ↦ hy₀_notB fun hc ↦ hc.2 hmem
    -- Step 3 (the paper — PROVED!): Deduce isolated fiber `{(t₀, 1)}` of the slice incidence!
    have hisol : ∀ t ∈ IS.UT, (∃ y : Fin (dimT - dimWZ) → ℂ, IS.φT t = (M y, y)) →
        IS.F_T t ∈ flagOrbit (subvarietyMT S V U hU_open hU b₀ basis₀ Z) (IS.F_T IS.t₀) →
        t = IS.t₀ := by
      intro t htUT ⟨y, hy⟩ hOrb
      have hy0 : (IS.φT t).2 = 0 := (IS.local_image_orbit_germ t htUT).mp hOrb
      rw [hy] at hy0
      have hzero : (M y, y) = 0 := hM_trans y hy0
      have hφ_eq : IS.φT t = IS.φT IS.t₀ := by rw [hy, hzero, IS.hφT_t₀]
      exact IS.φT.injOn (IS.hφT_source.symm ▸ htUT) (IS.hφT_source.symm ▸ IS.ht₀_mem) hφ_eq
    -- Step 4 (Grauert–Remmert + PROVED real-form identity theorem + Borel–Rosenlicht):
    rcases IS.grauert_remmert_image_slice M B_T IS.hExpectedCodim hisol ⟨y₀, hy₀_tgt, hy₀_avoid⟩
        hBT_cl with
      ⟨V_G, B_G, m, r, hr, ψ, f, hSurj, hψ_in, hψ_real, hψ_open, hf_cont, hf_ana, hf_ne, hf_van⟩
    rcases exists_real_open_avoiding_holomorphic_zero_locus hr hf_cont hf_ana hf_ne with
      ⟨W, hW_open, hW_sub, ⟨x₀, hx₀W, hx₀R⟩, hW_nz⟩
    rcases hψ_open W hW_open hW_sub with ⟨W_G, hWG_open, hWG_mem, hWG_sub⟩
    have hWG_ne : (W_G ∩ { g | g ∈ subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ ∧ IsRealGL g }).Nonempty :=
      ⟨ψ x₀, hWG_mem x₀ hx₀W, (hψ_in x₀ (hW_sub hx₀W)).2, hψ_real x₀ (hW_sub hx₀W) hx₀R⟩
    rcases IS.borel_rational_dense W_G hWG_open hWG_ne with ⟨g, hgWG, hgG, hgQ⟩
    rcases hWG_sub ⟨hgWG, hgG, isRealGL_of_isRationalGL hgQ⟩ with ⟨w, hwW, rfl⟩
    have hg_notBG : ψ w ∉ B_G := fun hBG ↦ hW_nz w hwW (hf_van w (hW_sub hwW) hBG)
    -- Step 5 (the paper): Lift solution `t ∈ U_T \ B_T` to `s ∈ (S \ A) ∩ U` and prove `M_s ≤ g H g⁻¹ < M_S`!
    rcases hSurj (ψ w) (hψ_in w (hW_sub hwW)).1 hgG with ⟨t, htUT, _, htOrb, htAvoid⟩
    have ht_notBT : t ∉ B_T := fun htB ↦ hg_notBG (htAvoid htB)
    rcases hLift t htUT ht_notBT (ψ w) hgG hgQ htOrb with ⟨s, hsNotA, hsFixes⟩
    have hMs_le : V.markedFiberMT U hU b₀ basis₀ s ≤
        conjSubgroup (ψ w) (subvarietyMT S V U hU_open hU b₀ basis₀ Z) :=
      mt_le_conjSubgroup_of_translated_tensors IS.detectingTensors IS.detect_H hsFixes
    have hconj_lt : conjSubgroup (ψ w) (subvarietyMT S V U hU_open hU b₀ basis₀ Z) <
        subvarietyMT S V U hU_open hU b₀ basis₀ Set.univ :=
      conjSubgroup_lt_of_lt hgG (hZsp.mt_lt_ambient S)
    refine ⟨s.1, ⟨s.2, ?_⟩, hsNotA⟩
    simpa [GradedPolarizableIVMHS.IsHodgeLocusPoint, subvarietyMT] using lt_of_le_of_lt hMs_le hconj_lt
  have hFullDense : IsZariskiDense S.carrier fullHL := by
    rw [isZariskiDense_iff] at hPtDense ⊢
    intro A hA_cl hA_ne
    rcases hPtDense A hA_cl hA_ne with ⟨s, hsPt, hsNot⟩
    exact ⟨s, hCDK hsPt, hsNot⟩
  exact ⟨hFullDense,
    thm5_full_to_typical S V U hU_open hU b₀ basis₀ P hSing_ne hfinS hfinSing hFullDense,
    thm5_full_to_exists_eq_defect S V U hU_open hU b₀ basis₀ P hfinS hFullDense⟩

end Corollary6RepairedSufficientConditions

end MixedHodgeZP
