-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import MixedHodgeZP.Defs.HodgeCore
public import MixedHodgeZP.Proofs.FiberPowerCore

/-!
# Proofs for Sections 3, 4, and 5.2: Adjoint Lifting, Generator Realization,
and General Admissible VMHS Finiteness
-/

@[expose] public section

namespace MixedHodgeZP.Proofs

/-! ## Section 3.1: Finite Orbit from Adjoint Finite Orbit and Lemma 3.1 -/

theorem sec_3_1_finite_orbit_lift_proof (D : FiniteOrbitLiftData) :
    Finite (D.Γ →* D.Z) ∧ (Set.range D.transported).Finite := by
  have hInj : Function.Injective (fun (f : D.Γ →* D.Z) (g : D.gens) => f g.1) := by
    intro f₁ f₂ heq
    ext x
    have hx : x ∈ Subgroup.closure (D.gens : Set D.Γ) := by
      rw [D.gens_closure]
      trivial
    refine Subgroup.closure_induction (p := fun y _ => f₁ y = f₂ y) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact congrFun heq ⟨y, hy⟩
    · simp
    · intro y₁ y₂ _ _ h₁ h₂
      simp [h₁, h₂]
    · intro y _ hy
      simp [hy]
  have hFinHom : Finite (D.Γ →* D.Z) := Finite.of_injective _ hInj
  refine ⟨hFinHom, ?_⟩
  by_cases hNonempty : Nonempty D.Param
  · classical
    rcases hNonempty with ⟨p₀⟩
    have : Finite (D.AdjOrbit × D.OutClass × (D.Γ →* D.Z)) := inferInstance
    let decode : D.AdjOrbit × D.OutClass × (D.Γ →* D.Z) → D.RepClass := fun c =>
      if h : ∃ p : D.Param, D.classify p = c then D.transported (Classical.choose h)
      else D.transported p₀
    have hSub : Set.range D.transported ⊆ Set.range decode := by
      rintro r ⟨p, rfl⟩
      refine ⟨D.classify p, ?_⟩
      have hex : ∃ p' : D.Param, D.classify p' = D.classify p := ⟨p, rfl⟩
      simp only [decode, hex, ↓reduceDIte]
      exact D.classify_determines (Classical.choose hex) p (Classical.choose_spec hex)
    exact (Set.finite_range decode).subset hSub
  · have hEmpty : Set.range D.transported = ∅ := by
      ext r
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p
      exact (hNonempty ⟨p⟩).elim
    rw [hEmpty]
    exact Set.finite_empty

theorem lemma_3_1_spread_proof (I : PureSpreadInputs) (V : I.PureVar) :
    I.ExtendsOverK V :=
  I.ek_landesman_extend V (sec_3_1_finite_orbit_lift_proof (I.orbitData V)).2

/-! ## Section 3.2: Punctual Purity, Centralizer Cancellation, and Proposition 3.2 -/

theorem sec_3_2_punctual_purity_power_proof (z : ℂ) (N : ℕ) (hN : 1 ≤ N)
    (hpow : Complex.normSq (z ^ N) = 1) :
    Complex.normSq z = 1 := by
  have hEq : (Complex.normSq z) ^ N = 1 := by
    rw [← map_pow]
    exact hpow
  have hNonneg : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  have hNpos : 0 < N := hN
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow_lt : (Complex.normSq z) ^ N < 1 ^ N :=
      pow_lt_pow_left₀ hlt hNonneg (Nat.ne_of_gt hNpos)
    rw [one_pow] at hpow_lt
    linarith
  · have hpow_gt : (1 : ℝ) ^ N < (Complex.normSq z) ^ N :=
      pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hNpos)
    rw [one_pow] at hpow_gt
    linarith

theorem sec_3_2_centralizer_cancellation_proof {R : Type*} [Monoid R]
    (lx ly A : R) (ν : Rˣ) (hcomm : (ν : R) * A = A * (ν : R)) :
    (lx * (ν : R)) * A * ((↑ν⁻¹ : R) * ly) = lx * A * ly := by
  calc (lx * (ν : R)) * A * ((↑ν⁻¹ : R) * ly)
      = lx * ((ν : R) * A) * ((↑ν⁻¹ : R) * ly) := by simp [mul_assoc]
    _ = lx * (A * (ν : R)) * ((↑ν⁻¹ : R) * ly) := by rw [hcomm]
    _ = lx * A * (((ν : R) * (↑ν⁻¹ : R)) * ly) := by simp [mul_assoc]
    _ = lx * A * ly := by simp

theorem proposition_3_2_anchor_proof (I : MatchedAnchorInputs) (V : I.PureVar) :
    I.IsAnchorQuotient V :=
  I.eval_surjection V (I.build_matched_anchor V (lemma_3_1_spread_proof I.toPureSpreadInputs V))

/-! ## Section 4: Lemma 4.1 and Proposition 4.2 (Strong Induction on Weight Length) -/

theorem lemma_4_1_generators_proof (I : MixedRealizationInputs) :
    (∀ gs : List I.Gen, I.FromPathGeometric gs) ∧
    (∀ g₁ g₂ : I.Gen, I.relDim (I.tensorGen g₁ g₂) = I.relDim g₁ + I.relDim g₂) := by
  refine ⟨fun gs => I.oai_prop_10_1 gs (I.spread_over_k gs), fun g₁ g₂ => ?_⟩
  rw [← I.cohomDeg_eq_relDim, I.kunneth_top_deg, I.cohomDeg_eq_relDim, I.cohomDeg_eq_relDim]

theorem proposition_4_2_realize_proof (I : MixedRealizationInputs) (V : I.VMHS) :
    I.IsSubquotOfGenConst V := by
  suffices h : ∀ n : ℕ, ∀ W : I.VMHS, I.weightLen W ≤ n → I.IsSubquotOfGenConst W by
    exact h (I.weightLen V) V le_rfl
  intro n
  induction n with
  | zero =>
    intro W hW
    exact I.pure_realize W (by omega)
  | succ k ih =>
    intro W hW
    by_cases hPure : I.weightLen W ≤ 1
    · exact I.pure_realize W hPure
    · have hGe2 : 2 ≤ I.weightLen W := by omega
      rcases I.splitTopWeight W hGe2 with ⟨A, B, D, E, hAlen, hBlen, hD, hE, hWstep⟩
      have hA : I.IsSubquotOfGenConst A := ih A (by omega)
      have hB : I.IsSubquotOfGenConst B := I.pure_realize B hBlen
      exact hWstep (hE (hD hA hB)) hB

/-! ## Section 5.2: Theorem 5.2 (Noetherian Stratification Induction & Degree Bound) -/

theorem theorem_5_2_all_finiteness_and_degree_bound_proof (G : GeneralVMHSData) :
    (∀ X : G.B.Input, (G.V.EOptima X).Finite) ∧
    (∃ F : ℕ → ℕ, ∀ (D : ℕ) (X : G.B.Input), G.inputDeg X ≤ D →
      ∃ hfin : (G.V.EOptima X).Finite,
        ∑ Z ∈ hfin.toFinset, G.B.deg Z ≤ F D) := by
  have hStratumFin : ∀ (d : ℕ) (Y : G.Stratum) (X : G.B.Input),
      G.dimStratum Y ≤ d →
      { Z : G.B.Subvar | G.V.IsEOptimum X Z ∧ G.inStratum Y X Z }.Finite := by
    intro d
    induction d with
    | zero =>
      intro Y X hYdim
      rcases G.stratum_decomp Y X with ⟨openOpts, compStrata, hOpenFin, hCompLt, hCov⟩
      have hSub : { Z | G.V.IsEOptimum X Z ∧ G.inStratum Y X Z } ⊆ openOpts := by
        rintro Z ⟨hOpt, hInY⟩
        rcases hCov Z hOpt hInY with hInOpen | ⟨Y', hY'mem, _⟩
        · exact hInOpen
        · have hlt := hCompLt Y' hY'mem
          omega
      exact hOpenFin.subset hSub
    | succ k ih =>
      intro Y X hYdim
      rcases G.stratum_decomp Y X with ⟨openOpts, compStrata, hOpenFin, hCompLt, hCov⟩
      have hSub : { Z | G.V.IsEOptimum X Z ∧ G.inStratum Y X Z } ⊆
          openOpts ∪ ⋃ Y' ∈ compStrata,
            { Z | G.V.IsEOptimum X Z ∧ G.inStratum Y' X Z } := by
        rintro Z ⟨hOpt, hInY⟩
        rcases hCov Z hOpt hInY with hInOpen | ⟨Y', hY'mem, hInY'⟩
        · exact Or.inl hInOpen
        · exact Or.inr (Set.mem_biUnion hY'mem ⟨hOpt, hInY'⟩)
      have hUnionFin : (⋃ Y' ∈ compStrata,
          { Z | G.V.IsEOptimum X Z ∧ G.inStratum Y' X Z }).Finite := by
        refine compStrata.finite_toSet.biUnion fun Y' hY'mem => ?_
        have hlt := hCompLt Y' hY'mem
        exact ih Y' X (by omega)
      exact (hOpenFin.union hUnionFin).subset hSub
  have hAllFin : ∀ X : G.B.Input, (G.V.EOptima X).Finite := by
    intro X
    have hTop := hStratumFin G.B.ambientDim G.topStratum X (le_of_eq G.dim_topStratum)
    refine hTop.subset ?_
    intro Z hZ
    exact ⟨hZ, G.opt_in_topStratum X Z hZ⟩
  refine ⟨hAllFin, ⟨G.incidenceDegBound, fun D X hD => ?_⟩⟩
  let pair := G.incidenceFiberPower D X hD hAllFin
  let fp := pair.1
  let emb := pair.2.1
  have hdeg := pair.2.2.1
  have htgt := pair.2.2.2
  rcases (sec_2_3_fiber_power_common_section_proof fp).2 with ⟨hfinT, hdegT⟩
  have hfin : (G.V.EOptima X).Finite := hAllFin X
  refine ⟨hfin, ?_⟩
  have hSumEq : ∑ Z ∈ hfin.toFinset, G.B.deg Z =
      ∑ W ∈ hfin.toFinset.map emb, fp.degV W := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun Z _ => (hdeg Z).symm
  have hSubFin : hfin.toFinset.map emb ⊆ hfinT.toFinset := by
    intro W hW
    rcases Finset.mem_map.mp hW with ⟨Z, hZ, rfl⟩
    exact hfinT.mem_toFinset.mpr (htgt Z (hfin.mem_toFinset.mp hZ))
  calc ∑ Z ∈ hfin.toFinset, G.B.deg Z
      = ∑ W ∈ hfin.toFinset.map emb, fp.degV W := hSumEq
    _ ≤ ∑ W ∈ hfinT.toFinset, fp.degV W := Finset.sum_le_sum_of_subset hSubFin
    _ ≤ ∑ T ∈ fp.optList, fp.degM T := hdegT
    _ ≤ G.incidenceDegBound D := G.incidenceDegBound_spec D X hD hAllFin

end MixedHodgeZP.Proofs
