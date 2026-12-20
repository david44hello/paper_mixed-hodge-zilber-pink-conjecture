-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Tactic.Linarith
public import MixedHodgeZP.Defs.HodgeCore

/-!
# Proofs for Section 6: From Optima to the Atypical Hodge Locus
-/

@[expose] public section

namespace MixedHodgeZP.Proofs

/-! ## Lemma 6.1: Every `δ`-Optimum is an `e`-Optimum -/

theorem lemma_6_1_period_optimum_proof {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (X : B.Input) (Z : B.Subvar)
    (hZ : P.IsDeltaOptimum X Z) :
    V.IsEOptimum X Z := by
  refine ⟨hZ.1, fun U hUX hlt => ?_⟩
  rcases P.period_fiber_component hZ.1 hUX hlt with ⟨W, hWX, hZW, _, hrW, hdW, hFiber⟩
  have hWeq : W = Z := by
    by_contra hne
    have hltW : B.strictLt Z W := ⟨hZW, fun h => hne h.symm⟩
    have hDeltaLt : P.delta Z < P.delta W := hZ.2 W hWX hltW
    have hDeltaEq : P.delta W = P.delta Z := by
      dsimp [PeriodMapSystem.delta]
      rw [hdW, hrW]
    linarith
  have hDimIneq : (B.dim U : ℤ) - (P.r U : ℤ) ≤ (B.dim Z : ℤ) - (P.r Z : ℤ) :=
    hFiber hWeq
  have hDeltaLtU : P.delta Z < P.delta U := hZ.2 U hUX hlt
  dsimp [DefectSystem.e, PeriodMapSystem.delta] at hDeltaLtU ⊢
  linarith

/-! ## Lemma 6.2: Local Codimension Inequality for Strict Special Subvarieties -/

theorem lemma_6_2_local_codimension_proof {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (Z U : B.Subvar)
    (hZ : P.IsStrictSpecial Z) (hZU : B.le Z U) :
    P.flagOrbitGerm Z = P.subvarGerm Z ∧
    (B.dim U : ℤ) - (B.dim Z : ℤ) ≤ (V.d U : ℤ) - (V.d Z : ℤ) ∧
    V.e Z ≤ V.e U := by
  have hGerm : P.flagOrbitGerm Z = P.subvarGerm Z :=
    P.germLe_antisymm (P.orbitGerm_le_subvar hZ) (P.subvar_le_orbitGerm Z)
  have hCodim : (P.orbitCodim Z U : ℤ) = (V.d U : ℤ) - (V.d Z : ℤ) := P.orbitCodim_eq hZU
  have hDim : B.dim U ≤ B.dim Z + P.orbitCodim Z U := P.analytic_branch_dim_bound hZU hGerm
  have hIneq : (B.dim U : ℤ) - (B.dim Z : ℤ) ≤ (V.d U : ℤ) - (V.d Z : ℤ) := by omega
  refine ⟨hGerm, hIneq, ?_⟩
  dsimp [DefectSystem.e]
  linarith

/-! ## Theorem 6.3(a): Finiteness of Maximal Numerically Atypical Special Subvarieties -/

private lemma exists_max_num_atypical_extending {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) :
    ∀ k : ℕ, ∀ Z : B.Subvar, P.IsNumericallyAtypical Z → B.ambientDim - B.dim Z ≤ k →
      ∃ W, P.IsMaxNumericallyAtypical W ∧ B.le Z W := by
  intro k
  induction k with
  | zero =>
    intro Z hZ hk
    have hdimZ : B.dim Z = B.ambientDim := by
      have hle := B.dim_le_ambient Z
      omega
    refine ⟨Z, ⟨hZ, fun U _ hlt => ?_⟩, B.le_refl Z⟩
    have hltDim := B.dim_lt_of_strict hlt.1 hlt.2
    have hleU := B.dim_le_ambient U
    omega
  | succ k ih =>
    intro Z hZ hk
    by_cases hMax : P.IsMaxNumericallyAtypical Z
    · exact ⟨Z, hMax, B.le_refl Z⟩
    · have hNot : ¬ ∀ U, P.IsNumericallyAtypical U → ¬ B.strictLt Z U := by
        intro hall
        exact hMax ⟨hZ, fun U hU hlt => hall U hU hlt⟩
      push Not at hNot
      rcases hNot with ⟨U, hU, hlt⟩
      have hltDim := B.dim_lt_of_strict hlt.1 hlt.2
      have hleU := B.dim_le_ambient U
      rcases ih U hU (by omega) with ⟨W, hW, hUW⟩
      exact ⟨W, hW, B.le_trans hlt.1 hUW⟩

/-- Maximizing dimension among subvarieties containing `Z` with `δ ≤ δ(Z)` yields a
strict special `δ`-optimum. -/
private lemma exists_deltaOpt_extending {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) :
    ∀ k : ℕ, ∀ Z : B.Subvar, P.delta Z < P.delta B.topSubvar → B.ambientDim - B.dim Z ≤ k →
      ∃ W, P.IsDeltaOptimum B.topInput W ∧ P.IsNumericallyAtypical W ∧ B.le Z W := by
  intro k
  induction k with
  | zero =>
    intro Z hDelta hk
    have hdimZ : B.dim Z = B.ambientDim := by
      have hle := B.dim_le_ambient Z
      omega
    have hNeTop : Z ≠ B.topSubvar := fun h => by rw [h] at hDelta; exact lt_irrefl _ hDelta
    have hltTop := B.dim_lt_of_strict (B.le_top Z) hNeTop
    rw [B.dim_top] at hltTop
    omega
  | succ k ih =>
    intro Z hDelta hk
    by_cases hOpt : P.IsDeltaOptimum B.topInput Z
    · have hNeTop : Z ≠ B.topSubvar := fun h => by rw [h] at hDelta; exact lt_irrefl _ hDelta
      have hSpec : P.IsStrictSpecial Z := by
        by_contra hNotSpec
        rcases P.not_strictSpecial_imp hNeTop hNotSpec with ⟨U, hlt, hdEq⟩
        have hDeltaLt : P.delta Z < P.delta U := hOpt.2 U (B.inInput_top U) hlt
        have hrLe : P.r Z ≤ P.r U := P.r_mono hlt.1
        dsimp [PeriodMapSystem.delta] at hDeltaLt
        omega
      exact ⟨Z, hOpt, ⟨hSpec, hDelta⟩, B.le_refl Z⟩
    · have hNot : ¬ ∀ U, B.inInput B.topInput U → B.strictLt Z U → P.delta Z < P.delta U := by
        intro hall
        exact hOpt ⟨B.inInput_top Z, hall⟩
      push Not at hNot
      rcases hNot with ⟨U, _, hlt, hleDelta⟩
      have hltDim := B.dim_lt_of_strict hlt.1 hlt.2
      have hleU := B.dim_le_ambient U
      rcases ih U (lt_of_le_of_lt hleDelta hDelta) (by omega) with ⟨W, hWopt, hWAtyp, hUW⟩
      exact ⟨W, hWopt, hWAtyp, B.le_trans hlt.1 hUW⟩

theorem theorem_6_3_finite_max_numerically_atypical_proof {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (hfin : (V.EOptima B.topInput).Finite) :
    { Z | P.IsMaxNumericallyAtypical Z }.Finite ∧
    (∀ Z, P.IsNumericallyAtypical Z →
      ∃ W, P.IsMaxNumericallyAtypical W ∧ B.le Z W) := by
  have hSub : { Z | P.IsMaxNumericallyAtypical Z } ⊆ V.EOptima B.topInput := by
    intro Z hMax
    rcases exists_deltaOpt_extending P (B.ambientDim - B.dim Z) Z hMax.1.2 le_rfl with
      ⟨W, hWopt, hWAtyp, hZW⟩
    have hEq : Z = W := by
      by_contra hne
      exact hMax.2 W hWAtyp ⟨hZW, hne⟩
    rw [hEq]
    exact lemma_6_1_period_optimum_proof P B.topInput W hWopt
  exact ⟨hfin.subset hSub, fun Z hZ =>
    exists_max_num_atypical_extending P (B.ambientDim - B.dim Z) Z hZ le_rfl⟩

/-! ## Theorem 6.3(b): Finiteness of Maximal Strict Special Subvarieties in a Closed Subset -/

private lemma exists_max_special_in_closed_extending {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (A : P.ProperClosed) :
    ∀ k : ℕ, ∀ Z : B.Subvar,
      P.IsStrictSpecial Z → B.inInput (P.closedInput A) Z → B.ambientDim - B.dim Z ≤ k →
      ∃ W, P.IsMaxStrictSpecialIn A W ∧ B.le Z W := by
  intro k
  induction k with
  | zero =>
    intro Z hSp hInA hk
    have hdimZ : B.dim Z = B.ambientDim := by
      have hle := B.dim_le_ambient Z
      omega
    refine ⟨Z, ⟨hSp, hInA, fun U _ _ hlt => ?_⟩, B.le_refl Z⟩
    have hltDim := B.dim_lt_of_strict hlt.1 hlt.2
    have hleU := B.dim_le_ambient U
    omega
  | succ k ih =>
    intro Z hSp hInA hk
    by_cases hMax : P.IsMaxStrictSpecialIn A Z
    · exact ⟨Z, hMax, B.le_refl Z⟩
    · have hNot : ¬ ∀ U, P.IsStrictSpecial U → B.inInput (P.closedInput A) U →
          ¬ B.strictLt Z U := by
        intro hall
        exact hMax ⟨hSp, hInA, fun U h1 h2 h3 => hall U h1 h2 h3⟩
      push Not at hNot
      rcases hNot with ⟨U, hUsp, hUinA, hlt⟩
      have hltDim := B.dim_lt_of_strict hlt.1 hlt.2
      have hleU := B.dim_le_ambient U
      rcases ih U hUsp hUinA (by omega) with ⟨W, hW, hUW⟩
      exact ⟨W, hW, B.le_trans hlt.1 hUW⟩

theorem theorem_6_3_finite_max_special_in_closed_proof {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (A : P.ProperClosed)
    (hfinA : (V.EOptima (P.closedInput A)).Finite) :
    { Z | P.IsMaxStrictSpecialIn A Z }.Finite ∧
    (∀ Z, P.IsStrictSpecial Z → B.inInput (P.closedInput A) Z →
      ∃ W, P.IsMaxStrictSpecialIn A W ∧ B.le Z W) := by
  have hSub : { Z | P.IsMaxStrictSpecialIn A Z } ⊆ V.EOptima (P.closedInput A) := by
    intro Z hMax
    refine ⟨hMax.2.1, fun Y hYinA hltZY => ?_⟩
    have hYNotSpec : ¬ P.IsStrictSpecial Y := fun hYsp => hMax.2.2 Y hYsp hYinA hltZY
    have hYNeTop : Y ≠ B.topSubvar := P.closedInput_ne_top A Y hYinA
    rcases P.not_strictSpecial_imp hYNeTop hYNotSpec with ⟨U, hltYU, hdEq⟩
    have hZU : B.le Z U := B.le_trans hltZY.1 hltYU.1
    have heZU : V.e Z ≤ V.e U := (lemma_6_2_local_codimension_proof P Z U hMax.1 hZU).2.2
    have hDimLt : B.dim Y < B.dim U := B.dim_lt_of_strict hltYU.1 hltYU.2
    have heUY : V.e U < V.e Y := by
      dsimp [DefectSystem.e]
      rw [hdEq]
      omega
    linarith
  exact ⟨hfinA.subset hSub, fun Z hSp hInA =>
    exists_max_special_in_closed_extending P A (B.ambientDim - B.dim Z) Z hSp hInA le_rfl⟩

/-! ## Theorem 6.3(c): The Atypical Locus is a Finite Union of Proper Special Subvarieties -/

theorem theorem_6_3_atypical_locus_finite_union_proof {B : SubvarietySpace} {V : DefectSystem B}
    (P : PeriodMapSystem B V) (SingLoc : P.ProperClosed)
    (hfinTop : (V.EOptima B.topInput).Finite)
    (hfinSing : (V.EOptima (P.closedInput SingLoc)).Finite) :
    ∃ F : Finset B.Subvar,
      (∀ W ∈ F, P.IsAtypical SingLoc W) ∧
      (∀ Z, P.IsAtypical SingLoc Z → ∃ W ∈ F, B.le Z W) := by
  classical
  rcases theorem_6_3_finite_max_numerically_atypical_proof P hfinTop with ⟨hFinNum, hCovNum⟩
  rcases theorem_6_3_finite_max_special_in_closed_proof P SingLoc hfinSing with ⟨hFinSing, hCovSing⟩
  refine ⟨hFinNum.toFinset ∪ hFinSing.toFinset, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_union.mp hW with hW1 | hW2
    · have hMax := hFinNum.mem_toFinset.mp hW1
      exact ⟨hMax.1.1, Or.inl hMax.1.2⟩
    · have hMax := hFinSing.mem_toFinset.mp hW2
      exact ⟨hMax.1, Or.inr hMax.2.1⟩
  · intro Z ⟨hZsp, hAtyp⟩
    rcases hAtyp with hNum | hInSing
    · rcases hCovNum Z ⟨hZsp, hNum⟩ with ⟨W, hWmax, hZW⟩
      exact ⟨W, Finset.mem_union_left _ (hFinNum.mem_toFinset.mpr hWmax), hZW⟩
    · rcases hCovSing Z hZsp hInSing with ⟨W, hWmax, hZW⟩
      exact ⟨W, Finset.mem_union_right _ (hFinSing.mem_toFinset.mpr hWmax), hZW⟩

end MixedHodgeZP.Proofs
