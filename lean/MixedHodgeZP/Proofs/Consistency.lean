-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.Linarith
public import MixedHodgeZP.Defs.HodgeCore
public import MixedHodgeZP.Defs.DensityDefs
public import MixedHodgeZP.Defs.CycleDefs

/-!
# Consistency Witnesses (Unconditional Non-Vacuity Models)

Constructs concrete inhabited models for all 14 major hypothesis structures across
Sections 1.2--8 so that none of the conditional theorems are vacuously true.
-/

@[expose] public section

namespace MixedHodgeZP.Proofs

/-- Concrete one-point subvariety space. -/
def trivialSubvarietySpace : SubvarietySpace where
  Subvar := Unit
  Input := Unit
  ambientDim := 0
  topSubvar := ()
  topInput := ()
  le := fun _ _ => True
  dim := fun _ => 0
  deg := fun _ => 1
  inInput := fun _ _ => True
  le_refl := fun _ => trivial
  le_trans := fun _ _ => trivial
  le_antisymm := fun _ _ => Subsingleton.elim _ _
  le_top := fun _ => trivial
  dim_top := rfl
  dim_lt_of_strict := fun _ hne => (hne (Subsingleton.elim _ _)).elim
  dim_le_ambient := fun _ => le_rfl
  one_le_deg := fun _ => le_rfl
  inInput_top := fun _ => trivial

def trivialDefectSystem : DefectSystem trivialSubvarietySpace where
  d := fun _ => 0
  d_mono := fun _ => le_rfl

def trivialFiberPower : FiberPowerCoreData where
  SubV := Unit
  OptM := Unit
  optList := {()}
  m := 1
  t := 0
  slack := 0
  hm := Nat.zero_lt_one
  dimV := fun _ => 0
  degV := fun _ => 1
  one_le_degV := fun _ => le_rfl
  degM := fun _ => 1
  dim0 := fun _ => 0
  dim0_le_t := fun _ _ => le_rfl
  captured := fun _ _ _ _ => True
  capture_deg_bound := fun _ _ _ _ L _ => by
    have hcard : L.card ≤ 1 := by
      calc L.card ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ L
        _ = 1 := rfl
    simpa using hcard
  isTarget := fun _ => True
  enlarge_of_uncaptured := fun _ _ _ _ hUncap =>
    (hUncap 0 () (Finset.mem_singleton_self ()) trivial).elim

/-- Concrete countably-many-points space `Option ℕ` (`none` is the ambient `n`-dimensional base
with `n ≥ 1`, and `some k` are `0`-dimensional points), with constant `d = dTop`.
Its `e`-optima consist solely of `{none}` (finite!) while every finite closed subset `A : Finset ℕ`
misses infinitely many points `x ∉ A`. -/
def natPtSpace (n : ℕ) (hn : 1 ≤ n) : SubvarietySpace where
  Subvar := Option ℕ
  Input := Unit
  ambientDim := n
  topSubvar := none
  topInput := ()
  le := fun a b => a = b ∨ b = none
  dim := fun z => match z with | none => n | some _ => 0
  deg := fun _ => 1
  inInput := fun _ _ => True
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    intro a b c hab hbc
    rcases hbc with rfl | rfl
    · exact hab
    · exact Or.inr rfl
  le_antisymm := by
    intro a b hab hba
    rcases hab with rfl | rfl
    · rfl
    · rcases hba with rfl | rfl <;> rfl
  le_top := fun _ => Or.inr rfl
  dim_top := rfl
  dim_lt_of_strict := by
    intro a b hab hne
    rcases hab with rfl | rfl
    · exact (hne rfl).elim
    · cases a with
      | none => exact (hne rfl).elim
      | some _ => exact Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  dim_le_ambient := by
    intro z
    cases z with
    | none => exact le_rfl
    | some _ => exact Nat.zero_le n
  one_le_deg := fun _ => le_rfl
  inInput_top := fun _ => trivial

def natPtDefect (n dTop : ℕ) (hn : 1 ≤ n) : DefectSystem (natPtSpace n hn) where
  d := fun _ => dTop
  d_mono := fun _ => le_rfl

lemma natPtDefect_eOptima_finite (n dTop : ℕ) (hn : 1 ≤ n) :
    ((natPtDefect n dTop hn).EOptima (natPtSpace n hn).topInput).Finite := by
  refine (Set.finite_singleton (none : Option ℕ)).subset ?_
  intro z hz
  cases z with
  | none => rfl
  | some k =>
    exfalso
    have hlt := hz.2 none trivial ⟨Or.inr rfl, by intro h; cases h⟩
    dsimp [DefectSystem.e, natPtDefect, natPtSpace] at hlt
    omega

def natPtPoints (n dTop : ℕ) (hn : 1 ≤ n) :
    PointDefectSpace (natPtSpace n hn) (natPtDefect n dTop hn) where
  Point := ℕ
  ptSubvar := fun k => some k
  dim_pt := fun _ => rfl
  memSubvar := fun k z => z = some k ∨ z = none
  memSubvar_of_le := by
    intro k z hle
    rcases hle with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  ProperClosed := Finset ℕ
  memClosed := fun k A => k ∈ A
  finite_proper_in_closed := fun F hF => by
    classical
    let A : Finset ℕ := F.biUnion fun z => match z with | none => ∅ | some k => {k}
    refine ⟨A, fun z hz k hk => ?_⟩
    have hne : z ≠ none := hF z hz
    rcases hk with rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨some k, hz, Finset.mem_singleton_self k⟩
    · exact (hne rfl).elim

/-- Concrete blowup subvariety space `{S, W', E}` with exact partial order `W' ≤ S`, `E ≤ S`. -/
def blowupLe : BlowupSubvar → BlowupSubvar → Prop
  | .S,  .S  => True
  | .W', .W' => True
  | .W', .S  => True
  | .E,  .E  => True
  | .E,  .S  => True
  | _,   _   => False

def blowupSubvarietySpace : SubvarietySpace where
  Subvar := BlowupSubvar
  Input := Bool
  ambientDim := 2
  topSubvar := .S
  topInput := true
  le := blowupLe
  dim := blowupDim
  deg := fun _ => 1
  inInput := fun b _ => b = true
  le_refl := by intro Z; cases Z <;> trivial
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [blowupLe]
  le_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [blowupLe]
  le_top := by intro Z; cases Z <;> trivial
  dim_top := rfl
  dim_lt_of_strict := by
    intro a b hab hne
    cases a <;> cases b <;> simp_all [blowupLe, blowupDim]
  dim_le_ambient := by intro Z; cases Z <;> decide
  one_le_deg := fun _ => le_rfl
  inInput_top := fun _ => rfl

def blowupDefectSystem : DefectSystem blowupSubvarietySpace where
  d := blowupOrbitDim
  d_mono := by
    intro a b hab
    cases a <;> cases b <;> simp_all [blowupSubvarietySpace, blowupLe, blowupOrbitDim]

def blowupPeriodMap : PeriodMapSystem blowupSubvarietySpace blowupDefectSystem where
  r := blowupImageDim
  r_mono := by
    intro a b hab
    cases a <;> cases b <;> simp_all [blowupSubvarietySpace, blowupLe, blowupImageDim]
  r_le_dim := by intro Z; cases Z <;> decide
  IsStrictSpecial := fun Z => Z = .W' ∨ Z = .E
  strictSpecial_ne_top := by
    intro Z hZ
    rcases hZ with rfl | rfl <;> (intro h; cases h)
  not_strictSpecial_imp := by
    intro Y hY hNot
    cases Y with
    | S => exact (hY rfl).elim
    | W' => exact (hNot (Or.inl rfl)).elim
    | E => exact (hNot (Or.inr rfl)).elim
  period_fiber_component := by
    intro X Z U hZX _ ⟨hle, hne⟩
    refine ⟨Z, hZX, ?_, hle, rfl, rfl, ?_⟩
    · cases Z <;> trivial
    · intro _
      cases Z <;> cases U <;>
        simp_all [blowupSubvarietySpace, blowupLe, blowupDim, blowupImageDim]
  Germ := BlowupSubvar
  germLe := blowupLe
  germLe_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [blowupLe]
  subvarGerm := id
  flagOrbitGerm := id
  subvar_le_orbitGerm := by intro Z; cases Z <;> trivial
  orbitGerm_le_subvar := by intro Z _; cases Z <;> trivial
  orbitCodim := fun Z U => blowupOrbitDim U - blowupOrbitDim Z
  orbitCodim_eq := by
    intro Z U hle
    cases Z <;> cases U <;>
      simp_all [blowupSubvarietySpace, blowupLe, blowupDefectSystem, blowupOrbitDim]
  analytic_branch_dim_bound := by
    intro Z U hle _
    cases Z <;> cases U <;>
      simp_all [blowupSubvarietySpace, blowupLe, blowupDim, blowupOrbitDim]
  ProperClosed := Bool
  closedInput := fun _ => false
  closedInput_ne_top := fun _ _ h => by cases h
  closedInput_downward := fun _ _ _ h _ => h
  singPreimage := false
  nonSmoothImagePreimage := false

/-- Concrete blowup topology with points `BlowupSubvar`, proper closed `true = W' ∪ E`,
and analytic opens `true = all`, `false = {S}` (disjoint from `W' ∪ E`). -/
def blowupDensityTopology :
    DensityTopologyData blowupSubvarietySpace blowupDefectSystem blowupPeriodMap where
  Point := BlowupSubvar
  memSubvar := fun x Z => blowupLe x Z
  memClosed := fun x b => b = true ∧ (x = .W' ∨ x = .E)
  memSubvar_mono := by
    intro x Z U hZU hxZ
    exact blowupSubvarietySpace.le_trans hxZ hZU
  memClosed_of_inInput := fun h _ => by cases h
  finite_proper_union_closed := fun F hF =>
    ⟨true, fun Z hZ x hx => by
      have hne : Z ≠ .S := hF Z hZ
      cases Z with
      | S => exact (hne rfl).elim
      | W' =>
        cases x with
        | S => exact hx.elim
        | W' => exact ⟨rfl, Or.inl rfl⟩
        | E => exact hx.elim
      | E =>
        cases x with
        | S => exact hx.elim
        | W' => exact hx.elim
        | E => exact ⟨rfl, Or.inr rfl⟩⟩
  union_properClosed := fun b₁ b₂ => b₁ || b₂
  memClosed_union := by
    intro b₁ b₂ x
    cases b₁ <;> cases b₂ <;> simp
  AnalyticOpen := Bool
  memOpen := fun x u => u = true ∨ x = .S
  open_diff_closed_nonempty := fun _ _ =>
    ⟨false, fun x hx => by
      have hxS : x = .S := by rcases hx with h | h; cases h; exact h
      subst hxS
      exact ⟨Or.inr rfl, fun ⟨_, h⟩ => by rcases h with h | h <;> cases h⟩⟩

/-- Concrete model for `CeresaIndependenceInputs 3 m` using `ℕ →₀ ℚ` as `GriffGroup`
and standard basis vectors `Finsupp.single i.val 1` (linearly independent for every `m`). -/
noncomputable def ceresaModel (m : ℕ) (hm : 1 ≤ m) : CeresaIndependenceInputs 3 m where
  hg := le_rfl
  hm := hm
  B := natPtSpace (m * 6) (by omega)
  V := natPtDefect (m * 6) (m * (siegelDim 3 + primCubeHalfDim 3)) (by omega)
  pts := natPtPoints (m * 6) (m * (siegelDim 3 + primCubeHalfDim 3)) (by omega)
  eOptima_finite := natPtDefect_eOptima_finite (m * 6) (m * (siegelDim 3 + primCubeHalfDim 3)) (by omega)
  dim_Sm := rfl
  d_Sm := rfl
  ModuliTuple := ℕ
  ModuliProperClosed := Finset ℕ
  memModuliClosed := fun k A => k ∈ A
  pushProperClosed := fun A => A
  IsogenyChoice := fun _ => Unit
  GriffGroup := fun _ _ => ℕ →₀ ℚ
  transportedClasses := fun _ _ i => Finsupp.single i.val (1 : ℚ)
  LiftsTo := fun x C => x = C
  liftOutside := fun _ C hC => ⟨C, hC, rfl⟩
  dependence_defect_drop := fun _ _ _ _ hDep => by
    exfalso
    apply hDep
    exact (Finsupp.linearIndependent_single_one (R := ℚ) (ι := ℕ)).comp Fin.val Fin.val_injective

private noncomputable def modelSym5Act : Equiv.Perm (Fin 5) → ((ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) :=
  fun σ => ((Equiv.Perm.sign σ : ℤ) : ℚ) • LinearMap.id

private lemma modelSym5Proj_eq_id :
    sym5Projector modelSym5Act (LinearMap.id : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [sym5Projector, modelSym5Act, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.id_apply, smul_smul]
  have hsq : ∀ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [hsq, one_smul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have hne : (Nat.factorial 5 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 5)
  rw [one_div_mul_cancel hne, one_smul]

theorem consistency_models_nonvacuous_proof :
    Nonempty TannakianCriterionData ∧
    Nonempty IncrementData ∧
    Nonempty FiberPowerCoreData ∧
    Nonempty PathGeometricSystem ∧
    Nonempty MatchedAnchorInputs ∧
    Nonempty MixedRealizationInputs ∧
    Nonempty AdjoinConstantData ∧
    Nonempty GeneralVMHSData ∧
    Nonempty (Σ (G : BlowupGeometricInputs) (T : DensityTopologyData G.B G.V G.P),
      { x : T.Point // T.memSubvar x G.E }) ∧
    Nonempty (Σ (B : SubvarietySpace) (V : DefectSystem B) (P : PeriodMapSystem B V)
      (T : DensityTopologyData B V P),
      LocalSliceSufficiencyData B V P T ×
      PureAnalyticDensityData B V P T ×
      ImageIntersectionSliceData B V P T) ∧
    Nonempty (CycleLevelData 3) ∧
    Nonempty (CeresaIndependenceInputs 3 1) ∧
    Nonempty AbelianThreefoldGriffithsInputs ∧
    Nonempty EllipticSym5GriffithsInputs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. TannakianCriterionData
    exact ⟨{
      GL := Unit
      M := ⊤
      P := ⊤
      preservesWeight := fun _ => True
      LineRep := Unit
      lineWeight := fun _ => 0
      tensorLine := fun _ _ => ()
      lineWeight_tensor := fun _ _ => rfl
      powLine := fun _ _ => ()
      lineWeight_pow := fun _ _ => by simp
      preservesLine := fun _ _ => True
      chevalleyLine := ()
      le_M_iff_preserves_chevalley := fun _ => ⟨fun _ => trivial, fun _ => le_top⟩
      preserves_of_tensor := fun _ _ _ _ _ => trivial
      preserves_of_pow := fun _ _ _ _ _ => trivial
      M_le_P := le_rfl
      M_preservesWeight := trivial
      P_preserves_weight_zero := fun _ _ => trivial
      weight_compensating_line := fun _ _ => ⟨1, (), Nat.zero_lt_one, trivial, rfl⟩
    }⟩
  · -- 2. IncrementData
    exact ⟨{
      B := trivialSubvarietySpace
      B' := trivialSubvarietySpace
      V := trivialDefectSystem
      U := trivialDefectSystem
      VU := trivialDefectSystem
      V' := trivialDefectSystem
      VU' := trivialDefectSystem
      domImage := fun x => x
      kerOrbitDim := fun _ => 0
      d_VU_eq := fun _ => rfl
      kerOrbitDim_mono := fun _ => le_rfl
      MarkedPoint := fun _ => Unit
      pointOrbitDim := fun _ _ => 0
      branch_constancy := fun _ _ => rfl
      d_V_pullback := fun _ => rfl
      d_VU_pullback := fun _ => rfl
    }⟩
  · -- 3. FiberPowerCoreData
    exact ⟨trivialFiberPower⟩
  · -- 4. PathGeometricSystem
    exact ⟨{
      B := trivialSubvarietySpace
      V := trivialDefectSystem
      descent := {
        isDefinedOverKInput := fun _ => True
        isDefinedOverK := fun _ => True
        kClosure := fun _ Z => Z
        kClosure_definedOverK := fun _ _ _ _ => trivial
        le_kClosure := fun _ _ _ _ => ⟨trivial, trivial⟩
        diff_rank_bounds := fun _ _ _ _ => ⟨0, 0, le_rfl, le_rfl, le_rfl⟩
      }
      inputDeg := fun _ => 1
      InputCode := Unit
      SubvarCode := Unit
      evalInput := fun _ => ()
      evalSubvar := fun _ => ()
      evalInput_overK := fun _ => trivial
      inputCode_surj := fun _ _ => ⟨(), rfl⟩
      candList := fun _ => [()]
      candList_computable := Computable.const [()]
      candList_nodup := fun _ => List.nodup_singleton ()
      candList_inInput := fun _ _ _ => trivial
      candList_inj := fun _ _ _ _ _ _ => rfl
      candList_complete := fun _ _ _ _ => ⟨(), List.mem_singleton_self (), rfl⟩
      evalDefectCode := fun _ => 0
      evalDefectCode_computable := Computable.const 0
      evalDefectCode_spec := fun _ => rfl
      strictLtCode := fun _ _ => false
      strictLtCode_computable := Computable₂.mk (Computable.const false)
      strictLtCode_spec := fun _ _ => by simp [SubvarietySpace.strictLt, trivialSubvarietySpace]
      universalFiberPower := fun _ _ _ => trivialFiberPower
      universalFiberPower_embed := fun _ _ _ => Function.Embedding.refl Unit
      universalFiberPower_deg := fun _ _ _ _ => rfl
      universalFiberPower_target := fun _ _ _ _ _ => trivial
      degreeBoundFn := fun _ => 1
      degreeBoundFn_computable := Computable.const 1
      degreeBoundFn_spec := fun _ _ _ => by simp [trivialFiberPower]
    }⟩
  · -- 5. MatchedAnchorInputs
    exact ⟨{
      PureVar := Unit
      ExtendsOverK := fun _ => True
      orbitData := fun _ => {
        Γ := Unit
        gens := {()}
        gens_closure := by ext x; simp
        Param := Unit
        H := Unit
        Z := Unit
        OutClass := Unit
        AdjOrbit := Unit
        RepClass := Unit
        transported := fun _ => ()
        classify := fun _ => ((), (), 1)
        classify_determines := fun _ _ _ => rfl
      }
      ek_landesman_extend := fun _ _ => trivial
      IsAnchorQuotient := fun _ => True
      HasMatchedAnchor := fun _ => True
      build_matched_anchor := fun _ _ => trivial
      eval_surjection := fun _ _ => trivial
    }⟩
  · -- 6. MixedRealizationInputs
    exact ⟨{
      VMHS := Unit
      Gen := Unit
      relDim := fun _ => 0
      cohomDeg := fun _ => 0
      cohomDeg_eq_relDim := fun _ => rfl
      tensorGen := fun _ _ => ()
      kunneth_top_deg := fun _ _ => rfl
      HasImmersionSpreadOverK := fun _ => True
      spread_over_k := fun _ => trivial
      FromPathGeometric := fun _ => True
      oai_prop_10_1 := fun _ _ => trivial
      weightLen := fun _ => 1
      IsSubquotOfGenConst := fun _ => True
      pure_realize := fun _ _ => trivial
      splitTopWeight := fun _ h => by omega
    }⟩
  · -- 7. AdjoinConstantData
    exact ⟨{
      B := trivialSubvarietySpace
      X := ()
      V := trivialDefectSystem
      VC := trivialDefectSystem
      dC := 0
      OptV := Unit
      optVList := {()}
      degM := fun _ => 1
      captured := fun _ _ _ _ => True
      capture_deg_bound := fun _ _ _ _ L _ => by
        let L' : Finset Unit := L
        change ∑ _Z ∈ L', (1 : ℕ) ≤ 1
        have hcard : L'.card ≤ 1 := by
          calc L'.card ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ L'
            _ = 1 := rfl
        simpa using hcard
      enlarge_to_V_opt := fun _ _ _ _ hUncap =>
        (hUncap 0 () (Finset.mem_singleton_self ()) trivial).elim
    }⟩
  · -- 8. GeneralVMHSData
    exact ⟨{
      B := trivialSubvarietySpace
      V := trivialDefectSystem
      inputDeg := fun _ => 1
      Stratum := Unit
      dimStratum := fun _ => 0
      topStratum := ()
      dim_topStratum := rfl
      inStratum := fun _ _ _ => True
      opt_in_topStratum := fun _ _ _ => trivial
      stratum_decomp := fun _ _ =>
        ⟨{()}, ∅, Set.finite_singleton (), by simp, fun (Z : Unit) _ _ => Or.inl (Subsingleton.elim Z ())⟩
      incidenceFiberPower := fun _ _ _ _ =>
        ⟨trivialFiberPower, ⟨Function.Embedding.refl Unit, fun _ => rfl, fun _ _ => trivial⟩⟩
      incidenceDegBound := fun _ => 1
      incidenceDegBound_spec := fun _ _ _ _ => by simp [trivialFiberPower]
    }⟩
  · -- 9. BlowupGeometricInputs + DensityTopologyData + point on E
    let G : BlowupGeometricInputs := {
      B := blowupSubvarietySpace
      V := blowupDefectSystem
      P := blowupPeriodMap
      smoothPeriodImage := fun _ h => by cases h
      W' := .W'
      E := .E
      W'_ne_E := by intro h; cases h
      W'_ne_S := by intro h; cases h
      E_ne_S := by intro h; cases h
      dim_S := rfl
      dim_W' := rfl
      dim_E := rfl
      d_S := rfl
      d_W' := rfl
      d_E := rfl
      r_S := rfl
      r_W' := rfl
      r_E := rfl
      drop_strata := fun Z hZ => by
        cases Z with
        | S => exact (hZ rfl).elim
        | W' => exact Or.inl ⟨Or.inl trivial, rfl⟩
        | E => exact Or.inl ⟨Or.inr trivial, rfl⟩
      W'_maximal_proper := fun U ⟨hle, hne⟩ => by
        cases U <;> simp_all [blowupSubvarietySpace, blowupLe]
      E_maximal_proper := fun U ⟨hle, hne⟩ => by
        cases U <;> simp_all [blowupSubvarietySpace, blowupLe]
    }
    exact ⟨⟨G, blowupDensityTopology, ⟨.E, trivial⟩⟩⟩
  · -- 10. Density slice bundles on blowup model
    exact ⟨⟨blowupSubvarietySpace, blowupDefectSystem, blowupPeriodMap, blowupDensityTopology,
      { GroupElem := Unit
        IsRational := fun _ => True
        LocalNbhd := Unit
        memNbhd := fun _ _ => True
        ProperAnalyticInG := Unit
        memBadG := fun _ _ => False
        rational_in_nbhd_avoiding := fun _ _ => ⟨(), trivial, trivial, id⟩
        incidence_of_eq_defect := fun Z hSp heq _ => by
          exfalso
          rcases hSp with rfl | rfl <;>
            simp [DefectSystem.e, blowupSubvarietySpace, blowupDefectSystem,
              blowupDim, blowupOrbitDim] at heq },
      { RealGroupElem := Unit
        IsRational := fun _ => True
        GroupOpen := Unit
        memGroupOpen := fun _ _ => True
        rational_in_open := fun _ => ⟨(), trivial, trivial⟩
        real_incidence_open := fun Z hSp heq _ => by
          exfalso
          rcases hSp with rfl | rfl <;>
            simp [DefectSystem.e, blowupSubvarietySpace, blowupDefectSystem,
              blowupDim, blowupOrbitDim] at heq },
      { GroupElem := Unit
        IsRational := fun _ => True
        LocalNbhd := Unit
        memNbhd := fun _ _ => True
        ProperAnalyticInG := Unit
        memBadG := fun _ _ => False
        rational_in_nbhd_avoiding := fun _ _ => ⟨(), trivial, trivial, id⟩
        IsExpectedImageComponent := fun _ => False
        image_incidence := fun _ _ h _ => h.elim }⟩⟩
  · -- 11. CycleLevelData 3
    exact ⟨{
      hg := le_rfl
      l := 0
      t := 0
      l_le_b := Nat.zero_le _
      c := 1
      hc := zero_lt_one
      eig := fun _ => 0
      eig_nonneg := fun _ => le_rfl
      eig_le_c := fun _ => zero_le_one
      eig_sum := by simp
      complement_dim_ge := by
        have hfilt : (Finset.univ.filter fun _ : Fin (primKDim 3) => (0 : ℝ) < 0).card = 0 := by
          simp
        rw [hfilt]
        decide
    }⟩
  · -- 12. CeresaIndependenceInputs 3 1
    exact ⟨ceresaModel 1 le_rfl⟩
  · -- 13. AbelianThreefoldGriffithsInputs
    exact ⟨{
      Threefold := Unit
      Griff2 := fun _ => ℕ →₀ ℚ
      ceresa3 := fun m hm => ceresaModel m hm
      produce_classes := fun _ m hm B3m =>
        ⟨B3m.sup id + 1, (), fun i => Finsupp.single i.val (1 : ℚ),
          fun hmem => by
            have hle : B3m.sup id + 1 ≤ B3m.sup id := Finset.le_sup (f := id) hmem
            omega,
          fun _ hc => hc⟩
    }⟩
  · -- 14. EllipticSym5GriffithsInputs (using `modelSym5Act`, `pi5 = id`, so `sym5Projector = id`)
    exact ⟨{
      EllipticCurve := Unit
      Griff3E5 := fun _ => ℕ →₀ ℚ
      act := fun _ => modelSym5Act
      pi5 := fun _ => LinearMap.id
      act_one := fun _ => by simp [modelSym5Act]
      act_mul := fun _ σ τ => by
        ext x
        simp [modelSym5Act, map_mul, mul_smul]
      pi5_idem := fun _ => rfl
      act_comm_pi5 := fun _ _ => rfl
      mtType := fun _ => .CM
      ruddFamilyNonvanishing := True
      ruddFamilyNonvanishing_holds := trivial
      B := fun m hm => natPtSpace m hm
      V := fun m hm => natPtDefect m (4 * m) hm
      pts := fun m hm => natPtPoints m (4 * m) hm
      eOptima_finite := fun m hm => natPtDefect_eOptima_finite m (4 * m) hm
      dim_Um := fun _ _ => rfl
      d_Um := fun _ _ _ => rfl
      produce_sym5_classes := fun _ m hm A =>
        let v : Fin m → LinearMap.range (sym5Projector modelSym5Act LinearMap.id) := fun i =>
          ⟨Finsupp.single i.val (1 : ℚ),
            ⟨Finsupp.single i.val (1 : ℚ), by rw [modelSym5Proj_eq_id]; rfl⟩⟩
        ⟨A.sup id + 1, v,
          fun hmem => by
            have hle : A.sup id + 1 ≤ A.sup id := Finset.le_sup (f := id) hmem
            omega,
          fun hDep => by
            exfalso
            apply hDep
            have hLI : LinearIndependent ℚ (fun i : Fin m => (v i).1) :=
              (Finsupp.linearIndependent_single_one (R := ℚ) (ι := ℕ)).comp Fin.val Fin.val_injective
            exact LinearIndependent.of_comp
              (LinearMap.range (sym5Projector modelSym5Act LinearMap.id)).subtype hLI⟩
    }⟩

end MixedHodgeZP.Proofs
