-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# Shared definitions for the Mixed Hodge Zilber–Pink formalization

This module contains the pure-Mathlib definitions referenced by the compared statements in
`RegistryChallenge.lean` and proved across `MixedHodgeZP`.
-/

noncomputable section

open Matrix Finset Manifold
open scoped ContDiff InnerProductSpace

namespace MixedHodgeZP

/-! ### 1. Rational Algebraic Subgroups of `GL ι ℂ`, Lie Algebra, and Flag-Orbit Dimension -/

section QAlgebraicGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of a rational regular function `P ∈ ℚ[x_{ij}, t]` on `g ∈ GL ι ℂ`, substituting
`x_{ij} ↦ g_{ij}` and `t ↦ (det g)⁻¹`. -/
def evalGL (g : Matrix.GeneralLinearGroup ι ℂ)
    (P : MvPolynomial (ι × ι ⊕ Unit) ℚ) : ℂ :=
  MvPolynomial.aeval
    (Sum.elim (fun ij : ι × ι ↦ (g : Matrix ι ι ℂ) ij.1 ij.2)
      (fun _ : Unit ↦ ((g.det : ℂˣ)⁻¹ : ℂ)))
    P

/-- The vanishing `ℚ`-ideal of a subset `S ⊆ GL ι ℂ` in `ℚ[x_{ij}, t]`. -/
def vanishingQSet (S : Set (Matrix.GeneralLinearGroup ι ℂ)) :
    Set (MvPolynomial (ι × ι ⊕ Unit) ℚ) :=
  {P | ∀ g ∈ S, evalGL g P = 0}

/-- A subgroup `G ≤ GL ι ℂ` is a `ℚ`-algebraic subgroup if it is `ℚ`-Zariski closed in
`GL ι ℂ`, cut out as the common zero locus of rational polynomials in `ℚ[x_{ij}, (det)⁻¹]`. -/
def IsQAlgebraicSubgroup (G : Subgroup (Matrix.GeneralLinearGroup ι ℂ)) : Prop :=
  ∀ g : Matrix.GeneralLinearGroup ι ℂ,
    (∀ P ∈ vanishingQSet (G : Set (Matrix.GeneralLinearGroup ι ℂ)), evalGL g P = 0) → g ∈ G

/-- Formal directional derivative of `P ∈ ℚ[x_{ij}, t]` at the identity `(I, 1)` along
`(X, -tr(X))`. -/
def dEvalId (P : MvPolynomial (ι × ι ⊕ Unit) ℚ) (X : Matrix ι ι ℂ) : ℂ :=
  (∑ ij : ι × ι,
      evalGL (1 : Matrix.GeneralLinearGroup ι ℂ) (MvPolynomial.pderiv (Sum.inl ij) P) *
        X ij.1 ij.2) -
    evalGL (1 : Matrix.GeneralLinearGroup ι ℂ) (MvPolynomial.pderiv (Sum.inr ()) P) *
      Matrix.trace X

theorem dEvalId_zero (P : MvPolynomial (ι × ι ⊕ Unit) ℚ) : dEvalId P (0 : Matrix ι ι ℂ) = 0 := by
  simp [dEvalId]

theorem dEvalId_add (P : MvPolynomial (ι × ι ⊕ Unit) ℚ) (X Y : Matrix ι ι ℂ) :
    dEvalId P (X + Y) = dEvalId P X + dEvalId P Y := by
  simp only [dEvalId, Matrix.add_apply, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  ring

theorem dEvalId_smul (P : MvPolynomial (ι × ι ⊕ Unit) ℚ) (c : ℂ) (X : Matrix ι ι ℂ) :
    dEvalId P (c • X) = c * dEvalId P X := by
  simp only [dEvalId, Matrix.smul_apply, Matrix.trace_smul, smul_eq_mul]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    ring
  · ring

/-- The complex Lie algebra `Lie(G)_ℂ ⊆ gl_ι(ℂ)` of a `ℚ`-algebraic subgroup `G ≤ GL ι ℂ`,
defined as its Zariski tangent space at `1 ∈ G`. -/
def lieAlgebra (G : Subgroup (Matrix.GeneralLinearGroup ι ℂ)) :
    Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {X | ∀ P ∈ vanishingQSet (G : Set (Matrix.GeneralLinearGroup ι ℂ)), dEvalId P X = 0}
  zero_mem' P _ := dEvalId_zero P
  add_mem' hX hY P hP := by rw [dEvalId_add, hX P hP, hY P hP, add_zero]
  smul_mem' c X hX P hP := by rw [dEvalId_smul, hX P hP, mul_zero]

/-- The filtration stabilizer `F^0 End(Vℂ)` in coordinates: matrices preserving every step `F^p`
of the Hodge filtration. -/
def F0End (F : ℤ → Submodule ℂ (ι → ℂ)) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {X | ∀ p : ℤ, ∀ v ∈ F p, X.mulVec v ∈ F p}
  zero_mem' p v _ := by simp
  add_mem' hX hY p v hv := by
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem _ (hX p v hv) (hY p v hv)
  smul_mem' c X hX p v hv := by
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (hX p v hv)

/-- The flag-orbit dimension `d(G, F) = dim_ℂ(Lie(G)_ℂ / (Lie(G)_ℂ ∩ F^0 End(Vℂ)))`. -/
def flagOrbitDim (G : Subgroup (Matrix.GeneralLinearGroup ι ℂ))
    (F : ℤ → Submodule ℂ (ι → ℂ)) : ℕ :=
  Module.finrank ℂ
    (lieAlgebra G ⧸ (F0End F).comap (lieAlgebra G).subtype)

end QAlgebraicGroup

/-! ### 2. Complex Projective Space, Smooth Quasi-Projective Varieties, and Defects -/

section ProjectiveAndVariety

/-- Complex projective space `ℙ^n(ℂ)` as the projectivization of `ℂ^{n+1}`. -/
abbrev CP (n : ℕ) : Type := Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The quotient projection `ℂ^{n+1} \ {0} → ℙ^n(ℂ)`. -/
def cpQuotMap (n : ℕ) : {v : Fin (n + 1) → ℂ // v ≠ 0} → CP n :=
  fun v ↦ Projectivization.mk ℂ v.1 v.2

/-- The complex analytic (Euclidean quotient) topology on `ℙ^n(ℂ)`. -/
instance instTopologicalSpaceCP (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.coinduced (cpQuotMap n) inferInstance

/-- Homogeneous polynomials in `n + 1` complex variables. -/
abbrev HomogPoly (n : ℕ) : Type :=
  { P : MvPolynomial (Fin (n + 1)) ℂ // ∃ d : ℕ, P.IsHomogeneous d }

/-- Vanishing of a homogeneous polynomial at a point of `ℙ^n(ℂ)`. -/
def homogVanishes {n : ℕ} (P : HomogPoly n) (x : CP n) : Prop :=
  MvPolynomial.eval x.rep P.1 = 0

/-- Product of two homogeneous polynomials. -/
def homogPolyMul {n : ℕ} (P Q : HomogPoly n) : HomogPoly n :=
  ⟨P.1 * Q.1, let ⟨d₁, h₁⟩ := P.2; let ⟨d₂, h₂⟩ := Q.2; ⟨d₁ + d₂, h₁.mul h₂⟩⟩

/-- Coordinate variable `X_i` as a degree-1 homogeneous polynomial. -/
def homogPolyX {n : ℕ} (i : Fin (n + 1)) : HomogPoly n :=
  ⟨MvPolynomial.X i, ⟨1, MvPolynomial.isHomogeneous_X ℂ i⟩⟩

/-- The projective zero locus `V(F) ⊆ ℙ^n(ℂ)` of a family `F` of homogeneous polynomials. -/
def projZeroLocus {n : ℕ} (F : Set (HomogPoly n)) : Set (CP n) :=
  { x : CP n | ∀ P ∈ F, homogVanishes P x }

/-- A subset of `ℙ^n(ℂ)` is projective Zariski-closed if it is the common zero locus of a family
of homogeneous polynomials. -/
def IsProjZariskiClosed {n : ℕ} (Z : Set (CP n)) : Prop :=
  ∃ F : Set (HomogPoly n), Z = projZeroLocus F

theorem isProjZariskiClosed_empty (n : ℕ) :
    IsProjZariskiClosed (∅ : Set (CP n)) :=
  ⟨Set.range homogPolyX, Set.ext fun x ↦
    ⟨False.elim, fun hx ↦
      x.rep_nonzero (funext fun i ↦
        Eq.trans (MvPolynomial.eval_X i).symm (hx (homogPolyX i) ⟨i, rfl⟩))⟩⟩

theorem isProjZariskiClosed_sInter {n : ℕ} (S : Set (Set (CP n)))
    (hS : ∀ Z ∈ S, IsProjZariskiClosed Z) :
    IsProjZariskiClosed (⋂₀ S) :=
  ⟨{ P : HomogPoly n | ∃ Z, ∃ hZ : Z ∈ S, P ∈ Classical.choose (hS Z hZ) },
    Set.ext fun x ↦
      ⟨fun hx P hP ↦
        hP.elim fun Z h ↦ h.elim fun hZ hPZ ↦
          Eq.mp (congrArg (fun W ↦ x ∈ W) (Classical.choose_spec (hS Z hZ))) (hx Z hZ) P hPZ,
       fun hx Z hZ ↦
        Eq.mpr (congrArg (fun W ↦ x ∈ W) (Classical.choose_spec (hS Z hZ)))
          fun P hPZ ↦ hx P ⟨Z, hZ, hPZ⟩⟩⟩

theorem isProjZariskiClosed_union {n : ℕ} {Z₁ Z₂ : Set (CP n)}
    (h₁ : IsProjZariskiClosed Z₁) (h₂ : IsProjZariskiClosed Z₂) :
    IsProjZariskiClosed (Z₁ ∪ Z₂) :=
  ⟨{ R : HomogPoly n | ∃ P ∈ Classical.choose h₁, ∃ Q ∈ Classical.choose h₂, R = homogPolyMul P Q },
    Set.ext fun x ↦
      ⟨fun hx _R hR ↦
        Exists.elim hR fun P h1 ↦ h1.elim fun hP h2 ↦
          Exists.elim h2 fun Q h3 ↦ h3.elim fun hQ (hEq : _R = homogPolyMul P Q) ↦
            Eq.mpr (congrArg (fun R ↦ homogVanishes R x) hEq)
              (Eq.trans (map_mul (MvPolynomial.eval x.rep) P.1 Q.1)
                (Or.elim hx
                  (fun hx1 ↦ Eq.trans (congrArg (· * MvPolynomial.eval x.rep Q.1)
                    (Eq.mp (congrArg (fun W ↦ x ∈ W) (Classical.choose_spec h₁)) hx1 P hP)) (zero_mul _))
                  (fun hx2 ↦ Eq.trans (congrArg (MvPolynomial.eval x.rep P.1 * ·)
                    (Eq.mp (congrArg (fun W ↦ x ∈ W) (Classical.choose_spec h₂)) hx2 Q hQ)) (mul_zero _)))),
       fun hx ↦
        Classical.or_iff_not_imp_left.mpr fun h1 ↦
          Eq.mpr (congrArg (fun W ↦ x ∈ W) (Classical.choose_spec h₂)) fun Q hQ ↦
            Classical.byContradiction fun hQx ↦
              h1 (Eq.mpr (congrArg (fun W ↦ x ∈ W) (Classical.choose_spec h₁)) fun P hP ↦
                (mul_eq_zero.mp (Eq.trans (map_mul (MvPolynomial.eval x.rep) P.1 Q.1).symm
                  (hx (homogPolyMul P Q) ⟨P, hP, Q, hQ, rfl⟩))).resolve_right hQx)⟩⟩

/-- The projective Zariski topology on `ℙ^n(ℂ)`. -/
@[instance_reducible]
def projZariskiTopology (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.ofClosed
    { Z : Set (CP n) | IsProjZariskiClosed Z }
    (isProjZariskiClosed_empty n)
    (fun S hS ↦ isProjZariskiClosed_sInter S hS)
    (fun _ h₁ _ h₂ ↦ isProjZariskiClosed_union h₁ h₂)

/-- Standard affine open chart `U_i = {[z] ∈ ℙ^n(ℂ) | z_i ≠ 0}` of `ℙ^n(ℂ)`. -/
def affineOpen {n : ℕ} (i : Fin (n + 1)) : Set (CP n) :=
  { x : CP n | x.rep i ≠ 0 }

/-- Standard affine coordinates `j ↦ x_j / x_i` on `U_i ⊆ ℙ^n(ℂ)`. -/
def affineCoord {n : ℕ} (i : Fin (n + 1)) (x : CP n) : Fin (n + 1) → ℂ :=
  fun j ↦ x.rep j / x.rep i

/-- A subset `S ⊆ ℙ^n(ℂ)` is quasi-projective if `S = V \ W` for projective Zariski-closed
subsets `V, W ⊆ ℙ^n(ℂ)`. -/
def IsQuasiProjective {n : ℕ} (S : Set (CP n)) : Prop :=
  ∃ V W : Set (CP n), IsProjZariskiClosed V ∧ IsProjZariskiClosed W ∧ S = V \ W

/-- The relative Zariski topology on a subset `S ⊆ ℙ^n(ℂ)`. -/
@[instance_reducible]
def zariskiTopology {n : ℕ} (S : Set (CP n)) : TopologicalSpace S :=
  TopologicalSpace.induced Subtype.val (projZariskiTopology n)

/-- A subset `Z ⊆ S` is relatively Zariski-closed in `S` if `Z = S ∩ V` for a projective
Zariski-closed subset `V ⊆ ℙ^n(ℂ)`. -/
def IsRelZariskiClosed {n : ℕ} (S : Set (CP n)) (Z : Set S) : Prop :=
  ∃ V : Set (CP n), IsProjZariskiClosed V ∧ Z = Subtype.val ⁻¹' V

/-- Zariski irreducibility of a subset `Z ⊆ S`. -/
def IsZariskiIrreducible {n : ℕ} (S : Set (CP n)) (Z : Set S) : Prop :=
  @IsIrreducible S (zariskiTopology S) Z

/-- Zariski density of a subset `A ⊆ S` in the relative Zariski topology. -/
def IsZariskiDense {n : ℕ} (S : Set (CP n)) (A : Set S) : Prop :=
  @Dense S (zariskiTopology S) A

/-- Krull dimension `dim Z ∈ ℕ∞` of a subset `Z ⊆ S`. -/
def zariskiDim {n : ℕ} (S : Set (CP n)) (Z : Set S) : ℕ∞ :=
  sSup { d : ℕ∞ | ∃ (k : ℕ), d = (k : ℕ∞) ∧
    ∃ c : Fin (k + 1) → Set S,
      StrictMono c ∧
      (∀ i, IsRelZariskiClosed S (c i)) ∧
      (∀ i, IsZariskiIrreducible S (c i)) ∧
      (∀ i, c i ⊆ Z) }

/-- A smooth irreducible complex quasi-projective variety `S ⊂ ℙ^n(ℂ)` of complex dimension `d`. -/
structure SmoothQuasiProjectiveVariety (n d : ℕ) where
  carrier : Set (CP n)
  isQuasiProjective : IsQuasiProjective carrier
  irreducible : IsZariskiIrreducible carrier Set.univ
  chartedSpace : ChartedSpace (Fin d → ℂ) carrier
  isManifold : letI := chartedSpace; IsManifold 𝓘(ℂ, Fin d → ℂ) ω carrier
  holomorphic_in_affineCharts : letI := chartedSpace
    ∀ i : Fin (n + 1),
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
        (fun s : carrier ↦ affineCoord i s.1) (Subtype.val ⁻¹' affineOpen i)

attribute [instance] SmoothQuasiProjectiveVariety.chartedSpace
attribute [instance] SmoothQuasiProjectiveVariety.isManifold

/-- Natural Krull dimension `natDim S Z := (zariskiDim S.carrier Z).toNat`. -/
def natDim {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d) (Z : Set S.carrier) : ℕ :=
  (zariskiDim S.carrier Z).toNat

/-- Base defect `e(Z) = d(Z) - dim Z`. -/
def baseDefect (dZ dimZ : ℕ) : ℤ := (dZ : ℤ) - (dimZ : ℤ)

/-- Period defect `δ(Z) = d(Z) - r(Z)`. -/
def periodDefect (dZ rZ : ℕ) : ℤ := (dZ : ℤ) - (rZ : ℤ)

/-- Irreducible relatively Zariski-closed subvarieties of `S` contained in a closed input `X`
and meeting a fixed open subset `U`. -/
def IrredClosedOn {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d) (U : Set S.carrier)
    (X Z : Set S.carrier) : Prop :=
  IsRelZariskiClosed S.carrier Z ∧ IsZariskiIrreducible S.carrier Z ∧
  (Z ∩ U).Nonempty ∧ Z ⊆ X

/-- An `e`-optimum on a closed input `X ⊆ S` with respect to `dOf` (`e(Z) = d(Z) - dim Z`). -/
def IsEOptimumOn {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d) (U : Set S.carrier)
    (dOf : Set S.carrier → ℕ) (X Z : Set S.carrier) : Prop :=
  IrredClosedOn S U X Z ∧
  ∀ Y : Set S.carrier, IrredClosedOn S U X Y → Z ⊂ Y →
    baseDefect (dOf Z) (natDim S Z) < baseDefect (dOf Y) (natDim S Y)

/-- A `δ`-optimum on a closed input `X ⊆ S` (`δ(Z) = d(Z) - r(Z)`). -/
def IsDeltaOptimumOn {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d) (U : Set S.carrier)
    (dOf rOf : Set S.carrier → ℕ) (X Z : Set S.carrier) : Prop :=
  IrredClosedOn S U X Z ∧
  ∀ Y : Set S.carrier, IrredClosedOn S U X Y → Z ⊂ Y →
    periodDefect (dOf Z) (rOf Z) < periodDefect (dOf Y) (rOf Y)

end ProjectiveAndVariety

/-! ### 3. Symplectic Groups, Siegel Filtration, and Hermitian Jordan Triple Product -/

section SymplecticAndJordanDefs

/-- Standard symplectic matrix `J_g` over `ℚ`. -/
def JQ (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ := Matrix.J (Fin g) ℚ

/-- Standard symplectic matrix `J_g` over `ℂ`. -/
def JC (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := Matrix.J (Fin g) ℂ

/-- The complex symplectic group `Sp_{2g}(ℂ) ≤ GL(Fin g ⊕ Fin g, ℂ)`. -/
def spSubgroup (g : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) where
  carrier := { A | (A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ) = JC g }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ))ᵀ * JC g *
      ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ)) = JC g
    calc
      ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ))ᵀ * JC g *
          ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ))
          = (B : Matrix _ _ ℂ)ᵀ * ((A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ)) *
              (B : Matrix _ _ ℂ) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (B : Matrix _ _ ℂ)ᵀ * JC g * (B : Matrix _ _ ℂ) := by rw [hA]
      _ = JC g := hB
  inv_mem' {A} hA := by
    change ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ * JC g *
      ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ) = JC g
    have hinv_r : (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ) = 1 := A.val_inv
    have hinv_l : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ)ᵀ *
        (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv_r, Matrix.transpose_one]
    have hA' : (A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ) = JC g := hA
    calc
      ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ * JC g *
          ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)
          = ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ *
            ((A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ)) *
            ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ) := by rw [hA']
      _ = (((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ * (A : Matrix _ _ ℂ)ᵀ) *
            JC g * ((A : Matrix _ _ ℂ) * ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)) := by
            simp [Matrix.mul_assoc]
      _ = JC g := by rw [hinv_l, hinv_r]; simp

/-- The general symplectic (similitude) group `GSp_{2g}(ℂ) ≤ GL(Fin g ⊕ Fin g, ℂ)`. -/
def gspSubgroup (g : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) where
  carrier := { A | ∃ μ : ℂˣ, (A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ) = (μ : ℂ) • JC g }
  one_mem' := ⟨1, by simp⟩
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨μA, hA⟩
    rcases hB with ⟨μB, hB⟩
    refine ⟨μA * μB, ?_⟩
    change ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ))ᵀ * JC g *
      ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ)) = ((μA * μB : ℂˣ) : ℂ) • JC g
    calc
      ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ))ᵀ * JC g *
          ((A : Matrix _ _ ℂ) * (B : Matrix _ _ ℂ))
          = (B : Matrix _ _ ℂ)ᵀ * ((A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ)) *
              (B : Matrix _ _ ℂ) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (μA : ℂ) • ((B : Matrix _ _ ℂ)ᵀ * JC g * (B : Matrix _ _ ℂ)) := by
            rw [hA]; simp
      _ = ((μA * μB : ℂˣ) : ℂ) • JC g := by rw [hB, smul_smul]; simp
  inv_mem' {A} hA := by
    rcases hA with ⟨μ, hA⟩
    refine ⟨μ⁻¹, ?_⟩
    have hinv_r : (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ) = 1 := A.val_inv
    have hinv_l : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ)ᵀ *
        (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv_r, Matrix.transpose_one]
    have hscaled : (μ⁻¹ : ℂ) • ((A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ)) = JC g := by
      rw [hA, smul_smul, inv_mul_cancel₀ μ.ne_zero, one_smul]
    change ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ * JC g *
      ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) • JC g
    calc
      ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ * JC g *
          ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)
          = ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ *
            ((μ⁻¹ : ℂ) • ((A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ))) *
            ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ) := by rw [hscaled]
      _ = (μ⁻¹ : ℂ) • ((((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ *
            (A : Matrix _ _ ℂ)ᵀ) * JC g *
            ((A : Matrix _ _ ℂ) * ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ))) := by
            simp [Matrix.mul_assoc]
      _ = ((μ⁻¹ : ℂˣ) : ℂ) • JC g := by rw [hinv_l, hinv_r]; simp

/-- Complex symmetric `g × g` matrices as a `ℂ`-submodule of `Matrix (Fin g) (Fin g) ℂ`. -/
def SymMatrices (g : ℕ) : Submodule ℂ (Matrix (Fin g) (Fin g) ℂ) where
  carrier := { X | Xᵀ = X }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = X + Y
    have hX' : Xᵀ = X := hX
    have hY' : Yᵀ = Y := hY
    rw [Matrix.transpose_add, hX', hY']
  smul_mem' c X hX := by
    change (c • X)ᵀ = c • X
    have hX' : Xᵀ = X := hX
    rw [Matrix.transpose_smul, hX']

/-- Standard weight-1 Siegel reference filtration on `ℂ^g ⊕ ℂ^g`. -/
def siegelRefFiltration (g : ℕ) : ℤ → Submodule ℂ ((Fin g ⊕ Fin g) → ℂ) :=
  fun p ↦
    if p ≤ 0 then ⊤
    else if p = 1 then
      { carrier := { v | ∀ j : Fin g, v (Sum.inr j) = 0 }
        zero_mem' := fun _ ↦ rfl
        add_mem' := fun {u v} hu hv j ↦ by simp [hu j, hv j]
        smul_mem' := fun c u hu j ↦ by simp [hu j] }
    else ⊥

/-- Hermitian Jordan triple product `X * Ȳ * Z + Z * Ȳ * X` on complex symmetric `g × g` matrices. -/
def jordanTriple {g : ℕ} (X Y Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  X * Y.map star * Z + Z * Y.map star * X

/-- Block characterization of Mathlib's `LieAlgebra.Symplectic.sp (Fin g) ℂ`. -/
theorem mem_sp_iff_blocks {g : ℕ} (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    A ∈ LieAlgebra.Symplectic.sp (Fin g) ℂ ↔
      A.toBlocks₁₂ᵀ = A.toBlocks₁₂ ∧
      A.toBlocks₂₁ᵀ = A.toBlocks₂₁ ∧
      A.toBlocks₂₂ = -(A.toBlocks₁₁)ᵀ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
  change Aᵀ * JC g = -(JC g * A) ↔ _
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
  simp only [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_neg]
  rw [Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨?_, h11, h12.symm⟩
    have h := congr_arg Matrix.transpose h22
    simpa using h.symm
  · rintro ⟨h12, h21, h22⟩
    refine ⟨h21, h22.symm, ?_, ?_⟩
    · rw [h22, Matrix.transpose_neg, Matrix.transpose_transpose]
    · rw [h12]

/-- Embedding of the degree `(-1)` block `Sym_g(ℂ) ↪ sp_{2g}(ℂ)`: `X ↦ fromBlocks 0 0 X 0`. -/
def spMinus {g : ℕ} (X : Matrix (Fin g) (Fin g) ℂ) (hX : Xᵀ = X) :
    LieAlgebra.Symplectic.sp (Fin g) ℂ :=
  ⟨Matrix.fromBlocks 0 0 X 0,
    (mem_sp_iff_blocks _).mpr ⟨by simp, by simpa using hX, by simp⟩⟩

/-- Embedding of the degree `(+1)` block `Sym_g(ℂ) ↪ sp_{2g}(ℂ)`: `Y ↦ fromBlocks 0 Y 0 0`. -/
def spPlus {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) (hY : Yᵀ = Y) :
    LieAlgebra.Symplectic.sp (Fin g) ℂ :=
  ⟨Matrix.fromBlocks 0 Y 0 0,
    (mem_sp_iff_blocks _).mpr ⟨by simpa using hY, by simp, by simp⟩⟩

/-- Entrywise complex conjugation preserves matrix symmetry. -/
theorem transpose_map_star {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ} (hX : Xᵀ = X) :
    (X.map star)ᵀ = X.map star := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  exact congr_arg star (congr_fun (congr_fun hX i) j)

/-- The negative-degree symmetric subspace `{ X ∈ Sym_g(ℂ) | spMinus X ∈ 𝔥 }` of a Lie subalgebra
`𝔥 ≤ sp_{2g}(ℂ)`. -/
def spNegSubmodule (g : ℕ) (𝔥 : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin g) ℂ)) :
    Submodule ℂ (SymMatrices g) where
  carrier := { X | spMinus X.1 X.2 ∈ 𝔥 }
  zero_mem' := by
    have : spMinus (0 : Matrix (Fin g) (Fin g) ℂ) (by simp) = 0 := by
      apply Subtype.ext; simp [spMinus]
    change spMinus (0 : Matrix (Fin g) (Fin g) ℂ) (by simp) ∈ 𝔥
    rw [this]; exact 𝔥.zero_mem
  add_mem' {X Y} hX hY := by
    have hadd : (X.1 + Y.1)ᵀ = X.1 + Y.1 := by rw [Matrix.transpose_add, X.2, Y.2]
    have : spMinus (X.1 + Y.1) hadd = spMinus X.1 X.2 + spMinus Y.1 Y.2 := by
      apply Subtype.ext
      change Matrix.fromBlocks 0 0 (X.1 + Y.1) 0 =
        Matrix.fromBlocks 0 0 X.1 0 + Matrix.fromBlocks 0 0 Y.1 0
      rw [Matrix.fromBlocks_add]; simp
    change spMinus (X.1 + Y.1) hadd ∈ 𝔥
    rw [this]; exact 𝔥.add_mem hX hY
  smul_mem' c X hX := by
    have hsm : (c • X.1)ᵀ = c • X.1 := by rw [Matrix.transpose_smul, X.2]
    have : spMinus (c • X.1) hsm = c • spMinus X.1 X.2 := by
      apply Subtype.ext
      rw [SetLike.val_smul]
      change Matrix.fromBlocks 0 0 (c • X.1) 0 = c • Matrix.fromBlocks 0 0 X.1 0
      rw [Matrix.fromBlocks_smul]; simp
    change spMinus (c • X.1) hsm ∈ 𝔥
    rw [this]; exact 𝔥.smul_mem c hX

/-- Pointwise `LieRing` instance on a dependent product `∀ i : ι, L i` of Lie rings. -/
instance instPiLieRing {ι : Type*} (L : ι → Type*) [∀ i, LieRing (L i)] :
    LieRing (∀ i, L i) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i ↦ add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i ↦ lie_add (x i) (y i) (z i)
  lie_self x := funext fun i ↦ lie_self (x i)
  leibniz_lie x y z := funext fun i ↦ leibniz_lie (x i) (y i) (z i)

/-- Pointwise `LieAlgebra` instance on a dependent product `∀ i : ι, L i` of Lie algebras. -/
instance instPiLieAlgebra {K : Type*} [CommRing K] {ι : Type*}
    (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)] :
    LieAlgebra K (∀ i, L i) where
  lie_smul c x y := funext fun i ↦ lie_smul c (x i) (y i)

end SymplecticAndJordanDefs

/-! ### 4. Computable Candidate Pruning and Path-Geometric Input Package (Section 2) -/

section PathGeometricDefs

/-- Executable all-quantifier over a candidate list for the finite inclusion test. -/
def allOkList (ok : ℕ → ℕ → Bool) (z : ℕ) (L : List ℕ) : Bool :=
  L.foldr (fun y acc ↦ ok z y && acc) true

/-- Executable candidate-pruning algorithm: retains every `z ∈ L` passing the pairwise
strict-enlargement defect test `ok z y` against every `y ∈ L`. -/
def pruneOptimaList (ok : ℕ → ℕ → Bool) (L : List ℕ) : List ℕ :=
  L.foldr (fun z acc ↦ if allOkList ok z L then z :: acc else acc) []

/-- External path-geometric inputs (definability, differential rank data, primitive-recursive
`k`-candidate enumeration, and degree-`D` fiber-power incidence data) for Theorem 1 (Section 2). -/
structure PGPrintedInputs
    {n d : ℕ} (S : SmoothQuasiProjectiveVariety n d)
    (U : Set S.carrier) (dOf : Set S.carrier → ℕ) where
  hDimS : zariskiDim S.carrier Set.univ = d
  degOf : Set S.carrier → ℕ
  hdeg_pos : ∀ Z, IrredClosedOn S U Set.univ Z → 1 ≤ degOf Z
  IsDefinedOverK : Set S.carrier → Prop
  kClosure : Set S.carrier → Set S.carrier
  hkClosure_def : ∀ Z, IsDefinedOverK (kClosure Z)
  hkClosure_sub : ∀ {X Z}, IsDefinedOverK X → IrredClosedOn S U X Z →
    IrredClosedOn S U X (kClosure Z) ∧ Z ⊆ kClosure Z
  descent_differential_data : ∀ {X Z}, IsDefinedOverK X → IrredClosedOn S U X Z →
    ∃ (TpN BaseT FlagT : Type)
      (_ : AddCommGroup TpN) (_ : Module ℂ TpN) (_ : Module.Finite ℂ TpN)
      (_ : AddCommGroup BaseT) (_ : Module ℂ BaseT) (_ : Module.Finite ℂ BaseT)
      (_ : AddCommGroup FlagT) (_ : Module ℂ FlagT) (_ : Module.Finite ℂ FlagT)
      (dπ : TpN →ₗ[ℂ] BaseT × FlagT) (dF : BaseT →ₗ[ℂ] FlagT),
      Module.finrank ℂ (LinearMap.range dπ) ≤ natDim S (kClosure Z) + dOf Z ∧
      dOf (kClosure Z) ≤ Module.finrank ℂ
        (LinearMap.range ((dF.comp (LinearMap.fst ℂ BaseT FlagT) - LinearMap.snd ℂ BaseT FlagT).comp
          (LinearMap.range dπ).subtype)) ∧
      natDim S Z ≤ Module.finrank ℂ
        (LinearMap.ker ((dF.comp (LinearMap.fst ℂ BaseT FlagT) - LinearMap.snd ℂ BaseT FlagT).comp
          (LinearMap.range dπ).subtype))
  encodeSub : Set S.carrier → ℕ
  decodeSub : ℕ → Set S.carrier
  hEncDec : ∀ Z, decodeSub (encodeSub Z) = Z
  okTest : ℕ → ℕ → Bool
  hokTest_primrec : Primrec₂ okTest
  hokTest_spec : ∀ {X : Set S.carrier} {c₁ c₂ : ℕ},
    IrredClosedOn S U X (decodeSub c₁) → IrredClosedOn S U X (decodeSub c₂) →
    (okTest c₁ c₂ = true ↔
      (decodeSub c₁ ⊂ decodeSub c₂ →
        baseDefect (dOf (decodeSub c₁)) (natDim S (decodeSub c₁)) <
          baseDefect (dOf (decodeSub c₂)) (natDim S (decodeSub c₂))))
  enumKCands : ℕ → List ℕ
  henumKCands_primrec : Primrec enumKCands
  henumKCands_valid : ∀ (X : Set S.carrier) (xCode : ℕ), IsDefinedOverK X →
    (∀ c ∈ enumKCands xCode, IrredClosedOn S U X (decodeSub c)) ∧
    (∀ W, IsEOptimumOn S U dOf X W → IsDefinedOverK W → encodeSub W ∈ enumKCands xCode)
  degInput : Set S.carrier → ℕ
  TType : ℕ → Type
  [decT : ∀ D, DecidableEq (TType D)]
  paramDim : ℕ → ℕ
  OptRm : ∀ D, Finset (TType D)
  degT : ∀ D, TType D → ℕ
  degBoundRec : ℕ → ℕ
  hdegBoundRec_primrec : Primrec degBoundRec
  hdegBoundRec_eq : ∀ D, ∑ T ∈ OptRm D, degT D T = degBoundRec D
  Covers : ∀ (D : ℕ) (_X : Set S.carrier),
    TType D → (i : Fin (paramDim D + 1)) → (Fin i → Set S.carrier) → Set S.carrier → Prop
  hFiberDeg : ∀ (D : ℕ) (X : Set S.carrier), degInput X ≤ D →
    ∀ (i : Fin (paramDim D + 1)) (pref : Fin i → Set S.carrier) (T : TType D)
      (F : Finset (Set S.carrier)),
      T ∈ OptRm D →
      (∀ Z ∈ F, IsEOptimumOn S U dOf X Z ∧ Covers D X T i pref Z) →
      ∑ Z ∈ F, degOf Z ≤ degT D T
  hTelescope : ∀ (D : ℕ) (X : Set S.carrier), degInput X ≤ D →
    ∀ (Z : Fin (paramDim D + 1) → Set S.carrier),
      (∀ i, IsEOptimumOn S U dOf X (Z i)) →
      (∀ i T, T ∈ OptRm D →
        ¬ Covers D X T i (fun j ↦ Z ⟨j.1, lt_trans j.2 i.2⟩) (Z i)) →
      ∃ eT eP : Fin (paramDim D + 2) → ℤ,
        (eT (Fin.last (paramDim D + 1)) - eP (Fin.last (paramDim D + 1))) - (eT 0 - eP 0) ≤
          (paramDim D : ℤ) ∧
        ∀ i : Fin (paramDim D + 1),
          1 ≤ (eT i.succ - eT i.castSucc) - (eP i.succ - eP i.castSucc)

attribute [instance] PGPrintedInputs.decT

end PathGeometricDefs

/-! ### 5. Algebraic Cycles, Normal Functions, and Griffiths Groups (Section 8) -/

section CyclesAndGriffithsDefs

/-- Dimension `a(g) = g(g+1)/2` of Siegel space `A_g`. -/
def siegelDim (g : ℕ) : ℕ := g * (g + 1) / 2

/-- Half-dimension `b(g) = (C(2g, 3) - 2g) / 2` of the primitive cube `⋀^3_prim H^1(A, ℚ)(2)`. -/
def primCubeHalfDim (g : ℕ) : ℕ := (Nat.choose (2 * g) 3 - 2 * g) / 2

/-- Dimension `3g - 3` of the moduli space `M_g` of genus-`g` curves (`g ≥ 2`). -/
def moduliCurveDim (g : ℕ) : ℕ := 3 * g - 3

/-- The signed `S_5`-averaged projector `Π_E = (1/5!) ∑_{σ ∈ S_5} sgn(σ) • (ρ σ ∘ P₅)` on a
`ℚ`-module `M`. -/
def piEProjector
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    (P₅ : M →ₗ[ℚ] M)
    (ρ : Equiv.Perm (Fin 5) →* (M →ₗ[ℚ] M)) : M →ₗ[ℚ] M :=
  ((Nat.factorial 5 : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℚ) • ((ρ σ).comp P₅)

/-- External geometric inputs for the Ceresa normal-function family over `S^m` (Section 8.3). -/
structure CeresaFamilyInputs
    {n : ℕ} (g m : ℕ) (hg : 3 ≤ g) (hm : 1 ≤ m)
    (Sm : SmoothQuasiProjectiveVariety n (m * moduliCurveDim g))
    (U : Set Sm.carrier) (dOf : Set Sm.carrier → ℕ) where
  hDimSm : zariskiDim Sm.carrier Set.univ = m * moduliCurveDim g
  hfinSm : { Z : Set Sm.carrier | IsEOptimumOn Sm U dOf Set.univ Z }.Finite
  hPoint_ic : ∀ x : Sm.carrier, x ∈ U →
    IrredClosedOn Sm U Set.univ ({x} : Set Sm.carrier) ∧ natDim Sm ({x} : Set Sm.carrier) = 0
  hd_ambient : dOf Set.univ = m * (siegelDim g + primCubeHalfDim g)
  IsoData : Sm.carrier → Type*
  Griff : ∀ {x : Sm.carrier}, IsoData x → Type*
  [addGriff : ∀ {x : Sm.carrier} (D : IsoData x), AddCommGroup (Griff D)]
  [modGriff : ∀ {x : Sm.carrier} (D : IsoData x), Module ℚ (Griff D)]
  ceresaClass : ∀ {x : Sm.carrier} (D : IsoData x), Fin m → Griff D
  dependence_to_kernel_and_level :
    ∀ {x : Sm.carrier} (_hx : x ∈ U) (D : IsoData x) (c : Fin m → ℚ),
      (∃ i₀ : Fin m, c i₀ ≠ 0) →
      (∑ i : Fin m, c i • ceresaClass D i = 0) →
      ∃ (t l : ℕ)
        (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : FiniteDimensional ℂ K)
        (A_op : K →ₗ[ℂ] K) (_ : A_op.IsSymmetric)
        (c_pos : ℝ) (_ : 0 < c_pos)
        (_ : ∀ v : K, 0 ≤ (⟪v, A_op v⟫_ℂ).re)
        (_ : ∀ v : K, (⟪v, A_op v⟫_ℂ).re ≤ c_pos * ‖v‖ ^ 2)
        (_ : (LinearMap.trace ℂ K A_op).re = c_pos * (((g - 2) * t : ℕ) : ℝ))
        (_ : Nat.choose g 3 + Module.finrank ℂ (LinearMap.range A_op) ≤ primCubeHalfDim g - l)
        (V₀ W₀ : Type) (_ : AddCommGroup V₀) (_ : Module ℚ V₀) (_ : Module.Finite ℚ V₀)
        (_ : AddCommGroup W₀) (_ : Module ℚ W₀) (_ : Module.Finite ℚ W₀)
        (_ : Module.finrank ℚ V₀ = 2 * primCubeHalfDim g)
        (_ : Module.finrank ℚ W₀ = 2 * (primCubeHalfDim g - l))
        (u_i : Fin m → (V₀ →ₗ[ℚ] W₀)) (_ : ∀ i, Function.Surjective (u_i i))
        (N : Submodule ℚ (Fin m → V₀)),
        (∀ v ∈ N, ∑ i : Fin m, c i • u_i i (v i) = 0) ∧
        2 * (dOf ({x} : Set Sm.carrier) - t) ≤ Module.finrank ℚ N ∧
        l ≤ primCubeHalfDim g

attribute [instance] CeresaFamilyInputs.addGriff CeresaFamilyInputs.modGriff

/-- Elliptic curve dichotomy (`non-CM` vs `CM`) for the symmetric-fifth Hodge structure on `E^5`. -/
inductive EllipticDichotomy (t dimW : ℕ) : Prop
  | nonCM (ht : t = 1) (hW : dimW = 6) : EllipticDichotomy t dimW
  | cm (ht : t = 0) (hW : 2 ≤ dimW) : EllipticDichotomy t dimW

/-- External geometric inputs for Rudd's elliptic symmetric-fifth family over `(U')^m`
(Section 8.5). -/
structure RuddSym5FamilyInputs
    {n : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (Um : SmoothQuasiProjectiveVariety n m)
    (U : Set Um.carrier) (dOf : Set Um.carrier → ℕ)
    {Griff3 : Type*} [AddCommGroup Griff3] [Module ℚ Griff3]
    (P₅ : Griff3 →ₗ[ℚ] Griff3) (ρ : Equiv.Perm (Fin 5) →* (Griff3 →ₗ[ℚ] Griff3)) where
  hDimUm : zariskiDim Um.carrier Set.univ = m
  hfinUm : { Z : Set Um.carrier | IsEOptimumOn Um U dOf Set.univ Z }.Finite
  hPoint_ic : ∀ x : Um.carrier, x ∈ U →
    IrredClosedOn Um U Set.univ ({x} : Set Um.carrier) ∧ natDim Um ({x} : Set Um.carrier) = 0
  hd_ambient : dOf Set.univ = 4 * m
  IsoTuple : Um.carrier → Prop
  ruddClass : ∀ {x : Um.carrier}, IsoTuple x → Fin m → LinearMap.range (piEProjector P₅ ρ)
  dependence_to_elliptic_kernel :
    ∀ {x : Um.carrier} (_hx : x ∈ U) (hIso : IsoTuple x) (c : Fin m → ℚ),
      (∃ i₀ : Fin m, c i₀ ≠ 0) →
      (∑ i : Fin m, c i • ruddClass hIso i = 0) →
      ∃ (t dimW : ℕ) (_ : EllipticDichotomy t dimW)
        (V₀ W₀ : Type) (_ : AddCommGroup V₀) (_ : Module ℚ V₀) (_ : Module.Finite ℚ V₀)
        (_ : AddCommGroup W₀) (_ : Module ℚ W₀) (_ : Module.Finite ℚ W₀)
        (_ : Module.finrank ℚ V₀ = 6)
        (_ : Module.finrank ℚ W₀ = dimW)
        (u_i : Fin m → (V₀ →ₗ[ℚ] W₀)) (_ : ∀ i, Function.Surjective (u_i i))
        (N : Submodule ℚ (Fin m → V₀)),
        (∀ v ∈ N, ∑ i : Fin m, c i • u_i i (v i) = 0) ∧
        2 * (dOf ({x} : Set Um.carrier) - t) ≤ Module.finrank ℚ N

end CyclesAndGriffithsDefs

end MixedHodgeZP
