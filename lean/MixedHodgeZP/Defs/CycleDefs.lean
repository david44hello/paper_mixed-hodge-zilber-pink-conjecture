-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import MixedHodgeZP.Defs.HodgeCore

/-!
# Section 8 Definitions: Ceresa Cycles, Abelian Threefolds, and Symmetric-Fifth Griffiths Groups

Definitions for:
1. The exact dimension formulas `a = g(g+1)/2` and `b = (C(2g,3) - 2g)/2` and the
   linear-algebra / trace-rank proof of Lemma 8.2 (`b - l ≥ C(g,3) + (g-2)t ≥ t + 1`).
2. The signed permutation projector `Π_E = (1 / 5!) ∑_{σ ∈ S_5} sgn(σ) σ_* ∘ π_1^{⊗ 5}`
   and its unconditional idempotence.
3. The cycle-exception consequence `(8.1)` of Theorem 2.2 (requiring only the path-geometric
   arithmetic case, not the general non-geometric lift of Sections 3--4).
4. Theorem 8.1(1) (transported Ceresa cycle independence), Theorem 8.1(2) (infinite-rank
   `Griff^2(A)_Q` for every abelian threefold over any algebraically closed field of char `0`),
   and Theorem 8.1(3) (infinite-rank `Π_E Griff^3(E^5)_Q` for every elliptic curve over any
   algebraically closed field of char `0`, explicitly recording Rudd's family and
   computer-assisted nonvanishing input at `p = 23`).
-/

@[expose] public section

namespace MixedHodgeZP

/-! ## Section 8.2: Siegel and Primitive-Cube Dimension Formulas -/

/-- Dimension `a = g(g+1)/2` of the Siegel upper half-space `H_g`. -/
def siegelDim (g : ℕ) : ℕ :=
  g * (g + 1) / 2

/-- Half-dimension `b = (C(2g, 3) - 2g) / 2` of the primitive third exterior power
`V = (Λ^3_prim H^1(A, Q))(2)`. -/
def primCubeHalfDim (g : ℕ) : ℕ :=
  (Nat.choose (2 * g) 3 - 2 * g) / 2

/-- Dimension `dim K = (g - 2) * a` of the `(2, 1)` primitive subspace
`K = ker(Λ^2 B ⊗ B^vee → B)` for `dim B = g`. -/
def primKDim (g : ℕ) : ℕ :=
  (g - 2) * siegelDim g

/-- Input structure for the Hodge-theoretic setup of Lemma 8.2 on a principally polarized
abelian variety `A` of dimension `g ≥ 3`. The algebraic identity `C(g,3) + (g-2)a = b` and
the operator trace-rank lower bound are proved unconditionally from Lean's standard logic. -/
structure CycleLevelData (g : ℕ) where
  /-- Genus / dimension `g ≥ 3`. -/
  hg : 3 ≤ g
  /-- Half-dimension `l = (1/2) dim L(V)` of the level-one Hodge substructure. -/
  l : ℕ
  /-- Flag-orbit dimension `t = d_H(A)` of `H = H^1(A, Q)` at `A`. -/
  t : ℕ
  /-- `l ≤ b = primCubeHalfDim g`. -/
  l_le_b : l ≤ primCubeHalfDim g
  /-- Spectral representation of the positive self-adjoint operator `F (p_T ⊗ 1) F^*` on `K`:
  its eigenvalues `μ : Fin (primKDim g) → ℝ` satisfy `0 ≤ μ i ≤ c` for `c > 0` and
  `∑ i, μ i = c * (primKDim g) * t / (siegelDim g)`. -/
  c : ℝ
  hc : 0 < c
  eig : Fin (primKDim g) → ℝ
  eig_nonneg : ∀ i, 0 ≤ eig i
  eig_le_c : ∀ i, eig i ≤ c
  eig_sum : ∑ i : Fin (primKDim g), eig i = c * ((g - 2 : ℕ) : ℝ) * (t : ℝ)
  /-- The Hodge complement `V / L(V)` is Mumford--Tate stable; its `(3,0)` piece has dimension
  `C(g, 3)` and its `(2,1)` piece contains `im(F (p_T ⊗ 1) F^*)` (dimension equal to the number
  of positive eigenvalues of `F (p_T ⊗ 1) F^*`). -/
  complement_dim_ge :
    Nat.choose g 3 + (Finset.univ.filter fun i : Fin (primKDim g) => 0 < eig i).card ≤
      primCubeHalfDim g - l

/-! ## Section 8: Signed Permutation Projector `Π_E` -/

/-- Signed permutation projector `Π_E = (1 / 5!) ∑_{σ ∈ S_5} sgn(σ) • (σ · π)` acting on a
`ℚ`-module `W` with a commuting idempotent `π` (representing `π_1^{⊗ 5}`) and a compatible
`S_5`-action. -/
noncomputable def sym5Projector {W : Type*} [AddCommGroup W] [Module ℚ W]
    (act : Equiv.Perm (Fin 5) → (W →ₗ[ℚ] W))
    (pi5 : W →ₗ[ℚ] W) : W →ₗ[ℚ] W :=
  ((1 : ℚ) / (Nat.factorial 5 : ℚ)) •
    ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℚ) • ((act σ).comp pi5)

/-! ## Section 8.1: Cycle Exception Criterion `(8.1)` from Path-Geometric Finiteness -/

/-- Point-defect exceptional set structure for `(8.1)` in Section 8.1.
Derived from finiteness of `e`-optima (Theorem 2.2 in the path-geometric arithmetic case,
or Theorem 5.2 in general). -/
structure PointDefectSpace (B : SubvarietySpace) (V : DefectSystem B) where
  /-- Complex points `x ∈ S(C)`. -/
  Point : Type
  /-- Point subvariety `{x}` as a `0`-dimensional irreducible subvariety of `S`. -/
  ptSubvar : Point → B.Subvar
  /-- Every point has dimension `0`. -/
  dim_pt : ∀ x, B.dim (ptSubvar x) = 0
  /-- Membership of a point in an irreducible subvariety `Z`. -/
  memSubvar : Point → B.Subvar → Prop
  /-- A point belongs to any subvariety containing `{x}`. -/
  memSubvar_of_le : ∀ {x Z}, B.le (ptSubvar x) Z → memSubvar x Z
  /-- Proper closed algebraic subsets of `S` (definable over `Q̄` when `S` and optima are over `Q̄`). -/
  ProperClosed : Type
  memClosed : Point → ProperClosed → Prop
  /-- Every finite set of proper irreducible subvarieties is contained in a proper closed
  subset of `S`. -/
  finite_proper_in_closed : ∀ (F : Finset B.Subvar),
    (∀ Z ∈ F, Z ≠ B.topSubvar) →
    ∃ A : ProperClosed, ∀ Z ∈ F, ∀ x, memSubvar x Z → memClosed x A

/-! ## Section 8.3 & 8.4: Ceresa Independence and Abelian Threefolds (Theorem 8.1(1, 2)) -/

/-- Inputs for Theorem 8.1(1) (transported Ceresa cycle independence in genus `g ≥ 3` and
power `m ≥ 1`). Depends ONLY on the path-geometric finiteness result (Theorem 2.2), NOT on
the general non-geometric lift of Sections 3--4. -/
structure CeresaIndependenceInputs (g m : ℕ) where
  /-- Genus `g ≥ 3` and power `m ≥ 1`. -/
  hg : 3 ≤ g
  hm : 1 ≤ m
  /-- Full-level cover base `S^m` of dimension `m * (3g - 3)` carrying the path-geometric
  joint variation of `m` copies of `H`, Ceresa normal functions, and Tate line. -/
  B : SubvarietySpace
  V : DefectSystem B
  pts : PointDefectSpace B V
  /-- Path-geometric finiteness of `e`-optima on `S^m` (from Theorem 2.2 + Lemma 2.1). -/
  eOptima_finite : (V.EOptima B.topInput).Finite
  /-- Base dimension `dim(S^m) = m * (3g - 3)`. -/
  dim_Sm : B.dim B.topSubvar = m * (3 * g - 3)
  /-- Generic flag-orbit dimension `d(S^m) = m * (a + b)` (from Hain's Torelli monodromy). -/
  d_Sm : V.d B.topSubvar = m * (siegelDim g + primCubeHalfDim g)
  /-- Moduli space `M_g^m(C)` and finite surjective projection `S^m → M_g^m` over a dense open. -/
  ModuliTuple : Type
  ModuliProperClosed : Type
  memModuliClosed : ModuliTuple → ModuliProperClosed → Prop
  /-- Pushing forward a proper closed subset of `S^m` together with the complement of the
  dense open gives a proper closed subset `B_{g,m} ⊊ M_g^m` (definable over `Q̄`). -/
  pushProperClosed : pts.ProperClosed → ModuliProperClosed
  /-- Family of all valid transport choices for a curve tuple `C = (C_1, ..., C_m)` (common
  abelian variety `A`, base points on each `C_i`, and arbitrary unpolarized isogenies
  `f_i : J(C_i) → A`). -/
  IsogenyChoice : ModuliTuple → Type
  /-- Rational Griffiths group `Griff^{g-1}(A)_Q` for the common target `A` of choice `tgt`. -/
  GriffGroup : ∀ C : ModuliTuple, IsogenyChoice C → Type
  [addCommGriff : ∀ C tgt, AddCommGroup (GriffGroup C tgt)]
  [moduleGriff : ∀ C tgt, Module ℚ (GriffGroup C tgt)]
  /-- The `m` transported Ceresa classes `(f_i)_*([C_i] - [-1]_*[C_i])` in `Griff^{g-1}(A)_Q`. -/
  transportedClasses : ∀ (C : ModuliTuple) (tgt : IsogenyChoice C), Fin m → GriffGroup C tgt
  /-- Lifting relation between a point `x ∈ S^m(C)` and a moduli tuple `C ∈ M_g^m(C)`. -/
  LiftsTo : pts.Point → ModuliTuple → Prop
  /-- Every tuple `C` outside `pushProperClosed A` lifts to a point `x ∈ S^m(C)` outside `A`. -/
  liftOutside : ∀ (A : pts.ProperClosed) (C : ModuliTuple),
    ¬ memModuliClosed C (pushProperClosed A) →
    ∃ x : pts.Point, ¬ pts.memClosed x A ∧ LiftsTo x C
  /-- Translation-subgroup defect drop (separated from lifting): if `x` lifts `C` and the
  transported Ceresa classes for some choice `tgt` fail to be `ℚ`-linearly independent, then
  `x` admits a Lemma 8.2 datum `lvl` with `d(x) ≤ t + m * b - (b - l)`. -/
  dependence_defect_drop : ∀ (x : pts.Point) (C : ModuliTuple) (tgt : IsogenyChoice C),
    LiftsTo x C →
    ¬ LinearIndependent ℚ (transportedClasses C tgt) →
    ∃ lvl : CycleLevelData g,
      V.d (pts.ptSubvar x) ≤ lvl.t + m * primCubeHalfDim g - (primCubeHalfDim g - lvl.l)

attribute [instance] CeresaIndependenceInputs.addCommGriff CeresaIndependenceInputs.moduleGriff

/-- Inputs for Theorem 8.1(2): deducing infinite dimension of `Griff^2(A)_Q` for every abelian
threefold `A` over an algebraically closed field of characteristic zero from Theorem 8.1(1)
at `g = 3`, isogeny reduction to principally polarized threefolds, density of `p`-power
isogenous curves in `M_3^m`, and field descent `K̄ ↪ C`. -/
structure AbelianThreefoldGriffithsInputs where
  /-- Type of abelian threefolds `A` over algebraically closed fields of characteristic `0`. -/
  Threefold : Type
  /-- Rational Griffiths group `Griff^2(A)_Q` as a `ℚ`-vector space. -/
  Griff2 : Threefold → Type
  [addCommGriff2 : ∀ A, AddCommGroup (Griff2 A)]
  [moduleGriff2 : ∀ A, Module ℚ (Griff2 A)]
  /-- Genus-3 Ceresa independence inputs for every power `m ≥ 1`. -/
  ceresa3 : ∀ m : ℕ, 1 ≤ m → CeresaIndependenceInputs 3 m
  /-- For every threefold `A` (reducing via isogeny to a principally polarized one and
  descending only the chosen finite family to `K̄ ↪ C`, Section 8.6) and every `m ≥ 1` and
  proper closed `B_{3,m} ⊊ M_3^m`, density of `p`-power isogenous curves in `M_3^m` yields a
  tuple `C ∉ B_{3,m}`, a transport choice `tgt`, and `m` target classes `w : Fin m → Griff2 A`
  reflecting finite `ℚ`-linear relations: any `ℚ`-linear relation among the `w_i` over the
  target field induces the same relation among the complex transported Ceresa classes.
  (Requires no injection on the entire complex Griffiths group.) -/
  produce_classes : ∀ (A : Threefold) (m : ℕ) (hm : 1 ≤ m)
    (B3m : (ceresa3 m hm).ModuliProperClosed),
    ∃ (C : (ceresa3 m hm).ModuliTuple) (tgt : (ceresa3 m hm).IsogenyChoice C)
      (w : Fin m → Griff2 A),
      ¬ (ceresa3 m hm).memModuliClosed C B3m ∧
      (∀ c : Fin m → ℚ, (∑ i : Fin m, c i • w i = 0) →
        ∑ i : Fin m, c i • (ceresa3 m hm).transportedClasses C tgt i = 0)

attribute [instance] AbelianThreefoldGriffithsInputs.addCommGriff2
  AbelianThreefoldGriffithsInputs.moduleGriff2

/-! ## Section 8.5 & 8.6: Symmetric Fifth on `E^5` and Rudd's Family (Theorem 8.1(3)) -/

/-- Elliptic Mumford--Tate dichotomy: either non-CM (`SL_2`, flag dimension `t = 1`, `W = V_E`,
`dim W = 6`) or CM (torus, flag dimension `t = 0`, `dim W ≥ 2`). -/
inductive EllipticMTType
  | nonCM
  | CM
  deriving DecidableEq, Repr

/-- Inputs for Theorem 8.1(3) (infinite dimension of `Π_E Griff^3(E^5)_Q` for every elliptic
curve `E` over any algebraically closed field of characteristic `0`, including CM curves and
curves over `Q̄`). Explicitly ties the target summand to the range of `sym5Projector` on
`Griff^3(E^5)_Q`, and isolates Rudd's family `R → U` (`j(R_t) = (t+27)(t+3)^3/t`) and Rudd's
computer-assisted nonvanishing at `p = 23`. -/
structure EllipticSym5GriffithsInputs where
  /-- Type of elliptic curves `E` over algebraically closed fields of characteristic `0`. -/
  EllipticCurve : Type
  /-- Full rational Griffiths group `Griff^3(E^5)_Q` as a `ℚ`-vector space. -/
  Griff3E5 : EllipticCurve → Type
  [addCommGriff3 : ∀ E, AddCommGroup (Griff3E5 E)]
  [moduleGriff3 : ∀ E, Module ℚ (Griff3E5 E)]
  /-- `S_5`-permutation action and commuting idempotent `π_1^{⊗ 5}` on `Griff^3(E^5)_Q`,
  defining the displayed projector `Π_E = sym5Projector (act E) (pi5 E)`. -/
  act : ∀ E, Equiv.Perm (Fin 5) → (Griff3E5 E →ₗ[ℚ] Griff3E5 E)
  pi5 : ∀ E, Griff3E5 E →ₗ[ℚ] Griff3E5 E
  act_one : ∀ E, act E 1 = LinearMap.id
  act_mul : ∀ E σ τ, act E (σ * τ) = (act E σ).comp (act E τ)
  pi5_idem : ∀ E, (pi5 E).comp (pi5 E) = pi5 E
  act_comm_pi5 : ∀ E σ, (act E σ).comp (pi5 E) = (pi5 E).comp (act E σ)
  /-- Elliptic CM / non-CM dichotomy for `E`. -/
  mtType : EllipticCurve → EllipticMTType
  /-- Explicit record of Rudd's family nonvanishing input (Rudd, Theorem 5.5, relying on the
  computer-assisted nonvanishing at `p = 23` of Rudd's Theorem C.1 and Corollary C.2). -/
  ruddFamilyNonvanishing : Prop
  ruddFamilyNonvanishing_holds : ruddFamilyNonvanishing
  /-- For each `m ≥ 1`, the path-geometric joint variation on `(U')^m` built from Rudd's
  family `R → U'` with `dim((U')^m) = m` and `d((U')^m) = 4m` (hence `e((U')^m) = 3m`). -/
  B : ∀ m : ℕ, 1 ≤ m → SubvarietySpace
  V : ∀ m : ℕ, (hm : 1 ≤ m) → DefectSystem (B m hm)
  pts : ∀ m : ℕ, (hm : 1 ≤ m) → PointDefectSpace (B m hm) (V m hm)
  /-- Path-geometric finiteness of `e`-optima on `(U')^m` (from Theorem 2.2). -/
  eOptima_finite : ∀ m (hm : 1 ≤ m), ((V m hm).EOptima (B m hm).topInput).Finite
  /-- `dim((U')^m) = m`. -/
  dim_Um : ∀ m (hm : 1 ≤ m), (B m hm).dim (B m hm).topSubvar = m
  /-- `d((U')^m) = 4m` (deduced from `SL_2` monodromy + irreducibility of `Sym^5` + Rudd's
  nonvanishing of `η`, giving full translation group of half-dimension `3` per factor). -/
  d_Um : ∀ m (hm : 1 ≤ m), ruddFamilyNonvanishing → (V m hm).d (B m hm).topSubvar = 4 * m
  /-- For every elliptic curve `E`, every `m ≥ 1`, and every proper closed subset `A ⊊ (U')^m`,
  density of parameters `t_i ∈ U'` with `R_{t_i}` isogenous to `E` and finite-family field
  descent `K̄ ↪ C` produce a tuple `x ∉ A` and `m` cycles in the range of `Π_E = sym5Projector`
  on `Griff^3(E^5)_Q` such that any `ℚ`-linear dependence drops `d(x)` according to the
  CM / non-CM elliptic dichotomy: `d(x) ≤ 1 + 3m - 3` (non-CM) or `d(x) ≤ 3m - 1` (CM). -/
  produce_sym5_classes : ∀ (E : EllipticCurve) (m : ℕ) (hm : 1 ≤ m)
    (A : (pts m hm).ProperClosed),
    ∃ (x : (pts m hm).Point) (v : Fin m → LinearMap.range (sym5Projector (act E) (pi5 E))),
      ¬ (pts m hm).memClosed x A ∧
      (¬ LinearIndependent ℚ v →
        match mtType E with
        | .nonCM => (V m hm).d ((pts m hm).ptSubvar x) ≤ 1 + 3 * m - 3
        | .CM    => (V m hm).d ((pts m hm).ptSubvar x) ≤ 3 * m - 1)

attribute [instance] EllipticSym5GriffithsInputs.addCommGriff3
  EllipticSym5GriffithsInputs.moduleGriff3

end MixedHodgeZP
