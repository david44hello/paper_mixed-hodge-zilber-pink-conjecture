-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MixedHodgeZP.Defs.HodgeCore

/-!
# Section 7 Definitions: Blowup Counterexample and Base-Codimension Density Criterion

Definitions for:
1. The concrete Jordan triple-product matrix criterion on symmetric `g × g` complex matrices
   used to prove the codimension-`≥ 2` Siegel drop bound for `g ≥ 3` (Theorem 7.1).
2. The concrete blowup surface `S = Bl_{(x,y)}(C × D)` counterexample to the literal
   BKU / Khelifa typical-nonempty-implies-density implication (Theorem 7.1, independent of
   arithmetic comparison results).
3. The necessary and sufficient base-codimension density criterion `e(Z) = e(S)` (Theorem 7.2)
   and its two repaired sufficient conditions (Corollary 7.3), keeping the local sufficiency
   argument cleanly separated from arithmetic comparison inputs.
-/

@[expose] public section

namespace MixedHodgeZP

/-! ## Section 7.1: Jordan Triple Product on Symmetric Complex Matrices -/

/-- Complex symmetric `g × g` matrix predicate `Xᵀ = X`. -/
def IsComplexSymm {g : ℕ} (X : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  X.transpose = X

/-- Hermitian Jordan triple product `X * Ȳ * Z + Z * Ȳ * X` arising from double Lie brackets
of `(-1, 1)` and `(1, -1)` blocks in `sp_{2g}(C)`. -/
noncomputable def jordanTriple {g : ℕ} (X Y Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  X * Y.map star * Z + Z * Y.map star * X

/-- Standard matrix unit `E_{ij}` over `ℂ`. -/
noncomputable def matUnit {g : ℕ} (i j : Fin g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

/-- Symmetric matrix unit: `E_{ij} + E_{ji}` for `i ≠ j`, and `E_{ii}` for `i = j`. -/
noncomputable def symmUnit {g : ℕ} (i j : Fin g) : Matrix (Fin g) (Fin g) ℂ :=
  if i = j then matUnit i i else matUnit i j + matUnit j i

/-- Diagonal complex linear functional `X ↦ ∑ i, λ_i * X_{ii}` (the normal form of any linear
functional on `Sym_g(ℂ)` after Takagi unitary congruence diagonalization). -/
noncomputable def diagLinearForm {g : ℕ} (lam : Fin g → ℂ) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ i : Fin g, lam i * X i i

/-! ## Section 7.1: Concrete Blowup Surface Table and Geometric Counterexample -/

/-- The three irreducible subvarieties appearing in the blowup counterexample
`S = Bl_{(x,y)}(C × D)`: the ambient surface `S`, the strict transform `W'`, and the
exceptional curve `E`. -/
inductive BlowupSubvar
  | S
  | W'
  | E
  deriving DecidableEq, Repr

/-- Dimension of each subvariety in `S = Bl_{(x,y)}(C × D)`. -/
def blowupDim : BlowupSubvar → ℕ
  | .S  => 2
  | .W' => 1
  | .E  => 1

/-- Generic flag-orbit dimension `d(Z)` in `S = Bl_{(x,y)}(C × D)`:
`d(S) = 6 + 10 = 16`, `d(W') = d(E) = 1 + 3 + 10 = 14`. -/
def blowupOrbitDim : BlowupSubvar → ℕ
  | .S  => 16
  | .W' => 14
  | .E  => 14

/-- Period image dimension `r(Z)` under `S = Bl_{(x,y)}(C × D) → C × D ↪ A_3 × A_4`:
`r(S) = 2`, `r(W') = 1`, `r(E) = 0`. -/
def blowupImageDim : BlowupSubvar → ℕ
  | .S  => 2
  | .W' => 1
  | .E  => 0

/-- Period defect `δ(Z) = d(Z) - r(Z)` on the blowup model. -/
def blowupDelta (Z : BlowupSubvar) : ℤ :=
  (blowupOrbitDim Z : ℤ) - (blowupImageDim Z : ℤ)

/-- Base defect `e(Z) = d(Z) - dim(Z)` on the blowup model. -/
def blowupBaseDefect (Z : BlowupSubvar) : ℤ :=
  (blowupOrbitDim Z : ℤ) - (blowupDim Z : ℤ)

/-- Geometric realization data for Theorem 7.1 (independent of arithmetic comparison results):
existence of the smooth projective surface `S = Bl_{(x,y)}(C × D)` carrying the pulled-back
weight-one abelian-scheme variation from `A_3 × A_4` with proper period map and smooth period
image `T = C × D`. Notice that `IsStrictSpecial Z ↔ Z = W' ∨ Z = E` is NOT assumed here; it
is deduced in Lean from the group-drop stratum behavior (`d = 16` off `W' ∪ E`, `d = 14` on
`W' ∪ E` with no further drops) via `P.not_strictSpecial_iff`. -/
structure BlowupGeometricInputs where
  /-- Ambient smooth connected projective surface space `S`. -/
  B : SubvarietySpace
  /-- Weight-one polarized integral variation from an abelian scheme on `S`. -/
  V : DefectSystem B
  /-- Period map system on `S`. -/
  P : PeriodMapSystem B V
  /-- Smooth period image: no subvariety maps into the singular locus of the image. -/
  smoothPeriodImage : ∀ Z, ¬ B.inInput (P.closedInput P.singPreimage) Z
  /-- The strict transform `W'` and exceptional curve `E` inside `S`. -/
  W' : B.Subvar
  E : B.Subvar
  /-- `W'` and `E` are distinct proper curves (`dim = 1`) on the surface `S` (`dim = 2`). -/
  W'_ne_E : W' ≠ E
  W'_ne_S : W' ≠ B.topSubvar
  E_ne_S : E ≠ B.topSubvar
  dim_S : B.dim B.topSubvar = 2
  dim_W' : B.dim W' = 1
  dim_E : B.dim E = 1
  /-- Flag-orbit dimensions `d(S) = 16`, `d(W') = 14`, `d(E) = 14`. -/
  d_S : V.d B.topSubvar = 16
  d_W' : V.d W' = 14
  d_E : V.d E = 14
  /-- Period image dimensions `r(S) = 2`, `r(W') = 1`, `r(E) = 0`. -/
  r_S : P.r B.topSubvar = 2
  r_W' : P.r W' = 1
  r_E : P.r E = 0
  /-- Group-drop strata on `S = Bl_{(x,y)}(C × D)`:
  (1) any proper subvariety `Z` with `d(Z) < 16` lies inside `W'` or `E` and has `d(Z) = 14`
      (no further group drops on either curve);
  (2) any proper subvariety `Z` NOT inside `W'` or `E` has the full generic group `d(Z) = 16`;
  (3) `W'` and `E` have no strict enlargement other than `S`. -/
  drop_strata : ∀ Z, Z ≠ B.topSubvar →
    ((B.le Z W' ∨ B.le Z E) ∧ V.d Z = 14) ∨ V.d Z = 16
  W'_maximal_proper : ∀ U, B.strictLt W' U → U = B.topSubvar
  E_maximal_proper : ∀ U, B.strictLt E U → U = B.topSubvar

/-! ## Section 7.2: Base-Codimension Density Criterion (Theorem 7.2 & Corollary 7.3) -/

/-- Point-level Zariski and complex-analytic topology interface on `S` for Theorem 7.2 and
Corollary 7.3. Cleanly separates the local slice / finite-mapping sufficiency argument
(which uses ZERO arithmetic comparison) from the global finiteness necessity argument. -/
structure DensityTopologyData (B : SubvarietySpace) (V : DefectSystem B)
    (P : PeriodMapSystem B V) where
  /-- Points of `S(C)`. -/
  Point : Type
  /-- Membership of a point in an irreducible subvariety `Z`. -/
  memSubvar : Point → B.Subvar → Prop
  /-- Membership of a point in a proper closed algebraic subset `A`. -/
  memClosed : Point → P.ProperClosed → Prop
  /-- Inclusion compatibility: `Z ⊆ U → memSubvar x Z → memSubvar x U`. -/
  memSubvar_mono : ∀ {x Z U}, B.le Z U → memSubvar x Z → memSubvar x U
  /-- Proper closed containment compatibility. -/
  memClosed_of_inInput : ∀ {x A Z}, B.inInput (P.closedInput A) Z → memSubvar x Z → memClosed x A
  /-- A finite union of proper subvarieties is contained in a single proper closed subset `A`
  (since `S` is irreducible). -/
  finite_proper_union_closed : ∀ (F : Finset B.Subvar),
    (∀ Z ∈ F, Z ≠ B.topSubvar) →
    ∃ A : P.ProperClosed, ∀ Z ∈ F, ∀ x, memSubvar x Z → memClosed x A
  /-- Union of two proper closed algebraic subsets is a proper closed algebraic subset
  (irreducibility of `S`). -/
  union_properClosed : P.ProperClosed → P.ProperClosed → P.ProperClosed
  memClosed_union : ∀ A₁ A₂ x, memClosed x (union_properClosed A₁ A₂) ↔
    memClosed x A₁ ∨ memClosed x A₂
  /-- Nonempty complex-analytic open sets on `S` (for the pure-variation assertion). -/
  AnalyticOpen : Type
  memOpen : Point → AnalyticOpen → Prop
  /-- Removing a proper closed algebraic subset from a nonempty analytic open still contains
  points (in fact a nonempty analytic open). -/
  open_diff_closed_nonempty : ∀ (U : AnalyticOpen) (A : P.ProperClosed),
    ∃ (U' : AnalyticOpen), ∀ x, memOpen x U' → memOpen x U ∧ ¬ memClosed x A

namespace DensityTopologyData

/-- Full Hodge locus `HL(S)`: points lying on some strict special subvariety `Z`. -/
def InFullHodgeLocus {B : SubvarietySpace} {V : DefectSystem B} {P : PeriodMapSystem B V}
    (T : DensityTopologyData B V P) (x : T.Point) : Prop :=
  ∃ Z, P.IsStrictSpecial Z ∧ T.memSubvar x Z

/-- Typical Hodge locus `HL_typ(S)`: points lying on some typical strict special `Z`. -/
def InTypicalHodgeLocus {B : SubvarietySpace} {V : DefectSystem B} {P : PeriodMapSystem B V}
    (T : DensityTopologyData B V P) (SingLoc : P.ProperClosed) (x : T.Point) : Prop :=
  ∃ Z, P.IsTypical SingLoc Z ∧ T.memSubvar x Z

/-- A subset `E ⊆ S(C)` is Zariski dense if it is not contained in any proper closed
algebraic subset `A ⊊ S`. -/
def IsZariskiDense {B : SubvarietySpace} {V : DefectSystem B} {P : PeriodMapSystem B V}
    (T : DensityTopologyData B V P) (E : T.Point → Prop) : Prop :=
  ∀ A : P.ProperClosed, ∃ x, E x ∧ ¬ T.memClosed x A

/-- A subset `E ⊆ S(C)` is dense in the complex-analytic topology if it meets every
nonempty analytic open set. -/
def IsAnalyticDense {B : SubvarietySpace} {V : DefectSystem B} {P : PeriodMapSystem B V}
    (T : DensityTopologyData B V P) (E : T.Point → Prop) : Prop :=
  ∀ U : T.AnalyticOpen, ∃ x, E x ∧ T.memOpen x U

end DensityTopologyData

/-- Local incidence, rational avoidance, and translated-tensor detection data for `(3) => (1)`
in Theorem 7.2. Explicitly requires NO arithmetic comparison or finiteness hypotheses,
restricts the finite surjective incidence map to a shrunk local neighborhood `N` of the
identity in `G(C)` (varying with `(Z, A)`), and does NOT mention `InFullHodgeLocus` or
`IsStrictSpecial` in its outputs. -/
structure LocalSliceSufficiencyData (B : SubvarietySpace) (V : DefectSystem B)
    (P : PeriodMapSystem B V) (T : DensityTopologyData B V P) where
  /-- Ambient generic Mumford--Tate group `G(C)`. -/
  GroupElem : Type
  /-- Rational elements `G(Q) ⊆ G(C)`. -/
  IsRational : GroupElem → Prop
  /-- Shrunk local open neighborhoods of the identity in `G(C)` where the finite projection
  `I → G(C)` is surjective. -/
  LocalNbhd : Type
  memNbhd : GroupElem → LocalNbhd → Prop
  /-- Proper complex-analytic germs/subsets in `G(C)`. -/
  ProperAnalyticInG : Type
  memBadG : GroupElem → ProperAnalyticInG → Prop
  /-- Density of `G(Q)` near the identity in `G(R)°` and real-form non-containment: inside
  every local neighborhood `N` of `1 ∈ G(C)`, no proper complex-analytic germ contains all
  rational elements of `N`. -/
  rational_in_nbhd_avoiding : ∀ (N : LocalNbhd) (B_G : ProperAnalyticInG),
    ∃ g : GroupElem, IsRational g ∧ memNbhd g N ∧ ¬ memBadG g B_G
  /-- Local transverse `c`-dimensional slice `L` and finite surjective incidence projection
  `I = {(s, g) : g⁻¹ F(s) ∈ D_H} → N ⊆ G(C)` when `dim S - dim Z = d(S) - d(Z)`:
  for any proper closed `A ⊊ S`, there exist a shrunk neighborhood `N` of `1 ∈ G(C)`, a
  proper analytic bad image `badImg` of `I|_{A ∩ L}`, and a local solution lift
  `sol : (g : GroupElem) → memNbhd g N → T.Point` avoiding `A` whenever `g ∉ badImg`, and
  detecting a proper Hodge-group drop `d(W) < d(S)` at `sol g hg` whenever `g` is rational. -/
  incidence_of_eq_defect :
    ∀ (Z : B.Subvar), P.IsStrictSpecial Z → V.e Z = V.e B.topSubvar →
    ∀ (A : P.ProperClosed),
      ∃ (N : LocalNbhd) (badImg : ProperAnalyticInG)
        (sol : (g : GroupElem) → memNbhd g N → T.Point),
        (∀ g (hg : memNbhd g N), ¬ memBadG g badImg → ¬ T.memClosed (sol g hg) A) ∧
        (∀ g (hg : memNbhd g N), IsRational g →
          ∃ W : B.Subvar, V.d W < V.d B.topSubvar ∧ T.memSubvar (sol g hg) W)

/-- Real-analytic incidence submersion and path-lifting data for the pure-variation
complex-analytic density assertion in Theorem 7.2(c). Does NOT mention `InFullHodgeLocus` or
`IsStrictSpecial` in its outputs; derives strict special containment from `d(W) < d(S)`. -/
structure PureAnalyticDensityData (B : SubvarietySpace) (V : DefectSystem B)
    (P : PeriodMapSystem B V) (T : DensityTopologyData B V P) where
  /-- Ambient real group `G(R)°`. -/
  RealGroupElem : Type
  /-- Rational elements `G(Q) ∩ G(R)°`. -/
  IsRational : RealGroupElem → Prop
  /-- Nonempty open subsets of `G(R)°`. -/
  GroupOpen : Type
  memGroupOpen : RealGroupElem → GroupOpen → Prop
  /-- Rational points are dense in `G(R)°`. -/
  rational_in_open : ∀ O : GroupOpen, ∃ g : RealGroupElem, IsRational g ∧ memGroupOpen g O
  /-- Real-analytic incidence submersion and path lifting on the universal cover `S̃`:
  given `Z` with `e(Z) = e(S)` and any nonempty analytic open `U` of `S`, the group projection
  on the incidence over `U` contains a nonempty open `O ⊆ G(R)°`, every `g ∈ O` has a preimage
  point `s ∈ U`, and rational `g` detects a proper Hodge-group drop `d(W) < d(S)` at `s`. -/
  real_incidence_open :
    ∀ (Z : B.Subvar), P.IsStrictSpecial Z → V.e Z = V.e B.topSubvar →
    ∀ (U : T.AnalyticOpen),
      ∃ (O : GroupOpen) (sol : (g : RealGroupElem) → memGroupOpen g O → T.Point),
        (∀ g (hg : memGroupOpen g O), T.memOpen (sol g hg) U) ∧
        (∀ g (hg : memGroupOpen g O), IsRational g →
          ∃ W : B.Subvar, V.d W < V.d B.topSubvar ∧ T.memSubvar (sol g hg) W)

/-- Smooth image-intersection component data for Corollary 7.3(b): uses BBT/Khelifa dominant
factorization + image slice on a shrunk local neighborhood `N ⊆ G(C)` + rational avoidance +
preimage lift, without mentioning `InFullHodgeLocus` or `IsStrictSpecial` in its outputs. -/
structure ImageIntersectionSliceData (B : SubvarietySpace) (V : DefectSystem B)
    (P : PeriodMapSystem B V) (T : DensityTopologyData B V P) where
  /-- Ambient generic Mumford--Tate group `G(C)`. -/
  GroupElem : Type
  IsRational : GroupElem → Prop
  LocalNbhd : Type
  memNbhd : GroupElem → LocalNbhd → Prop
  ProperAnalyticInG : Type
  memBadG : GroupElem → ProperAnalyticInG → Prop
  rational_in_nbhd_avoiding : ∀ (N : LocalNbhd) (B_G : ProperAnalyticInG),
    ∃ g : GroupElem, IsRational g ∧ memNbhd g N ∧ ¬ memBadG g B_G
  /-- Predicate that at a smooth point of the period image, the special image germ of `Z`
  is a component of the intersection with its Hodge subdomain of expected codimension
  `c = d(S) - d(Z)`. -/
  IsExpectedImageComponent : B.Subvar → Prop
  /-- Image-slice incidence + BBT/Khelifa dominant algebraic factorization on a shrunk
  neighborhood `N`: for any proper closed `A ⊊ S`, the complement of the dense open inside
  `p(S \ A)` induces a proper bad analytic set `badImg` in `G(C)`; every `g ∈ N \ badImg`
  lifts to a preimage point `s ∉ A`, and rational `g` forces a proper Mumford--Tate drop
  `d(W) < d(S)` at `s` (changes of marking in the quotient are rational). -/
  image_incidence :
    ∀ (Z : B.Subvar), P.IsStrictSpecial Z → IsExpectedImageComponent Z →
    ∀ (A : P.ProperClosed),
      ∃ (N : LocalNbhd) (badImg : ProperAnalyticInG)
        (sol : (g : GroupElem) → memNbhd g N → T.Point),
        (∀ g (hg : memNbhd g N), ¬ memBadG g badImg → ¬ T.memClosed (sol g hg) A) ∧
        (∀ g (hg : memNbhd g N), IsRational g →
          ∃ W : B.Subvar, V.d W < V.d B.topSubvar ∧ T.memSubvar (sol g hg) W)

end MixedHodgeZP
