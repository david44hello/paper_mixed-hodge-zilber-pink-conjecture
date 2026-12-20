-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Core Definitions for Mixed Hodge Zilber--Pink

Definitions for the Tannakian Mumford--Tate convention (Section 1.2), flag-orbit and
period defects (Sections 1.1, 2, 6), fiber-power common-section combinatorics
(Sections 2.3 and 5), arithmetic path-geometric triples (Section 2), pure adjoint
lifting (Section 3), generator realization for mixed extensions (Section 4), and
atypical Hodge loci (Section 6).
-/

@[expose] public section

namespace MixedHodgeZP

/-! ## Section 1.2: Tannakian Mumford--Tate Convention and Rank-2 Example -/

/-- Abstract setup for the Section 1.2 Tannakian criterion comparing the Tannakian
Mumford--Tate group `M` with the untwisted rational-tensor pointwise stabilizer `P`.
Splits the hard direction (`preservesWeight P → P ≤ M`) into its constituent steps:
Chevalley line defining `M`, weight-zero line preservation by `P`, weight-compensating
`P`-lines from quasi-affineness of `GL / P`, and tensor-product cancellation. -/
structure TannakianCriterionData where
  /-- Ambient general linear group type. -/
  GL : Type
  [groupGL : Group GL]
  /-- Tannakian Mumford--Tate group `M`. -/
  M : Subgroup GL
  /-- Untwisted pointwise stabilizer `P` of all rational Hodge vectors in `V, V^vee` tensors. -/
  P : Subgroup GL
  /-- Predicate expressing that a subgroup preserves the weight filtration `W_*` of `V`. -/
  preservesWeight : Subgroup GL → Prop
  /-- Rational rank-one Hodge substructures (hence Tate) in finite sums of tensor
  constructions on `V, V^vee`. -/
  LineRep : Type
  /-- Weight of a rank-one Hodge substructure (Tate weight). -/
  lineWeight : LineRep → ℤ
  /-- Tensor product of rational Hodge lines (additive on weights). -/
  tensorLine : LineRep → LineRep → LineRep
  lineWeight_tensor : ∀ A B, lineWeight (tensorLine A B) = lineWeight A + lineWeight B
  /-- Positive tensor power `A^{⊗ n}` of a rational Hodge line (scales weight by `n`). -/
  powLine : ℕ → LineRep → LineRep
  lineWeight_pow : ∀ n A, lineWeight (powLine n A) = (n : ℤ) * lineWeight A
  /-- Predicate that a subgroup preserves a rational Hodge line. -/
  preservesLine : Subgroup GL → LineRep → Prop
  /-- Rational Chevalley line defining `M`: a subgroup lies in `M` iff it preserves `chevalleyLine`. -/
  chevalleyLine : LineRep
  le_M_iff_preserves_chevalley : ∀ H : Subgroup GL, H ≤ M ↔ preservesLine H chevalleyLine
  /-- Tensor cancellation for line preservation: if `H` preserves `B` and `A ⊗ B`, then `H` preserves `A`. -/
  preserves_of_tensor : ∀ H A B, preservesLine H B → preservesLine H (tensorLine A B) → preservesLine H A
  /-- Preservation descends from any positive tensor power `A^{⊗ n}` (`n > 0`) to `A`. -/
  preserves_of_pow : ∀ H n A, 0 < n → preservesLine H (powLine n A) → preservesLine H A
  /-- The Tannakian group always lies inside the untwisted pointwise stabilizer. -/
  M_le_P : M ≤ P
  /-- The Tannakian group preserves the weight filtration. -/
  M_preservesWeight : preservesWeight M
  /-- Any rational Hodge line of weight zero has a generator fixed pointwise by `P`, hence preserved by `P`. -/
  P_preserves_weight_zero : ∀ L, lineWeight L = 0 → preservesLine P L
  /-- Positive-power weight-compensating `P`-line construction (Section 1.2: from
  `preservesWeight P`, determinant of a nonzero-weight step `W_i`, and quasi-affineness of
  `GL / P`): if `P` preserves `W_*`, then for every rational Hodge line `A` there exist a
  positive integer `n > 0` and a `P`-preserved rational Hodge line `B` such that
  `n * lineWeight A + lineWeight B = 0`. -/
  weight_compensating_line : preservesWeight P →
    ∀ A : LineRep, ∃ (n : ℕ) (B : LineRep),
      0 < n ∧ preservesLine P B ∧ (n : ℤ) * lineWeight A + lineWeight B = 0

attribute [instance] TannakianCriterionData.groupGL

/-- Concrete `2 × 2` rational diagonal generator `diag(1, -1)` in `sl_2(Q)`. -/
def diagGenQ : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, 0; 0, -1]

/-- Concrete `2 × 2` rational upper root element `E_{12}` in `sl_2(Q)`. -/
def upperRootQ : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 0, 0]

/-- Upper unipotent matrix `u(α) = [[1, α], [0, 1]]` over `C` for a real parameter `α`. -/
noncomputable def upperUnipC (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (α : ℂ); 0, 1]

/-- Inverse upper unipotent matrix `u(-α) = [[1, -α], [0, 1]]` over `C`. -/
noncomputable def upperUnipInvC (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -(α : ℂ); 0, 1]

/-- Conjugated diagonal generator `u(α) * diag(1, -1) * u(-α)` over `C`. -/
noncomputable def conjDiagC (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  upperUnipC α * diagGenQ.map (algebraMap ℚ ℂ) * upperUnipInvC α

/-- A matrix `M` over `C` lies in the `C`-span of a `Q`-submodule `L` of `2 × 2` rational matrices
when it is a finite `C`-linear combination of matrices from `L`. -/
def InComplexSpan (L : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℚ),
    (∀ i, A i ∈ L) ∧ M = ∑ i : Fin n, c i • (A i).map (algebraMap ℚ ℂ)

/-- An element of `SL_2(Q)` preserves the weight line `W_{-2} = Q e_1` iff its `(1, 0)` entry is `0`
(i.e. it lies in the upper triangular Borel subgroup). -/
def sl2PreservesWeightLine (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0

/-! ## Sections 1.1 & 2: Subvarieties, Defects, and Optima -/

/-- Ambient base variety `S` represented by its nonempty irreducible **closed** subvarieties
`Subvar` (ambient closure representatives, following Section 2: a nonempty irreducible
relatively closed subset of a locally closed input `X ⊆ S` is represented uniquely by its
closure `Z` in `S`, meeting `X` and contained in `closure(X)`, recovered as `Z ∩ X`).
Ordering closed irreducible representatives by inclusion makes strict inclusion strictly
increase dimension and allows Chow forms of projective closures to decode independently of `X`. -/
structure SubvarietySpace where
  /-- Type of nonempty irreducible closed ambient subvarieties of `S` (closure representatives). -/
  Subvar : Type
  /-- Type of locally closed inputs `X ⊆ S`. -/
  Input : Type
  /-- Ambient dimension `dim S`. -/
  ambientDim : ℕ
  /-- The full ambient base as a subvariety. -/
  topSubvar : Subvar
  /-- The full ambient base as an input. -/
  topInput : Input
  /-- Inclusion relation `Z ⊆ U` on irreducible subvarieties. -/
  le : Subvar → Subvar → Prop
  /-- Dimension `dim Z`. -/
  dim : Subvar → ℕ
  /-- Projective closure degree `deg Z ≥ 1`. -/
  deg : Subvar → ℕ
  /-- Predicate `Z` is relatively closed in `X` (and contained in `X`). -/
  inInput : Input → Subvar → Prop
  /-- Reflexivity of inclusion. -/
  le_refl : ∀ Z, le Z Z
  /-- Transitivity of inclusion. -/
  le_trans : ∀ {Z₁ Z₂ Z₃}, le Z₁ Z₂ → le Z₂ Z₃ → le Z₁ Z₃
  /-- Antisymmetry of inclusion. -/
  le_antisymm : ∀ {Z₁ Z₂}, le Z₁ Z₂ → le Z₂ Z₁ → Z₁ = Z₂
  /-- Every subvariety lies in the ambient base. -/
  le_top : ∀ Z, le Z topSubvar
  /-- The ambient base has dimension `ambientDim`. -/
  dim_top : dim topSubvar = ambientDim
  /-- Strict inclusion strictly increases dimension. -/
  dim_lt_of_strict : ∀ {Z U}, le Z U → Z ≠ U → dim Z < dim U
  /-- Dimension is bounded by `ambientDim`. -/
  dim_le_ambient : ∀ Z, dim Z ≤ ambientDim
  /-- Every irreducible subvariety has degree at least `1`. -/
  one_le_deg : ∀ Z, 1 ≤ deg Z
  /-- Every subvariety is contained in the full ambient input `topInput`. -/
  inInput_top : ∀ Z, inInput topInput Z

namespace SubvarietySpace

/-- Strict inclusion `Z ⊊ U`. -/
def strictLt (B : SubvarietySpace) (Z U : B.Subvar) : Prop :=
  B.le Z U ∧ Z ≠ U

/-- Non-strict monotonicity of dimension. -/
theorem dim_le_of_le (B : SubvarietySpace) {Z U : B.Subvar} (h : B.le Z U) :
    B.dim Z ≤ B.dim U := by
  by_cases hEq : Z = U
  · rw [hEq]
  · exact Nat.le_of_lt (B.dim_lt_of_strict h hEq)

end SubvarietySpace

/-- A defect system assigns a nonnegative flag-orbit dimension `d(Z)` (monotone under inclusion)
to every irreducible subvariety of `B`, defining the base defect `e(Z) = d(Z) - dim(Z)`. -/
structure DefectSystem (B : SubvarietySpace) where
  /-- Complex flag-orbit dimension `d(Z) = dim M_Z(C) F_z`. -/
  d : B.Subvar → ℕ
  /-- Monotonicity under restriction/inclusion: `Z ⊆ U → d(Z) ≤ d(U)`. -/
  d_mono : ∀ {Z U}, B.le Z U → d Z ≤ d U

namespace DefectSystem

/-- Base defect `e(Z) = d(Z) - dim(Z)` in `ℤ`. -/
def e {B : SubvarietySpace} (V : DefectSystem B) (Z : B.Subvar) : ℤ :=
  (V.d Z : ℤ) - (B.dim Z : ℤ)

/-- `Z` is an `e`-optimum of `X` if `Z` is relatively closed in `X` and every strict
irreducible relatively closed enlargement `U` in `X` has strictly greater base defect. -/
def IsEOptimum {B : SubvarietySpace} (V : DefectSystem B) (X : B.Input) (Z : B.Subvar) : Prop :=
  B.inInput X Z ∧ ∀ U, B.inInput X U → B.strictLt Z U → V.e Z < V.e U

/-- Set of all `e`-optima of `X`. -/
def EOptima {B : SubvarietySpace} (V : DefectSystem B) (X : B.Input) : Set B.Subvar :=
  { Z | V.IsEOptimum X Z }

end DefectSystem

/-! ## Section 2: Lemma 2.1 (Increment Monotonicity and Subquotient Optimality) -/

/-- Data for Lemma 2.1: two admissible graded-polarizable variations `V, U` and their direct sum
`V ⊕ U` on `B`, together with a dominant morphism `pullback` from another base `B'`. -/
structure IncrementData where
  /-- Base variety `B`. -/
  B : SubvarietySpace
  /-- Secondary base variety `B'` for dominant pullback comparison. -/
  B' : SubvarietySpace
  /-- Variation `V` on `B`. -/
  V : DefectSystem B
  /-- Variation `U` on `B`. -/
  U : DefectSystem B
  /-- Direct sum variation `V ⊕ U` on `B`. -/
  VU : DefectSystem B
  /-- Pullback variation `V'` on `B'`. -/
  V' : DefectSystem B'
  /-- Pullback direct sum `(V ⊕ U)'` on `B'`. -/
  VU' : DefectSystem B'
  /-- Dominant pullback correspondence between subvarieties of `B'` and `B`. -/
  domImage : B'.Subvar → B.Subvar
  /-- Dimension of `F^0`-quotient of the Lie kernel `ker(m_{V ⊕ U} → m_V)` at `Z`. -/
  kerOrbitDim : B.Subvar → ℕ
  /-- Strictness of the surjection `m_{V ⊕ U} → m_V`: `d_{V ⊕ U}(Z) = d_V(Z) + kerOrbitDim(Z)`. -/
  d_VU_eq : ∀ Z, VU.d Z = V.d Z + kerOrbitDim Z
  /-- Specialization gives a subspace of the Lie kernel with induced filtration:
  `Z ⊆ Z' → kerOrbitDim Z ≤ kerOrbitDim Z'`. -/
  kerOrbitDim_mono : ∀ {Z Z'}, B.le Z Z' → kerOrbitDim Z ≤ kerOrbitDim Z'
  /-- Marked points on the smooth branch of `Z` and flag-orbit dimension `dim M_Z(C) F_z` at `z`. -/
  MarkedPoint : B.Subvar → Type
  pointOrbitDim : ∀ Z, MarkedPoint Z → ℕ
  /-- Constancy of the flag-orbit dimension along the marked smooth branch (OAI Lemma 6.2). -/
  branch_constancy : ∀ Z (z : MarkedPoint Z), pointOrbitDim Z z = V.d Z
  /-- Invariance of `d_V` under dominant pullback. -/
  d_V_pullback : ∀ Z', V'.d Z' = V.d (domImage Z')
  /-- Invariance of `d_{V ⊕ U}` under dominant pullback. -/
  d_VU_pullback : ∀ Z', VU'.d Z' = VU.d (domImage Z')

/-! ## Sections 2.3 and 5: Abstract Fiber-Power Common-Section Framework -/

/-- Combinatorial data for the fiber-power common-section argument of Section 2.3 (parameter
families `R_m` over `R_0 = A^t`) and Section 5 (adjoining a constant mixed Hodge structure `C`).
In Section 2.3, `slack = 0`, `m = t + 1`, and `dim0 T ≤ t`.
In Section 5, `t = 0`, `slack = d(C)`, `m = d(C) + 1`, and `dim0 T = 0`. -/
structure FiberPowerCoreData where
  /-- Type of irreducible subvarieties on the target fiber `X_b`. -/
  SubV : Type
  /-- Type of optima `T` on the `m`-fold fiber power `R_m`. -/
  OptM : Type
  /-- Finite list of optima `O(R_m)` on the `m`-fold fiber power. -/
  optList : Finset OptM
  /-- Number of fiber-power slots `m`. -/
  m : ℕ
  /-- Parameter base dimension upper bound `t` (with `dim0 T ≤ t`). -/
  t : ℕ
  /-- Extra defect slack `slack` (`0` in Section 2.3; `d(C)` in Lemma 5.1). -/
  slack : ℕ
  /-- Fiber-power count exceeds parameter dimension plus slack: `t + slack < m`. -/
  hm : t + slack < m
  /-- Dimension `dim Z` of a subvariety on the fiber `X_b`. -/
  dimV : SubV → ℕ
  /-- Projective degree `deg Z ≥ 1` on the fiber `X_b`. -/
  degV : SubV → ℕ
  /-- Every fiber subvariety has degree at least `1`. -/
  one_le_degV : ∀ Z, 1 ≤ degV Z
  /-- Segre degree `deg T` of an optimum on `R_m`. -/
  degM : OptM → ℕ
  /-- Base projection dimension `dim T_0` of `T ∈ O(R_m)`. -/
  dim0 : OptM → ℕ
  /-- Base projection dimension is bounded by `t`. -/
  dim0_le_t : ∀ T ∈ optList, dim0 T ≤ t
  /-- Predicate: `Z` is captured as a component of some fiber `T_i(prefix)` of `T ∈ optList`
  at step `i` for prefix `pref : Fin i → SubV`. -/
  captured : ∀ (i : Fin m), (Fin i.val → SubV) → OptM → SubV → Prop
  /-- Segre projection and linear section degree bound: for any step `i`, prefix `pref`,
  optimum `T ∈ optList`, and finite set `L` of optima on `X_b`, the total degree of elements
  of `L` captured by `T` at `(i, pref)` is at most `degM T`. -/
  capture_deg_bound : ∀ (i : Fin m) (pref : Fin i.val → SubV) (T : OptM),
    T ∈ optList → ∀ (L : Finset SubV),
      (∀ Z ∈ L, captured i pref T Z) → ∑ Z ∈ L, degV Z ≤ degM T
  /-- Predicate selecting the target subvarieties on `X_b` (the `e`-optima of `X_b` in
  Section 2.3, or the `(V ⊕ C)`-optima of `X` in Lemma 5.1). -/
  isTarget : SubV → Prop
  /-- Enlargement witness when all `m` steps succeed in finding uncaptured target subvarieties
  `Z_i ∈ L`: there exists `T ∈ optList` together with projection dimensions
  `dimT : Fin (m + 1) → ℤ` (starting at `dim0 T`) and defect increments `dT, dP : Fin (m + 1) → ℤ`
  such that (i) comparing `T` and `P_m` at the total defect satisfies
  `(dT m - dimT m) ≤ (dP m - ∑ i, dimV (Z i)) + slack`,
  (ii) at the root `dP 0 ≤ dT 0`, and
  (iii) at every step `i : Fin m`,
  `(dT (i+1) - dT i) - (dP (i+1) - dP i) ≥ 1 + dimT (i+1) - dimT i - dimV (Z i)`. -/
  enlarge_of_uncaptured :
    ∀ (L : Finset SubV) (Z : Fin m → SubV),
      (∀ W ∈ L, isTarget W) →
      (∀ i : Fin m, Z i ∈ L) →
      (∀ i : Fin m, ∀ T ∈ optList, ¬ captured i (fun j => Z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) T (Z i)) →
      ∃ T ∈ optList, ∃ (dimT dT dP : Fin (m + 1) → ℤ),
        dimT 0 = (dim0 T : ℤ) ∧
        dP 0 ≤ dT 0 ∧
        (dT ⟨m, Nat.lt_succ_self m⟩ - dimT ⟨m, Nat.lt_succ_self m⟩) ≤
          (dP ⟨m, Nat.lt_succ_self m⟩ - ∑ i : Fin m, (dimV (Z i) : ℤ)) + (slack : ℤ) ∧
        ∀ i : Fin m,
          (dT i.succ - dT i.castSucc) - (dP i.succ - dP i.castSucc) ≥
            1 + (dimT i.succ - dimT i.castSucc) - (dimV (Z i) : ℤ)

/-! ## Section 2: Theorem 2.2 (Path-Geometric Triples, Descent, Listing, Recursive Bound) -/

/-- Descent data for Section 2.1 (Equations (2.1) and (2.2)): comparing an irreducible
relatively closed subvariety `Z` in a `k`-input `X` with its `k`-Zariski closure `L` via
the algebraic period map `π : N → L × Flag`. -/
structure ArithmeticDescentData (B : SubvarietySpace) (V : DefectSystem B) where
  /-- Predicate that a locally closed input `X` is defined over `k = Q̄`. -/
  isDefinedOverKInput : B.Input → Prop
  /-- Predicate that a subvariety `Z` is defined over `k = Q̄`. -/
  isDefinedOverK : B.Subvar → Prop
  /-- `k`-Zariski closure `L` of `Z` in `X`. -/
  kClosure : B.Input → B.Subvar → B.Subvar
  /-- The `k`-closure is defined over `k`. -/
  kClosure_definedOverK : ∀ X Z, isDefinedOverKInput X → B.inInput X Z →
    isDefinedOverK (kClosure X Z)
  /-- `Z ⊆ kClosure X Z` and `kClosure X Z` is relatively closed in `X`. -/
  le_kClosure : ∀ X Z, isDefinedOverKInput X → B.inInput X Z →
    B.le Z (kClosure X Z) ∧ B.inInput X (kClosure X Z)
  /-- Equations (2.1)--(2.2) from OAI Theorem 7.6(ii), Maurer--Cartan Lie bracket closure,
  and the differential identity `dF_x(ξ) - η = Ω_p(w) · F(x)`:
  there exist integers `rankPi` (rank of `dπ_p|_{T_p N}`) and `dimPiN` (`dim closure(π(N))`)
  with `d(L) + dim Z ≤ rankPi ≤ dimPiN ≤ dim L + d(Z)`. -/
  diff_rank_bounds : ∀ X Z, isDefinedOverKInput X → B.inInput X Z →
    ∃ rankPi dimPiN : ℕ,
      V.d (kClosure X Z) + B.dim Z ≤ rankPi ∧
      rankPi ≤ dimPiN ∧
      dimPiN ≤ B.dim (kClosure X Z) + V.d Z

/-- Effective coding and OAI finite-precision comparison record for a path-geometric triple
on `B / k` (Section 2.2--2.3, Theorem 2.2). -/
structure PathGeometricSystem where
  /-- Ambient base variety `B_C`. -/
  B : SubvarietySpace
  /-- Joint defect system for the finite list of path-geometric triples. -/
  V : DefectSystem B
  /-- Arithmetic descent data (Section 2.1). -/
  descent : ArithmeticDescentData B V
  /-- Total degree of a locally closed input `X`. -/
  inputDeg : B.Input → ℕ
  /-- Coded `k`-defined locally closed inputs (equations and inequations over `k`). -/
  InputCode : Type
  /-- Coded `k`-defined irreducible subvarieties (Chow forms of projective closures). -/
  SubvarCode : Type
  [inputPrim : Primcodable InputCode]
  [subvarPrim : Primcodable SubvarCode]
  /-- Evaluation of an input code to a `k`-defined locally closed input. -/
  evalInput : InputCode → B.Input
  /-- Evaluation of a subvariety code to an irreducible subvariety. -/
  evalSubvar : SubvarCode → B.Subvar
  /-- Coded inputs are defined over `k`, and every `k`-defined input admits a code. -/
  evalInput_overK : ∀ p, descent.isDefinedOverKInput (evalInput p)
  inputCode_surj : ∀ X, descent.isDefinedOverKInput X → ∃ p : InputCode, evalInput p = X
  /-- Computable candidate enumerator from proof-search Chow bounds (OAI Lemma 7.1 & 4.1)
  returning a duplicate-free finite list of `k`-defined candidate subvarieties inside `X_p`
  containing every `k`-defined `e`-optimum of `X_p`. -/
  candList : InputCode → List SubvarCode
  /-- Computability of `candList`. -/
  candList_computable : Computable candList
  /-- Candidate lists are duplicate-free and represent distinct subvarieties in `X_p`. -/
  candList_nodup : ∀ p, (candList p).Nodup
  candList_inInput : ∀ p c, c ∈ candList p → B.inInput (evalInput p) (evalSubvar c)
  candList_inj : ∀ p c₁ c₂, c₁ ∈ candList p → c₂ ∈ candList p →
    evalSubvar c₁ = evalSubvar c₂ → c₁ = c₂
  /-- Completeness of candidate enumeration for `k`-defined optima (Section 2.2). -/
  candList_complete : ∀ p Z, V.IsEOptimum (evalInput p) Z → descent.isDefinedOverK Z →
    ∃ c ∈ candList p, evalSubvar c = Z
  /-- Computable defect evaluator (OAI Lemma 17.2 and Sections 17.2--17.3). -/
  evalDefectCode : SubvarCode → ℤ
  evalDefectCode_computable : Computable evalDefectCode
  evalDefectCode_spec : ∀ c, evalDefectCode c = V.e (evalSubvar c)
  /-- Computable strict-inclusion test on subvariety codes. -/
  strictLtCode : SubvarCode → SubvarCode → Bool
  strictLtCode_computable : Computable₂ strictLtCode
  strictLtCode_spec : ∀ c₁ c₂, strictLtCode c₁ c₂ = true ↔ B.strictLt (evalSubvar c₁) (evalSubvar c₂)
  /-- Fiber-power instance parameterized directly by `(D, X)` for clean typing without casts. -/
  universalFiberPower : ∀ (D : ℕ) (X : B.Input), inputDeg X ≤ D →
    FiberPowerCoreData
  /-- Identification of subvarieties in `universalFiberPower D X hD` with `e`-optima of `X`. -/
  universalFiberPower_embed : ∀ (D : ℕ) (X : B.Input) (hD : inputDeg X ≤ D),
    B.Subvar ↪ (universalFiberPower D X hD).SubV
  /-- Degree compatibility of the fiber-power embedding. -/
  universalFiberPower_deg : ∀ (D : ℕ) (X : B.Input) (hD : inputDeg X ≤ D) (Z : B.Subvar),
    (universalFiberPower D X hD).degV (universalFiberPower_embed D X hD Z) = B.deg Z
  /-- Target compatibility: every `e`-optimum of `X` is a target of `universalFiberPower`. -/
  universalFiberPower_target : ∀ (D : ℕ) (X : B.Input) (hD : inputDeg X ≤ D) (Z : B.Subvar),
    V.IsEOptimum X Z → (universalFiberPower D X hD).isTarget (universalFiberPower_embed D X hD Z)
  /-- Computable total Segre degree bound `F(D)` computed from `O(R_m)` over `k`. -/
  degreeBoundFn : ℕ → ℕ
  degreeBoundFn_computable : Computable degreeBoundFn
  degreeBoundFn_spec : ∀ (D : ℕ) (X : B.Input) (hD : inputDeg X ≤ D),
    ∑ T ∈ (universalFiberPower D X hD).optList, (universalFiberPower D X hD).degM T ≤
      degreeBoundFn D

attribute [instance] PathGeometricSystem.inputPrim PathGeometricSystem.subvarPrim

/-! ## Section 3: Lemma 3.1 (Spread) and Proposition 3.2 (Matched Anchor) -/

/-- Pure group-theoretic data for the finite-orbit deduction in Lemma 3.1. -/
structure FiniteOrbitLiftData where
  /-- Fundamental group `Γ = π_1(S)`. -/
  Γ : Type
  [groupΓ : Group Γ]
  /-- Finite generating set of `Γ`. -/
  gens : Finset Γ
  /-- `gens` generates `Γ`. -/
  gens_closure : Subgroup.closure (gens : Set Γ) = ⊤
  /-- Parameter group acting by transport on representations. -/
  Param : Type
  /-- Connected semisimple group `H`. -/
  H : Type
  [groupH : Group H]
  /-- Central subgroup `Z(H)` (finite for semisimple `H`). -/
  Z : Type
  [groupZ : Group Z]
  [finiteZ : Finite Z]
  /-- Finite set of outer automorphism classes `Out(H^ad)`. -/
  OutClass : Type
  [finiteOut : Finite OutClass]
  /-- Orbit index of the adjoint representation (finite by AG Sections 6--7). -/
  AdjOrbit : Type
  [finiteAdj : Finite AdjOrbit]
  /-- Rational equivalence classes of representations in the transport orbit. -/
  RepClass : Type
  /-- Map sending each parameter element to the equivalence class of its transported `ρ`. -/
  transported : Param → RepClass
  /-- Classification map sending a parameter element to `(adjClass, outerClass, centerTwist)`
  where `centerTwist : Γ →* Z` measures the difference after inner conjugation. -/
  classify : Param → AdjOrbit × OutClass × (Γ →* Z)
  /-- Two parameters with the same adjoint class, outer class, and center-twist homomorphism
  yield rationally equivalent transported representations (complex equivalence implies rational
  equivalence via linear intertwiner equations). -/
  classify_determines : ∀ p₁ p₂, classify p₁ = classify p₂ → transported p₁ = transported p₂

attribute [instance] FiniteOrbitLiftData.groupΓ FiniteOrbitLiftData.groupH
  FiniteOrbitLiftData.groupZ FiniteOrbitLiftData.finiteZ
  FiniteOrbitLiftData.finiteOut FiniteOrbitLiftData.finiteAdj

/-- Inputs for Lemma 3.1 (spread over `k = Q̄` for a polarizable pure integral variation). -/
structure PureSpreadInputs where
  /-- Type of polarizable pure integral variations on smooth connected quasi-projective bases. -/
  PureVar : Type
  /-- Predicate that a variation extends (after finite étale cover) to the complexification
  of a smooth connected quasi-projective variety over `k = Q̄`. -/
  ExtendsOverK : PureVar → Prop
  /-- Finite-orbit lift data for each non-constant variation (from AG Sections 6--7 finite
  adjoint orbit + André semisimplicity). -/
  orbitData : PureVar → FiniteOrbitLiftData
  /-- Esnault--Kerz Theorem 1.1 `(1) => (3)` + Landesman Theorem 1.1 descent:
  finite transport orbit of the rational local system implies extension over `k`. -/
  ek_landesman_extend : ∀ V : PureVar,
    (Set.range (orbitData V).transported).Finite → ExtendsOverK V

/-- Inputs for Proposition 3.2 (recovering arbitrary pure coefficients from the adjoint
via the matched system `L ⊂ V ⊠ V^vee` on `X^2`). -/
structure MatchedAnchorInputs extends PureSpreadInputs where
  /-- Predicate that `V` (on a dense open after finite étale cover) is a quotient of
  `V_o ⊗ φ^* L` for a constant pure variation `V_o` and an anchor `L` (OAI Def. 6.5). -/
  IsAnchorQuotient : PureVar → Prop
  /-- Predicate that an extended variation over `k` admits the matched anchor system `L` on `X^2`
  satisfying all anchor conditions (arithmetic dyadic lift with punctual purity, descended
  regular singular connection on `H`-frames via Landesman, descended `k`-filtration via
  centralizer cancellation, and cyclic diagonal identity). -/
  HasMatchedAnchor : PureVar → Prop
  /-- AG Propositions 4.1 and 5.1 (adjoint connection and dyadic realization) plus the
  matched-system construction (punctual purity, `H`-torsor descent, filtration cancellation). -/
  build_matched_anchor : ∀ V : PureVar, ExtendsOverK V → HasMatchedAnchor V
  /-- Pullback along `x ↦ (x, o)` and evaluation on `V_o` surjects onto `V` via `Id ∈ D`. -/
  eval_surjection : ∀ V : PureVar, HasMatchedAnchor V → IsAnchorQuotient V

/-! ## Section 4: Lemma 4.1 (Generators) and Proposition 4.2 (Realization of Mixed Extensions) -/

/-- Inputs for Section 4: generators `R^j f_* L(i)` and weight-length induction realizing
arbitrary admissible graded-polarizable integral VMHS as subquotients of finite sums of
generators tensored with arbitrary constant mixed Hodge structures. -/
structure MixedRealizationInputs where
  /-- Type of admissible graded-polarizable integral VMHS (up to dense open & finite étale cover). -/
  VMHS : Type
  /-- Type of generators `R^j f_* L(i)` with relative dimension `j`. -/
  Gen : Type
  /-- Relative dimension of a generator `R^j f_* L(i)`. -/
  relDim : Gen → ℕ
  /-- Top cohomological degree `j` of a generator (equals `relDim g` by definition). -/
  cohomDeg : Gen → ℕ
  cohomDeg_eq_relDim : ∀ g, cohomDeg g = relDim g
  /-- Tensor product of generators (fiber product over `S` + external product of anchors). -/
  tensorGen : Gen → Gen → Gen
  /-- Künneth formula + affine vanishing with local coefficients leaves only top degree
  `cohomDeg g₁ + cohomDeg g₂`. -/
  kunneth_top_deg : ∀ g₁ g₂, cohomDeg (tensorGen g₁ g₂) = cohomDeg g₁ + cohomDeg g₂
  /-- Predicate: finite algebraic data of `gs` spreads out over a smooth integral parameter
  variety over `k` with geometric generic fiber immersed by a locally closed immersion. -/
  HasImmersionSpreadOverK : List Gen → Prop
  /-- Spreading out finite algebraic data and shrinking over `k` (Section 4, Lemma 4.1). -/
  spread_over_k : ∀ gs : List Gen, HasImmersionSpreadOverK gs
  /-- Predicate: a finite list of generators comes by pullback via a locally closed immersion
  (after shrinking) from a joint list of path-geometric triples over `k`. -/
  FromPathGeometric : List Gen → Prop
  /-- OAI Proposition 10.1 (cohomology triples and base change on the spread). -/
  oai_prop_10_1 : ∀ gs : List Gen, HasImmersionSpreadOverK gs → FromPathGeometric gs
  /-- Weight-filtration length of a VMHS (`0` or `1` means pure). -/
  weightLen : VMHS → ℕ
  /-- Predicate that a VMHS (on a connected finite étale cover of a dense open) is a subquotient
  of a finite sum of generators tensored with arbitrary constant mixed Hodge structures. -/
  IsSubquotOfGenConst : VMHS → Prop
  /-- Base case (pure variations, `weightLen V ≤ 1`): Proposition 3.2 with relative dimension `0`. -/
  pure_realize : ∀ V : VMHS, weightLen V ≤ 1 → IsSubquotOfGenConst V
  /-- Weight-graded short exact sequence step: for `weightLen V ≥ 2`, there exist `A, B`
  with `weightLen A < weightLen V` and `weightLen B ≤ 1` (`B` top weight graded piece),
  together with `D = B^vee ⊗ A` and the pullback extension `0 → D → E → Q(0) → 0`. -/
  splitTopWeight : ∀ V : VMHS, 2 ≤ weightLen V →
    ∃ A B D E : VMHS,
      weightLen A < weightLen V ∧
      weightLen B ≤ 1 ∧
      (IsSubquotOfGenConst A → IsSubquotOfGenConst B → IsSubquotOfGenConst D) ∧
      (IsSubquotOfGenConst D → IsSubquotOfGenConst E) ∧
      (IsSubquotOfGenConst E → IsSubquotOfGenConst B → IsSubquotOfGenConst V)

/-! ## Section 5: Lemma 5.1 (Adjoining Constants) and Theorem 5.2 (All Admissible VMHS) -/

/-- Data for Lemma 5.1: adjoining an arbitrary constant mixed Hodge structure `C` with flag-orbit
dimension `dC` to a variation `V` whose powers have finitely many `e`-optima.
Notice that enlargement is stated for `V` alone (`e_V(T) ≤ e_V(P)`), while step increments use
`V ⊕ C`; the proof of Lemma 5.1 combines these with the `0 ≤ d_{V ⊕ C} - d_V ≤ d(C)` bounds
to derive the contradiction `d(C) + 1 ≤ d(C)`. -/
structure AdjoinConstantData where
  /-- Base space `B`. -/
  B : SubvarietySpace
  /-- Input `X` on `B`. -/
  X : B.Input
  /-- Original variation `V` on `B`. -/
  V : DefectSystem B
  /-- Variation `V ⊕ C` with constant MHS `C` adjoined. -/
  VC : DefectSystem B
  /-- Flag-orbit dimension `d(C)` of the constant mixed Hodge structure `C`. -/
  dC : ℕ
  /-- Finite set of `V`-optima `O_V(X^{d(C) + 1})` on the `(d(C) + 1)`-fold power of `X`. -/
  OptV : Type
  optVList : Finset OptV
  /-- Segre degree of each `T ∈ O_V(X^{d(C) + 1})`. -/
  degM : OptV → ℕ
  /-- Capture predicate at step `i : Fin (dC + 1)` for prefix `pref`. -/
  captured : ∀ (i : Fin (dC + 1)), (Fin i.val → B.Subvar) → OptV → B.Subvar → Prop
  /-- Segre projection and linear-section degree bound for each `T ∈ optVList`. -/
  capture_deg_bound : ∀ (i : Fin (dC + 1)) (pref : Fin i.val → B.Subvar) (T : OptV),
    T ∈ optVList → ∀ (L : Finset B.Subvar),
      (∀ Z ∈ L, captured i pref T Z) → ∑ Z ∈ L, B.deg Z ≤ degM T
  /-- When all `m = d(C) + 1` steps pick uncaptured `(V ⊕ C)`-optima `Z_i ∈ L`, enlarging
  `P = ∏ Z_i` to a `V`-optimum `T ∈ optVList` gives:
  (i) `V`-defect inequality `e_V(T) ≤ e_V(P)`,
  (ii) constant-adjoining bounds `0 ≤ d_{V ⊕ C} - d_V ≤ d(C)` on `T` and `P`,
  (iii) root dimension `dimT 0 = 0` and root orbit equality `dP_VC 0 ≤ dT_VC 0`, and
  (iv) step increments for `V ⊕ C` from Lemma 2.1 and fiber dimension inequality. -/
  enlarge_to_V_opt :
    ∀ (L : Finset B.Subvar) (Z : Fin (dC + 1) → B.Subvar),
      (∀ W ∈ L, VC.IsEOptimum X W) →
      (∀ i : Fin (dC + 1), Z i ∈ L) →
      (∀ i : Fin (dC + 1), ∀ T ∈ optVList,
        ¬ captured i (fun j => Z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) T (Z i)) →
      ∃ T ∈ optVList, ∃ (dimT dT_VC dP_VC : Fin (dC + 2) → ℤ) (dT_V dP_V : ℤ),
        dimT 0 = 0 ∧
        dP_VC 0 ≤ dT_VC 0 ∧
        (dT_V - dimT ⟨dC + 1, Nat.lt_succ_self (dC + 1)⟩) ≤
          (dP_V - ∑ i : Fin (dC + 1), (B.dim (Z i) : ℤ)) ∧
        dT_V ≤ dT_VC ⟨dC + 1, Nat.lt_succ_self (dC + 1)⟩ ∧
        dT_VC ⟨dC + 1, Nat.lt_succ_self (dC + 1)⟩ ≤ dT_V + (dC : ℤ) ∧
        dP_V ≤ dP_VC ⟨dC + 1, Nat.lt_succ_self (dC + 1)⟩ ∧
        dP_VC ⟨dC + 1, Nat.lt_succ_self (dC + 1)⟩ ≤ dP_V + (dC : ℤ) ∧
        ∀ i : Fin (dC + 1),
          (dT_VC i.succ - dT_VC i.castSucc) - (dP_VC i.succ - dP_VC i.castSucc) ≥
            1 + (dimT i.succ - dimT i.castSucc) - (B.dim (Z i) : ℤ)

/-- Stratification and realization data for Theorem 5.2 (finiteness and uniform degree bound
for every admissible graded-polarizable integral VMHS on a smooth quasi-projective base). -/
structure GeneralVMHSData where
  /-- Ambient base variety `S` and its subvarieties. -/
  B : SubvarietySpace
  /-- Admissible graded-polarizable integral variation `V` on `S`. -/
  V : DefectSystem B
  /-- Input total degree function. -/
  inputDeg : B.Input → ℕ
  /-- Noetherian stratification induction family: for any smooth locally closed stratum `Y`
  of dimension `dimStratum Y ≤ B.ambientDim`, we track optima on `Y`. -/
  Stratum : Type
  dimStratum : Stratum → ℕ
  topStratum : Stratum
  dim_topStratum : dimStratum topStratum = B.ambientDim
  /-- Predicate that a subvariety `Z` of `X` has generic point in stratum `Y`. -/
  inStratum : Stratum → B.Input → B.Subvar → Prop
  /-- Every `e`-optimum of `X` has generic point in `topStratum`. -/
  opt_in_topStratum : ∀ X Z, V.IsEOptimum X Z → inStratum topStratum X Z
  /-- On every stratum `Y`, Proposition 4.2 + Lemma 4.1 + Theorem 2.2 + Lemma 5.1 + Lemma 2.1
  + finite étale descent give a dense open `U ⊆ Y` with finitely many optima meeting `U`,
  and a finite smooth stratification of the complement `Y \ U` by strata of strictly smaller
  dimension. -/
  stratum_decomp : ∀ (Y : Stratum) (X : B.Input),
    ∃ (openOpts : Set B.Subvar) (compStrata : Finset Stratum),
      openOpts.Finite ∧
      (∀ Y' ∈ compStrata, dimStratum Y' < dimStratum Y) ∧
      ∀ Z, V.IsEOptimum X Z → inStratum Y X Z →
        Z ∈ openOpts ∨ ∃ Y' ∈ compStrata, inStratum Y' X Z
  /-- Once finiteness holds on the incidence family `R_m` over `R_0 = A^t` (Section 2.3),
  each degree bound `D` supplies a `FiberPowerCoreData` instance for inputs of degree `≤ D`. -/
  incidenceFiberPower : ∀ (D : ℕ) (X : B.Input), inputDeg X ≤ D →
    (∀ X', (V.EOptima X').Finite) →
    Σ fp : FiberPowerCoreData,
      { emb : B.Subvar ↪ fp.SubV //
        (∀ Z, fp.degV (emb Z) = B.deg Z) ∧
        (∀ Z, V.IsEOptimum X Z → fp.isTarget (emb Z)) }
  /-- The incidence fiber-power total Segre degree bound depends only on `D` (not on `X`). -/
  incidenceDegBound : ℕ → ℕ
  incidenceDegBound_spec : ∀ (D : ℕ) (X : B.Input) (hD : inputDeg X ≤ D)
    (hfin : ∀ X', (V.EOptima X').Finite),
    ∑ T ∈ (incidenceFiberPower D X hD hfin).1.optList,
      (incidenceFiberPower D X hD hfin).1.degM T ≤ incidenceDegBound D

/-! ## Section 6: Period Map, Strict Special Subvarieties, and Atypical Locus -/

/-- Period map structure extending a defect system on `S` (Section 6). -/
structure PeriodMapSystem (B : SubvarietySpace) (V : DefectSystem B) where
  /-- Period image dimension `r(Z) = dim closure(p(Z))`. -/
  r : B.Subvar → ℕ
  /-- Monotonicity of period image dimension. -/
  r_mono : ∀ {Z U}, B.le Z U → r Z ≤ r U
  /-- `r(Z) ≤ dim(Z)` (image dimension is at most source dimension). -/
  r_le_dim : ∀ Z, r Z ≤ B.dim Z
  /-- Strict special subvariety predicate (proper irreducible closed `Z`, maximal for `M_Z`). -/
  IsStrictSpecial : B.Subvar → Prop
  /-- Every strict special subvariety is proper (`Z ≠ topSubvar`). -/
  strictSpecial_ne_top : ∀ {Z}, IsStrictSpecial Z → Z ≠ B.topSubvar
  /-- Non-special strict enlargement property (forward direction only): if a proper `Y` is NOT
  strict special, there is a strictly larger `U` with the same generic group (`d U = d Y`).
  The converse (`IsStrictSpecial Z → ∀ U, Z ⊊ U → d Z < d U`) follows from Lemma 6.2. -/
  not_strictSpecial_imp : ∀ {Y}, Y ≠ B.topSubvar →
    ¬ IsStrictSpecial Y → ∃ U, B.strictLt Y U ∧ V.d U = V.d Y
  /-- Period fiber comparison (Lemma 6.1): for any `Z ⊊ U` inside `X`, there exists a component
  `W` of `U ∩ p^{-1}(closure(p(Z)))` containing `Z` inside `X` with `r W = r Z` and `d W = d Z`,
  and if `W = Z` then the fiber dimension inequality holds: `dim Z - r Z ≥ dim U - r U`. -/
  period_fiber_component : ∀ {X Z U}, B.inInput X Z → B.inInput X U → B.strictLt Z U →
    ∃ W, B.inInput X W ∧ B.le Z W ∧ B.le W U ∧ r W = r Z ∧ V.d W = V.d Z ∧
      (W = Z → (B.dim U : ℤ) - (r U : ℤ) ≤ (B.dim Z : ℤ) - (r Z : ℤ))
  /-- Reduced analytic germs at a very general smooth point `z ∈ Z` (Lemma 6.2). -/
  Germ : Type
  germLe : Germ → Germ → Prop
  germLe_antisymm : ∀ {g₁ g₂}, germLe g₁ g₂ → germLe g₂ g₁ → g₁ = g₂
  /-- Reduced germ `(Z, z)` of `Z` at `z`. -/
  subvarGerm : B.Subvar → Germ
  /-- Reduced inverse-image germ of the flag orbit `M_Z(C) F(z)` at `z`. -/
  flagOrbitGerm : B.Subvar → Germ
  /-- Conjugacy of Deligne cocharacters on a marked branch (OAI Lemma 6.2):
  `(Z, z) ⊆ F^{-1}(M_Z(C) F(z))`. -/
  subvar_le_orbitGerm : ∀ Z, germLe (subvarGerm Z) (flagOrbitGerm Z)
  /-- Detecting rational Hodge tensors (OAI Lemma 6.1) + BPS algebraicity + specialness:
  every irreducible branch of `F^{-1}(M_Z(C) F(z))` has image equal to `Z`. -/
  orbitGerm_le_subvar : ∀ {Z}, IsStrictSpecial Z → germLe (flagOrbitGerm Z) (subvarGerm Z)
  /-- Smooth orbit codimension of `M_Z(C) F(z)` inside `M_U(C) F(z)`. -/
  orbitCodim : B.Subvar → B.Subvar → ℕ
  /-- Smooth orbit codimension equals `d(U) - d(Z)` whenever `Z ⊆ U`. -/
  orbitCodim_eq : ∀ {Z U}, B.le Z U → (orbitCodim Z U : ℤ) = (V.d U : ℤ) - (V.d Z : ℤ)
  /-- Analytic dimension theorem on a local irreducible branch of `U` through the reduced germ
  `flagOrbitGerm Z = subvarGerm Z`: pulling back `orbitCodim Z U` local defining equations of
  the smaller orbit gives `dim U ≤ dim Z + orbitCodim Z U`. -/
  analytic_branch_dim_bound : ∀ {Z U}, B.le Z U → flagOrbitGerm Z = subvarGerm Z →
    B.dim U ≤ B.dim Z + orbitCodim Z U
  /-- Closed subset inputs for Theorem 6.3(b): a proper closed subset `A ⊊ S` determines an
  input `closedInput A` whose subvarieties are downward-closed and proper (`≠ topSubvar`). -/
  ProperClosed : Type
  closedInput : ProperClosed → B.Input
  closedInput_ne_top : ∀ A Z, B.inInput (closedInput A) Z → Z ≠ B.topSubvar
  closedInput_downward : ∀ A {Z U}, B.inInput (closedInput A) U → B.le Z U →
    B.inInput (closedInput A) Z
  /-- Singularity preimage `p^{-1}(Sing T)` as a proper closed algebraic subset of `S`. -/
  singPreimage : ProperClosed
  /-- Extended constructible-image non-smoothness preimage
  `p^{-1}(Sing T ∪ closure(T \ p(S)))` as a proper closed algebraic subset of `S`. -/
  nonSmoothImagePreimage : ProperClosed

namespace PeriodMapSystem

/-- Period defect `δ(Z) = d(Z) - r(Z)` in `ℤ`. -/
def delta {B : SubvarietySpace} {V : DefectSystem B} (P : PeriodMapSystem B V) (Z : B.Subvar) : ℤ :=
  (V.d Z : ℤ) - (P.r Z : ℤ)

/-- `Z` is a `δ`-optimum of `X` if `Z` is relatively closed in `X` and every strict
irreducible relatively closed enlargement `U` in `X` has strictly greater `δ`. -/
def IsDeltaOptimum {B : SubvarietySpace} {V : DefectSystem B} (P : PeriodMapSystem B V)
    (X : B.Input) (Z : B.Subvar) : Prop :=
  B.inInput X Z ∧ ∀ U, B.inInput X U → B.strictLt Z U → P.delta Z < P.delta U

/-- Numerically atypical strict special subvariety: `δ(Z) < δ(S)`. -/
def IsNumericallyAtypical {B : SubvarietySpace} {V : DefectSystem B} (P : PeriodMapSystem B V)
    (Z : B.Subvar) : Prop :=
  P.IsStrictSpecial Z ∧ P.delta Z < P.delta B.topSubvar

/-- Maximal numerically atypical strict special subvariety. -/
def IsMaxNumericallyAtypical {B : SubvarietySpace} {V : DefectSystem B} (P : PeriodMapSystem B V)
    (Z : B.Subvar) : Prop :=
  P.IsNumericallyAtypical Z ∧
    ∀ U, P.IsNumericallyAtypical U → B.strictLt Z U → False

/-- Maximal strict special subvariety contained in a proper closed subset `A`. -/
def IsMaxStrictSpecialIn {B : SubvarietySpace} {V : DefectSystem B} (P : PeriodMapSystem B V)
    (A : P.ProperClosed) (Z : B.Subvar) : Prop :=
  P.IsStrictSpecial Z ∧ B.inInput (P.closedInput A) Z ∧
    ∀ U, P.IsStrictSpecial U → B.inInput (P.closedInput A) U → B.strictLt Z U → False

/-- A strict special subvariety `Z` is atypical (with respect to singularity locus `SingLoc`)
if either `δ(Z) < δ(S)` or `Z ⊆ SingLoc`. -/
def IsAtypical {B : SubvarietySpace} {V : DefectSystem B} (P : PeriodMapSystem B V)
    (SingLoc : P.ProperClosed) (Z : B.Subvar) : Prop :=
  P.IsStrictSpecial Z ∧
    (P.delta Z < P.delta B.topSubvar ∨ B.inInput (P.closedInput SingLoc) Z)

/-- A strict special subvariety `Z` is typical (under the literal BKU / Khelifa test)
if it is not atypical: `δ(Z) ≥ δ(S)` and `Z ⊈ SingLoc`. -/
def IsTypical {B : SubvarietySpace} {V : DefectSystem B} (P : PeriodMapSystem B V)
    (SingLoc : P.ProperClosed) (Z : B.Subvar) : Prop :=
  P.IsStrictSpecial Z ∧
    P.delta B.topSubvar ≤ P.delta Z ∧ ¬ B.inInput (P.closedInput SingLoc) Z

end PeriodMapSystem

end MixedHodgeZP
