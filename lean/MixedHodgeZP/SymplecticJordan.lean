-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Topology.Order.Compact
public import MixedHodgeZP.MumfordTate

@[expose] public section

/-!
# the paper Section 7 (symplectic and Jordan): Concrete `Sp_{2g}` / `GSp_{2g}`, Symplectic Jordan Triple Product,
# Takagi Hyperplane Obstruction (`g ≥ 3`), and Simple-Lie-Algebra Subdirect Product Lemma

Proves ALL algebraic, Lie-theoretic, and matrix-analytic foundations of **the paper §7
(`thm:blowup`)** with **zero axioms and zero sorrys**, directly on Mumford-Tate
(`IsQAlgebraicSubgroup`, `lieAlgebra`, `flagOrbitDim`) and Mathlib's `Matrix.J`,
`LieAlgebra.Symplectic.sp`, and `LieAlgebra.IsSimple`:

1. **Concrete `ℚ`-algebraic groups `Sp_{2g}` and `GSp_{2g}`** (`spSubgroup g`, `gspSubgroup g`):
   - `isQAlgebraicSubgroup_spSubgroup`, `isQAlgebraicSubgroup_gspSubgroup`;
   - Exact Lie algebras: `lieAlgebra (spSubgroup g) = sp (Fin g) ℂ` and
     `lieAlgebra (gspSubgroup g) = gspLieSubmodule g`;
   - Exact dimensions: `Module.finrank ℂ (SymMatrices g) = g * (g + 1) / 2` and
     `Module.finrank ℂ (LieAlgebra.Symplectic.sp (Fin g) ℂ) = g * (2 * g + 1)`
     (`3, 10, 21, 36` for `g = 1, 2, 3, 4`);
   - Exact Mumford-Tate Siegel flag-orbit dimension:
     `flagOrbitDim (gspSubgroup g) (siegelRefFiltration g) = g * (g + 1) / 2`
     (`1, 3, 6, 10` for `g = 1, 2, 3, 4`, so `6 + 10 = 16` and `1 + 3 + 10 = 14`).
2. **Symplectic block decomposition & Jordan triple product from `sp_{2g}` brackets**:
   - `spMinus`, `spPlus`, `spZero`: grading `sp_{2g}(ℂ) = g_{-1} ⊕ g_0 ⊕ g_{+1}` (`Sym_g ⊕ gl_g ⊕ Sym_g`);
   - `sp_double_bracket_eq_jordanTriple`:
     `⁅⁅spMinus X, spPlus (Y.map star)⁆, spMinus Z⁆ = spMinus (X * Y.map star * Z + Z * Y.map star * X)`;
   - `sp_full_minus_generates_sp`: if a Lie subalgebra `𝔥 ≤ sp_{2g}(ℂ)` contains `spMinus X` and
     `spPlus X` for all `X ∈ Sym_g(ℂ)`, then `𝔥 = ⊤`.
3. **Full Takagi unitary-congruence diagonalization & hyperplane obstruction (`g ≥ 3`)**:
   - `exists_unitary_congruence_diagonal`: every complex symmetric matrix `A` admits unitary `U`
     with `Uᵀ * A * U` diagonal (proved via sphere maximization + first-variation calculus);
   - `jordan_triple_no_hyperplane`: for `g ≥ 3`, no hyperplane `ker(tr(A · -))` in `Sym_g(ℂ)` is
     closed under the Jordan triple product `X Ȳ Z + Z Ȳ X`;
   - `sp_proper_hodge_subalgebra_codim_ge_two`: for `g ≥ 3`, every proper conjugate-stable Lie
     subalgebra `𝔥 < sp_{2g}(ℂ)` has `dim_ℂ(W_𝔥) + 2 ≤ g * (g + 1) / 2` (codimension `≥ 2` in
     the Siegel tangent space!).
4. **Subdirect Product Lemma (Goursat for pairwise non-isomorphic simple Lie algebras)**:
   - `subdirect_product_eq_top_of_simple_noniso`: any Lie subalgebra of `∀ i, L i` surjecting
     onto every factor `L i` (each simple, pairwise non-isomorphic) equals `⊤`;
   - `sp_noniso_of_ne`: for `g₁ ≠ g₂`, `sp (Fin g₁) ℂ` and `sp (Fin g₂) ℂ` are non-isomorphic
     (distinguished by their exact dimensions `g*(2*g+1)`).
-/

noncomputable section

open Matrix Finset

namespace MixedHodgeZP

/-! ### 1. General Curve-Derivative Helper for Mumford-Tate `lieAlgebra` -/

section CurveLieAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One-parameter curve criterion for `lieAlgebra G`:**
If `γ : ℂ → Matrix ι ι ℂ` satisfies `γ 0 = 1`, entrywise derivative `γ'(0) = X`,
`(det ∘ γ)⁻¹` has derivative `-tr(X)` at `0`, and `γ t ∈ G` for `t` near `0`, then
`X ∈ lieAlgebra G`! -/
theorem mem_lieAlgebra_of_curve {G : Subgroup (Matrix.GeneralLinearGroup ι ℂ)}
    (γ : ℂ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ)
    (hγ0 : γ 0 = 1)
    (hγ_deriv : ∀ i j, HasDerivAt (fun t ↦ γ t i j) (X i j) 0)
    (hdet_deriv : HasDerivAt (fun t ↦ (γ t).det⁻¹) (-Matrix.trace X) 0)
    (hγ_mem : ∀ᶠ t in nhds (0 : ℂ), ∃ g ∈ G, (g : Matrix ι ι ℂ) = γ t) :
    X ∈ lieAlgebra G := by
  intro P hP
  let f : (ι × ι ⊕ Unit) → ℂ → ℂ :=
    Sum.elim (fun ij t ↦ γ t ij.1 ij.2) (fun _ t ↦ (γ t).det⁻¹)
  let f' : (ι × ι ⊕ Unit) → ℂ :=
    Sum.elim (fun ij ↦ X ij.1 ij.2) (fun _ ↦ -Matrix.trace X)
  have hf : ∀ s, HasDerivAt (f s) (f' s) 0 := by
    rintro (⟨i, j⟩ | ⟨⟩)
    · exact hγ_deriv i j
    · exact hdet_deriv
  have hd := hasDerivAt_mvPolynomial_aeval f f' 0 hf P
  have hev : (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) P) =ᶠ[nhds (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hγ_mem] with t ht
    rcases ht with ⟨g, hgG, hgeq⟩
    have h0 := hP g hgG
    rw [← h0]
    unfold evalGL
    congr 2
    funext s
    rcases s with ⟨i, j⟩ | ⟨⟩
    · simp [f, hgeq]
    · simp only [f, Sum.elim_inr]
      have hdet : ((g.det : ℂˣ)⁻¹ : ℂ) = (g : Matrix ι ι ℂ).det⁻¹ := by
        simp [Matrix.GeneralLinearGroup.val_det_apply]
      rw [hdet, hgeq]
  have hd0 : HasDerivAt (fun t ↦ MvPolynomial.aeval (fun s ↦ f s t) P) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev
  have hval : (∑ s, MvPolynomial.aeval (fun s' ↦ f s' 0) (MvPolynomial.pderiv s P) * f' s) = 0 :=
    hd.unique hd0
  have h0_eq : (fun s' ↦ f s' 0) =
      Sum.elim (fun ij : ι × ι ↦ ((1 : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup ι ℂ).det : ℂˣ)⁻¹ : ℂ)) := by
    funext s
    rcases s with ⟨i, j⟩ | ⟨⟩
    · simp [f, hγ0]
    · simp [f, hγ0]
  rw [h0_eq, Fintype.sum_sum_type] at hval
  simp only [dEvalId, evalGL, f', Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at hval ⊢
  linear_combination hval

end CurveLieAlgebra

/-! ### 2. Concrete Symplectic & Similitude Algebraic Groups `Sp_{2g}` and `GSp_{2g}` -/

section ConcreteSpGSp

theorem JQ_map_eq_JC (g : ℕ) : (algebraMap ℚ ℂ).mapMatrix (JQ g) = JC g := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [JQ, JC, Matrix.J, Matrix.fromBlocks, RingHom.mapMatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem JC_mul_JC (g : ℕ) : JC g * JC g = -1 := by
  rw [JC, Matrix.J, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

theorem spSubgroup_le_gspSubgroup (g : ℕ) : spSubgroup g ≤ gspSubgroup g :=
  fun _ hA ↦ ⟨1, by rw [Units.val_one, one_smul]; exact hA⟩

/-- Polynomial entry `(Xᵀ * J_g * X)_{i, j}` in `ℚ[x_{ab}, t]`. -/
def sympEntryPoly (g : ℕ) (i j : Fin g ⊕ Fin g) :
    MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ :=
  ∑ a : Fin g ⊕ Fin g, ∑ b : Fin g ⊕ Fin g,
    MvPolynomial.C (JQ g a b) * MvPolynomial.X (Sum.inl (a, i)) * MvPolynomial.X (Sum.inl (b, j))

theorem evalGL_sympEntryPoly (g : ℕ) (A : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ)
    (i j : Fin g ⊕ Fin g) :
    evalGL A (sympEntryPoly g i j) =
      ((A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)ᵀ * JC g *
        (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)) i j := by
  unfold sympEntryPoly evalGL
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl, eq_ratCast]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hJ : (JQ g b a : ℂ) = JC g b a := by
    have := congr_fun (congr_fun (JQ_map_eq_JC g) b) a
    simpa [RingHom.mapMatrix_apply] using this
  rw [hJ]
  ring

/-- `Sp_{2g}` is a **`ℚ`-algebraic subgroup** of `GL(Fin g ⊕ Fin g, ℂ)`! -/
theorem isQAlgebraicSubgroup_spSubgroup (g : ℕ) : IsQAlgebraicSubgroup (spSubgroup g) := by
  let S : Set (MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ) :=
    Set.range fun ij : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ↦
      sympEntryPoly g ij.1 ij.2 - MvPolynomial.C (JQ g ij.1 ij.2)
  refine isQAlgebraicSubgroup_of_eq_zeroLocus (spSubgroup g) S fun A ↦ ?_
  constructor
  · intro hA P hP
    rcases hP with ⟨⟨i, j⟩, rfl⟩
    dsimp only
    have hsub : evalGL A (sympEntryPoly g i j - MvPolynomial.C (JQ g i j)) =
        evalGL A (sympEntryPoly g i j) - (JQ g i j : ℂ) := by
      unfold evalGL; simp [map_sub, eq_ratCast]
    rw [hsub, evalGL_sympEntryPoly]
    have hJ : (JQ g i j : ℂ) = JC g i j := by
      have := congr_fun (congr_fun (JQ_map_eq_JC g) i) j
      simpa [RingHom.mapMatrix_apply] using this
    have hA' : (A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ) = JC g := hA
    rw [hJ, hA', sub_self]
  · intro hall
    change (A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ) = JC g
    ext i j
    have hij := hall _ ⟨(i, j), rfl⟩
    dsimp only at hij
    have hsub : evalGL A (sympEntryPoly g i j - MvPolynomial.C (JQ g i j)) =
        evalGL A (sympEntryPoly g i j) - (JQ g i j : ℂ) := by
      unfold evalGL; simp [map_sub, eq_ratCast]
    rw [hsub, evalGL_sympEntryPoly, sub_eq_zero] at hij
    have hJ : (JQ g i j : ℂ) = JC g i j := by
      have := congr_fun (congr_fun (JQ_map_eq_JC g) i) j
      simpa [RingHom.mapMatrix_apply] using this
    rwa [hJ] at hij

/-- `GSp_{2g}` is a **`ℚ`-algebraic subgroup** of `GL(Fin g ⊕ Fin g, ℂ)` for every `g ≥ 1`!
(Defined over `ℚ` by eliminating the multiplier `μ = (Aᵀ J A)_{(inr 0, inl 0)}`!) -/
theorem isQAlgebraicSubgroup_gspSubgroup (g : ℕ) (hg : 0 < g) :
    IsQAlgebraicSubgroup (gspSubgroup g) := by
  let i0 : Fin g := ⟨0, hg⟩
  let muPoly := sympEntryPoly g (Sum.inr i0) (Sum.inl i0)
  let S : Set (MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ) :=
    Set.range fun ij : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ↦
      sympEntryPoly g ij.1 ij.2 - muPoly * MvPolynomial.C (JQ g ij.1 ij.2)
  have hJ0 : JC g (Sum.inr i0) (Sum.inl i0) = 1 := by
    simp [JC, Matrix.J, Matrix.fromBlocks]
  refine isQAlgebraicSubgroup_of_eq_zeroLocus (gspSubgroup g) S fun A ↦ ?_
  constructor
  · rintro ⟨μ, hA⟩ P hP
    rcases hP with ⟨⟨i, j⟩, rfl⟩
    dsimp only
    have hsub : evalGL A (sympEntryPoly g i j - muPoly * MvPolynomial.C (JQ g i j)) =
        evalGL A (sympEntryPoly g i j) - evalGL A muPoly * (JQ g i j : ℂ) := by
      unfold evalGL; simp [map_sub, map_mul, eq_ratCast]
    rw [hsub, evalGL_sympEntryPoly, evalGL_sympEntryPoly]
    have hJ : (JQ g i j : ℂ) = JC g i j := by
      have := congr_fun (congr_fun (JQ_map_eq_JC g) i) j
      simpa [RingHom.mapMatrix_apply] using this
    rw [hJ, hA]
    simp [hJ0]
  · intro hall
    let μc : ℂ := ((A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)ᵀ * JC g *
      (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)) (Sum.inr i0) (Sum.inl i0)
    have hEq : (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)ᵀ * JC g *
        (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) = μc • JC g := by
      ext i j
      have hij := hall _ ⟨(i, j), rfl⟩
      dsimp only at hij
      have hsub : evalGL A (sympEntryPoly g i j - muPoly * MvPolynomial.C (JQ g i j)) =
          evalGL A (sympEntryPoly g i j) - evalGL A muPoly * (JQ g i j : ℂ) := by
        unfold evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_sympEntryPoly, evalGL_sympEntryPoly, sub_eq_zero] at hij
      have hJ : (JQ g i j : ℂ) = JC g i j := by
        have := congr_fun (congr_fun (JQ_map_eq_JC g) i) j
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ] at hij
      simpa [μc] using hij
    have hμ_ne : μc ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hEq
      have hinv_r : (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) *
          ((A⁻¹ : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ) = 1 := A.val_inv
      have hinv_l : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ)ᵀ *
          (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hinv_r, Matrix.transpose_one]
      have hJzero : JC g = 0 := by
        calc
          JC g = (((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ * (A : Matrix _ _ ℂ)ᵀ) *
              JC g * ((A : Matrix _ _ ℂ) * ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)) := by
                rw [hinv_l, hinv_r]; simp
          _ = ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ)ᵀ *
              ((A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ)) *
              ((A⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : Matrix _ _ ℂ) := by
                simp [Matrix.mul_assoc]
          _ = 0 := by rw [hEq]; simp
      have h10 := congr_fun (congr_fun hJzero (Sum.inr i0)) (Sum.inl i0)
      rw [hJ0] at h10
      exact one_ne_zero h10
    exact ⟨Units.mk0 μc hμ_ne, hEq⟩

/-! ### 3. Symplectic Lie Algebra `sp_{2g}` & `gsp_{2g}`: Block Decomposition, Exact Dimensions,
and Siegel Flag Orbit Dimension -/

/-- Matrix unit `E_{ij}` in `Matrix (Fin g) (Fin g) ℂ`. -/
def matUnit {g : ℕ} (i j : Fin g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0

/-- Symmetric matrix unit `S_{ij}`: `E_{ii}` if `i = j`, and `E_{ij} + E_{ji}` if `i ≠ j`. -/
def symmUnit {g : ℕ} (i j : Fin g) : Matrix (Fin g) (Fin g) ℂ :=
  if i = j then matUnit i i else matUnit i j + matUnit j i

lemma matUnit_apply {g : ℕ} (i j r c : Fin g) :
    matUnit i j r c = if r = i ∧ c = j then 1 else 0 := rfl

lemma symmUnit_transpose {g : ℕ} (i j : Fin g) : (symmUnit i j)ᵀ = symmUnit i j := by
  ext r c
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.transpose_apply, symmUnit, ↓reduceIte, matUnit_apply]
    exact if_congr and_comm rfl rfl
  · simp only [Matrix.transpose_apply, symmUnit, hij, ↓reduceIte, Matrix.add_apply, matUnit_apply]
    rw [add_comm]
    congr 1 <;> exact if_congr and_comm rfl rfl

/-- Exact dimension `dim_ℂ Sym_g(ℂ) = g * (g + 1) / 2`. -/
theorem finrank_symMatrices (g : ℕ) :
    Module.finrank ℂ (SymMatrices g) = g * (g + 1) / 2 := by
  -- Bijection between `SymMatrices g` and functions on upper-triangular pairs `{(i, j) | i ≤ j}`!
  let Upper := { p : Fin g × Fin g // p.1 ≤ p.2 }
  let e : SymMatrices g ≃ₗ[ℂ] (Upper → ℂ) :=
    { toFun := fun X p ↦ X.1 p.1.1 p.1.2
      map_add' := fun X Y ↦ rfl
      map_smul' := fun c X ↦ rfl
      invFun := fun f ↦
        ⟨Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩,
          by
            ext i j
            simp only [Matrix.transpose_apply, Matrix.of_apply]
            by_cases h1 : j ≤ i
            · by_cases h2 : i ≤ j
              · have heq : i = j := le_antisymm h2 h1
                subst heq; simp
              · simp [h1, h2]
            · have h2 : i ≤ j := le_of_not_ge h1
              simp [h1, h2]⟩
      left_inv := fun X ↦ by
        ext i j
        simp only [Matrix.of_apply]
        split_ifs with h
        · rfl
        · exact congr_fun (congr_fun X.2 i) j
      right_inv := fun f ↦ by
        ext ⟨⟨i, j⟩, hij⟩
        simp [hij] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  -- Count `|{ (i, j) : Fin g × Fin g | i ≤ j }| = g * (g + 1) / 2` by induction on `g`!
  have hsum_card : ∀ n : ℕ,
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).card =
        ∑ j : Fin n, (j.val + 1) := by
    intro n
    have h1 : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).card =
        ∑ j : Fin n, (Finset.univ.filter (fun i : Fin n ↦ i ≤ j)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congr_arg Sigma.snd h) (congr_arg Sigma.fst h)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        exact ⟨(q.2, q.1), by simp [hq], rfl⟩
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.card_range (j.val + 1)]
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      exact Nat.lt_succ_of_le hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_of_lt_succ hk, rfl⟩
  rw [hsum_card g]
  have harith : ∀ n : ℕ, ∑ j : Fin n, (j.val + 1) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  exact harith g

/-- Exact dimension of Mathlib's symplectic Lie algebra: `dim_ℂ sp_{2g}(ℂ) = g * (2 * g + 1)`. -/
theorem finrank_sp (g : ℕ) :
    Module.finrank ℂ (LieAlgebra.Symplectic.sp (Fin g) ℂ) = g * (2 * g + 1) := by
  let e : LieAlgebra.Symplectic.sp (Fin g) ℂ ≃ₗ[ℂ]
      (Matrix (Fin g) (Fin g) ℂ × SymMatrices g × SymMatrices g) :=
    { toFun := fun A ↦
        (A.1.toBlocks₁₁,
          ⟨A.1.toBlocks₁₂, ((mem_sp_iff_blocks A.1).mp A.2).1⟩,
          ⟨A.1.toBlocks₂₁, ((mem_sp_iff_blocks A.1).mp A.2).2.1⟩)
      map_add' := fun A B ↦ by ext <;> rfl
      map_smul' := fun c A ↦ by ext <;> rfl
      invFun := fun ⟨P, Q, R⟩ ↦
        ⟨Matrix.fromBlocks P Q.1 R.1 (-Pᵀ),
          (mem_sp_iff_blocks _).mpr ⟨by simp; exact Q.2, by simp; exact R.2, by simp⟩⟩
      left_inv := fun A ↦ by
        ext i j
        have hA := (mem_sp_iff_blocks A.1).mp A.2
        have heq : Matrix.fromBlocks A.1.toBlocks₁₁ A.1.toBlocks₁₂ A.1.toBlocks₂₁ (-A.1.toBlocks₁₁ᵀ) = A.1 := by
          rw [← hA.2.2, Matrix.fromBlocks_toBlocks]
        exact congr_fun (congr_fun heq i) j
      right_inv := fun ⟨P, Q, R⟩ ↦ by
        ext <;> simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, finrank_symMatrices]
  have hdiv : 2 ∣ g * (g + 1) := (Nat.even_mul_succ_self g).two_dvd
  have hmul : g * (2 * g + 1) = g * g + g * (g + 1) := by ring
  omega

theorem finrank_sp_1 : Module.finrank ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) = 3 := by
  rw [finrank_sp]

theorem finrank_sp_2 : Module.finrank ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ) = 10 := by
  rw [finrank_sp]

theorem finrank_sp_3 : Module.finrank ℂ (LieAlgebra.Symplectic.sp (Fin 3) ℂ) = 21 := by
  rw [finrank_sp]

theorem finrank_sp_4 : Module.finrank ℂ (LieAlgebra.Symplectic.sp (Fin 4) ℂ) = 36 := by
  rw [finrank_sp]

/-- The complex Lie algebra `gsp_{2g}(ℂ) = sp_{2g}(ℂ) ⊕ ℂ · I_{2g}`:
matrices `A` satisfying `Aᵀ * J_g + J_g * A = c • J_g` for some `c ∈ ℂ`. -/
def gspLieSubmodule (g : ℕ) : Submodule ℂ (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) where
  carrier := { A | ∃ c : ℂ, Aᵀ * JC g + JC g * A = c • JC g }
  zero_mem' := ⟨0, by simp⟩
  add_mem' {A B} hA hB := by
    rcases hA with ⟨cA, hA⟩
    rcases hB with ⟨cB, hB⟩
    refine ⟨cA + cB, ?_⟩
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_smul]
    calc
      Aᵀ * JC g + Bᵀ * JC g + (JC g * A + JC g * B)
          = (Aᵀ * JC g + JC g * A) + (Bᵀ * JC g + JC g * B) := by abel
      _ = cA • JC g + cB • JC g := by rw [hA, hB]
  smul_mem' s A hA := by
    rcases hA with ⟨c, hA⟩
    refine ⟨s * c, ?_⟩
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_smul]

/-- Directional derivative at `I` of `sympEntryPoly g i j` equals `(Xᵀ * J_g + J_g * X)_{i, j}`! -/
theorem dEvalId_sympEntryPoly (g : ℕ) (i j : Fin g ⊕ Fin g)
    (X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    dEvalId (sympEntryPoly g i j) X = (Xᵀ * JC g + JC g * X) i j := by
  unfold dEvalId sympEntryPoly
  -- No `Unit` variable appears in `sympEntryPoly`:
  have hunit : MvPolynomial.pderiv (Sum.inr ())
      (∑ a : Fin g ⊕ Fin g, ∑ b : Fin g ⊕ Fin g,
        MvPolynomial.C (JQ g a b) * MvPolynomial.X (Sum.inl (a, i)) * MvPolynomial.X (Sum.inl (b, j))) = 0 := by
    simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      Pi.single_apply, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  rw [hunit]
  have hzero0 : evalGL (1 : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) 0 = 0 := by
    unfold evalGL; simp
  rw [hzero0, zero_mul, sub_zero]
  simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    zero_mul, zero_add, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    eq_ratCast, evalGL, Sum.elim_inl, Units.val_one]
  -- Compute each partial derivative sum:
  let ev : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ →ₐ[ℚ] ℂ :=
    MvPolynomial.aeval
      (Sum.elim
        (fun ij : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ↦ (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ).det : ℂˣ)⁻¹ : ℂ)))
  have hterm : ∀ (ij : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)),
      (∑ a : Fin g ⊕ Fin g, ∑ b : Fin g ⊕ Fin g,
        ((JQ g a b : ℂ) *
          (ev (Pi.single (M := fun _ : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit ↦
              MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (a, i)))) *
          (1 : Matrix _ _ ℂ) b j +
         (JQ g a b : ℂ) * (1 : Matrix _ _ ℂ) a i *
          (ev (Pi.single (M := fun _ : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit ↦
              MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (b, j)))))) * X ij.1 ij.2 =
      ((JQ g ij.1 j : ℂ) * (if ij.2 = i then 1 else 0) +
       (JQ g i ij.1 : ℂ) * (if ij.2 = j then 1 else 0)) * X ij.1 ij.2 := by
    intro ⟨r, s⟩
    congr 1
    simp only [Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, apply_ite ev, map_one, map_zero]
    simp_rw [Finset.sum_add_distrib]
    have hsum1 : ∑ a : Fin g ⊕ Fin g, ∑ b : Fin g ⊕ Fin g,
        (JQ g a b : ℂ) * (if a = r ∧ i = s then 1 else 0) * (1 : Matrix _ _ ℂ) b j =
        (JQ g r j : ℂ) * (if s = i then 1 else 0) := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single j]
        · simp [eq_comm]
        · intro b _ hbj; simp [hbj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ har
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [har]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : ∑ a : Fin g ⊕ Fin g, ∑ b : Fin g ⊕ Fin g,
        (JQ g a b : ℂ) * (1 : Matrix _ _ ℂ) a i * (if b = r ∧ j = s then 1 else 0) =
        (JQ g i r : ℂ) * (if s = j then 1 else 0) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single r]
        · simp [eq_comm]
        · intro b _ hbr; simp [hbr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [hai]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum2]
  have hsum_all := Finset.sum_congr rfl fun ij (_ : ij ∈ Finset.univ) ↦ hterm ij
  change (∑ ij : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g),
      (∑ a : Fin g ⊕ Fin g, ∑ b : Fin g ⊕ Fin g,
        ((JQ g a b : ℂ) *
          (ev (Pi.single (M := fun _ : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit ↦
              MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (a, i)))) *
          (1 : Matrix _ _ ℂ) b j +
         (JQ g a b : ℂ) * (1 : Matrix _ _ ℂ) a i *
          (ev (Pi.single (M := fun _ : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit ↦
              MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (b, j)))))) * X ij.1 ij.2) = (Xᵀ * JC g + JC g * X) i j
  rw [hsum_all, Fintype.sum_prod_type]
  simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  have hS1 : ∑ r : Fin g ⊕ Fin g, ∑ s : Fin g ⊕ Fin g,
      (if s = j then (JQ g i r : ℂ) * X r s else 0) = (JC g * X) i j := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hJ : (JQ g i r : ℂ) = JC g i r := by
      have := congr_fun (congr_fun (JQ_map_eq_JC g) i) r
      simpa [RingHom.mapMatrix_apply] using this
    rw [hJ]
  have hS2 : ∑ r : Fin g ⊕ Fin g, ∑ s : Fin g ⊕ Fin g,
      (if s = i then (JQ g r j : ℂ) * X r s else 0) = (Xᵀ * JC g) i j := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hJ : (JQ g r j : ℂ) = JC g r j := by
      have := congr_fun (congr_fun (JQ_map_eq_JC g) r) j
      simpa [RingHom.mapMatrix_apply] using this
    rw [hJ, mul_comm]
  rw [hS1, hS2]
  rfl

/-- Exact Lie algebra of `spSubgroup g`: `X ∈ lieAlgebra (spSubgroup g) ↔ X ∈ sp (Fin g) ℂ`! -/
theorem mem_lieAlgebra_spSubgroup_iff (g : ℕ) (X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    X ∈ lieAlgebra (spSubgroup g) ↔ X ∈ LieAlgebra.Symplectic.sp (Fin g) ℂ := by
  constructor
  · intro hX
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
    change Xᵀ * JC g = -(JC g * X)
    rw [eq_neg_iff_add_eq_zero]
    ext i j
    let P := sympEntryPoly g i j - MvPolynomial.C (JQ g i j)
    have hP : P ∈ vanishingQSet (spSubgroup g : Set _) := by
      intro A hA
      have hsub : evalGL A P = evalGL A (sympEntryPoly g i j) - (JQ g i j : ℂ) := by
        unfold P evalGL; simp [map_sub, eq_ratCast]
      rw [hsub, evalGL_sympEntryPoly]
      have hJ : (JQ g i j : ℂ) = JC g i j := by
        have := congr_fun (congr_fun (JQ_map_eq_JC g) i) j
        simpa [RingHom.mapMatrix_apply] using this
      have hA' : (A : Matrix _ _ ℂ)ᵀ * JC g * (A : Matrix _ _ ℂ) = JC g := hA
      rw [hJ, hA', sub_self]
    have hd := hX P hP
    have hP_d : dEvalId P X = dEvalId (sympEntryPoly g i j) X := by
      simp [P, dEvalId]
    rw [hP_d, dEvalId_sympEntryPoly] at hd
    exact hd
  · intro hA
    -- Helper: unipotent curve `1 + t • N` with `N * N = 0` and `N ∈ sp`:
    have hUnip : ∀ N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ,
        N * N = 0 → Nᵀ * JC g + JC g * N = 0 → Nᵀ * JC g * N = 0 →
        (∀ t : ℂ, (1 + t • N).det = 1) →
        N ∈ lieAlgebra (spSubgroup g) := by
      intro N hN2 hNsp hNquad hdet
      have htr : Matrix.trace N = 0 := by
        have h1 : Nᵀ * JC g = -(JC g * N) := eq_neg_of_add_eq_zero_left hNsp
        have h2 : JC g * (Nᵀ * JC g) = JC g * (-(JC g * N)) := congr_arg (JC g * ·) h1
        rw [Matrix.mul_neg, ← Matrix.mul_assoc (JC g) (JC g) N, JC_mul_JC, Matrix.neg_mul,
          Matrix.one_mul, neg_neg] at h2
        have h3 : (JC g * Nᵀ * JC g).trace = N.trace := by
          rw [Matrix.mul_assoc, h2]
        have h4 : (JC g * Nᵀ * JC g).trace = -N.trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, JC_mul_JC, Matrix.neg_mul, Matrix.one_mul,
            Matrix.trace_neg, Matrix.trace_transpose]
        linear_combination (h3.symm.trans h4) / 2
      refine mem_lieAlgebra_of_curve (fun t ↦ 1 + t • N) N (by simp) ?_ ?_ ?_
      · intro i j
        have h1 : HasDerivAt (fun t : ℂ ↦ (1 : Matrix _ _ ℂ) i j + t * N i j) (0 + 1 * N i j) 0 :=
          (hasDerivAt_const (0 : ℂ) _).add ((hasDerivAt_id (0 : ℂ)).mul_const (N i j))
        simpa using h1
      · have h1 : (fun t : ℂ ↦ (1 + t • N).det⁻¹) = fun _ ↦ 1 := by
          funext t; rw [hdet t, inv_one]
        rw [h1, htr, neg_zero]
        exact hasDerivAt_const (0 : ℂ) (1 : ℂ)
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        let M : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ :=
          { val := 1 + t • N
            inv := 1 - t • N
            val_inv := by
              rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hN2, smul_zero,
                smul_zero]
              abel
            inv_val := by
              rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hN2, smul_zero,
                smul_zero]
              abel }
        refine ⟨M, ?_, rfl⟩
        change (1 + t • N)ᵀ * JC g * (1 + t • N) = JC g
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mul,
          Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
          Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_one, hNquad, smul_zero, smul_zero, add_zero]
        have hsum : JC g + t • (Nᵀ * JC g) + t • (JC g * N) = JC g + t • (Nᵀ * JC g + JC g * N) := by
          rw [smul_add]; abel
        rw [hsum, hNsp, smul_zero, add_zero]
    -- (a) Upper-right symmetric block `fromBlocks 0 Q 0 0`:
    have hQ_mem : ∀ Q : Matrix (Fin g) (Fin g) ℂ, Qᵀ = Q →
        Matrix.fromBlocks 0 Q 0 0 ∈ lieAlgebra (spSubgroup g) := by
      intro Q hQ
      apply hUnip (Matrix.fromBlocks 0 Q 0 0)
      · simp [Matrix.fromBlocks_multiply]
      · simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_add, hQ]
      · simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      · intro t
        rw [show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) + t • Matrix.fromBlocks 0 Q 0 0 =
            Matrix.fromBlocks 1 (t • Q) 0 1 by
          rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp]
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    -- (b) Lower-left symmetric block `fromBlocks 0 0 R 0`:
    have hR_mem : ∀ R : Matrix (Fin g) (Fin g) ℂ, Rᵀ = R →
        Matrix.fromBlocks 0 0 R 0 ∈ lieAlgebra (spSubgroup g) := by
      intro R hR
      apply hUnip (Matrix.fromBlocks 0 0 R 0)
      · simp [Matrix.fromBlocks_multiply]
      · simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_add, hR]
      · simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      · intro t
        rw [show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) + t • Matrix.fromBlocks 0 0 R 0 =
            Matrix.fromBlocks 1 0 (t • R) 1 by
          rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp]
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    -- (c) Off-diagonal `P = matUnit i j` (`i ≠ j`):
    have hP_off : ∀ i j : Fin g, i ≠ j →
        Matrix.fromBlocks (matUnit i j) 0 0 (-(matUnit i j)ᵀ) ∈ lieAlgebra (spSubgroup g) := by
      intro i j hij
      have hsq : matUnit i j * matUnit i j = 0 := by
        ext r c
        simp only [Matrix.mul_apply, matUnit_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with h1 h2
        · exact (hij (h2.1.symm.trans h1.2)).elim
        · simp
        · simp
        · simp
      have hsqT : (matUnit i j)ᵀ * (matUnit i j)ᵀ = 0 := by
        rw [← Matrix.transpose_mul, hsq, Matrix.transpose_zero]
      have hdet1 : ∀ t : ℂ, (1 + t • matUnit i j).det = 1 := by
        intro t
        have heq : 1 + t • matUnit i j = Matrix.transvection i j t := by
          ext r c
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, matUnit_apply,
            Matrix.transvection, Matrix.single, smul_eq_mul, Matrix.of_apply]
          by_cases hrc : r = c
          · subst hrc
            have hne : ¬ (r = i ∧ r = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
            have hne' : ¬ (i = r ∧ j = r) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
            simp [hne, hne']
          · by_cases hri : r = i ∧ c = j
            · rcases hri with ⟨rfl, rfl⟩; simp [hrc]
            · have hri' : ¬ (i = r ∧ j = c) := fun ⟨h1, h2⟩ ↦ hri ⟨h1.symm, h2.symm⟩
              simp [hrc, hri, hri']
        rw [heq, Matrix.det_transvection_of_ne i j hij t]
      apply hUnip (Matrix.fromBlocks (matUnit i j) 0 0 (-(matUnit i j)ᵀ))
      · simp [Matrix.fromBlocks_multiply, hsq, hsqT]
      · simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_add]
      · simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hsq, hsqT]
      · intro t
        rw [show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) +
              t • Matrix.fromBlocks (matUnit i j) 0 0 (-(matUnit i j)ᵀ) =
            Matrix.fromBlocks (1 + t • matUnit i j) 0 0 (1 + (-t) • (matUnit i j)ᵀ) by
          rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp]
        rw [Matrix.det_fromBlocks_zero₁₂, hdet1 t]
        have hT : (1 + (-t) • (matUnit i j)ᵀ) = (1 + (-t) • matUnit i j)ᵀ := by
          simp [Matrix.transpose_add, Matrix.transpose_smul]
        rw [hT, Matrix.det_transpose, hdet1 (-t), mul_one]
    -- (d) Diagonal `P = matUnit i i`:
    have hP_diag : ∀ i : Fin g,
        Matrix.fromBlocks (matUnit i i) 0 0 (-(matUnit i i)ᵀ) ∈ lieAlgebra (spSubgroup g) := by
      intro i
      let D₁ : ℂ → Matrix (Fin g) (Fin g) ℂ :=
        fun t ↦ Matrix.diagonal fun k ↦ if k = i then 1 + t else 1
      let D₂ : ℂ → Matrix (Fin g) (Fin g) ℂ :=
        fun t ↦ Matrix.diagonal fun k ↦ if k = i then (1 + t)⁻¹ else 1
      let γ : ℂ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
        fun t ↦ Matrix.fromBlocks (D₁ t) 0 0 (D₂ t)
      have hXeq : Matrix.fromBlocks (matUnit i i) 0 0 (-(matUnit i i)ᵀ) =
          Matrix.fromBlocks (matUnit i i) 0 0 (-matUnit i i) := by
        congr 1; ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm]
      rw [hXeq]
      refine mem_lieAlgebra_of_curve γ _ ?_ ?_ ?_ ?_
      · simp [γ, D₁, D₂, ← Matrix.fromBlocks_one]
      · intro r c
        rcases r with r | r <;> rcases c with c | c
        · by_cases hrc : r = c
          · subst hrc
            by_cases hri : r = i
            · subst hri
              have hadd : HasDerivAt (fun t : ℂ ↦ (1 : ℂ) + t) (1 : ℂ) 0 :=
                (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
              simpa [γ, D₁, matUnit_apply] using hadd
            · simpa [γ, D₁, matUnit_apply, hri] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
          · have hne : ¬ (r = i ∧ c = i) := fun ⟨h1, h2⟩ ↦ hrc (h1.trans h2.symm)
            simpa [γ, D₁, matUnit_apply, hrc, hne] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
        · simpa [γ] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
        · simpa [γ] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
        · by_cases hrc : r = c
          · subst hrc
            by_cases hri : r = i
            · subst hri
              have hadd : HasDerivAt (fun t : ℂ ↦ (1 : ℂ) + t) (1 : ℂ) 0 :=
                (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
              have hinv : HasDerivAt (fun t : ℂ ↦ ((1 : ℂ) + t)⁻¹) (-(1 : ℂ)) 0 := by
                simpa using hadd.fun_inv (by norm_num : (1 : ℂ) + 0 ≠ 0)
              simpa [γ, D₂, matUnit_apply] using hinv
            · simpa [γ, D₂, matUnit_apply, hri] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
          · have hne : ¬ (r = i ∧ c = i) := fun ⟨h1, h2⟩ ↦ hrc (h1.trans h2.symm)
            simpa [γ, D₂, matUnit_apply, hrc, hne] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
      · have htr : Matrix.trace (Matrix.fromBlocks (matUnit i i) 0 0 (-matUnit i i)) = 0 := by
          simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
        rw [htr, neg_zero]
        have hdet_ev : (fun t : ℂ ↦ (γ t).det⁻¹) =ᶠ[nhds (0 : ℂ)] fun _ ↦ 1 := by
          filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
            (by norm_num : (1 : ℂ) + 0 ≠ 0)] with t ht
          have ht' : (1 : ℂ) + t ≠ 0 := ht
          have h1 : (D₁ t).det = 1 + t := by simp [D₁, Matrix.det_diagonal]
          have h2 : (D₂ t).det = (1 + t)⁻¹ := by simp [D₂, Matrix.det_diagonal]
          have hdet_blk : (γ t).det = (D₁ t).det * (D₂ t).det := Matrix.det_fromBlocks_zero₁₂ _ _ _
          rw [hdet_blk, h1, h2, mul_inv_cancel₀ ht', inv_one]
        exact (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq hdet_ev
      · filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
          (by norm_num : (1 : ℂ) + 0 ≠ 0)] with t ht
        have ht' : (1 : ℂ) + t ≠ 0 := ht
        have hD12 : D₁ t * D₂ t = 1 := by
          ext r c; simp only [D₁, D₂, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
          by_cases hrc : r = c
          · subst hrc
            by_cases hri : r = i
            · simp [hri, mul_inv_cancel₀ ht']
            · simp [hri]
          · simp [hrc]
        have hD21 : D₂ t * D₁ t = 1 := by
          ext r c; simp only [D₁, D₂, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
          by_cases hrc : r = c
          · subst hrc
            by_cases hri : r = i
            · simp [hri, inv_mul_cancel₀ ht']
            · simp [hri]
          · simp [hrc]
        let M : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ :=
          { val := γ t
            inv := Matrix.fromBlocks (D₂ t) 0 0 (D₁ t)
            val_inv := by simp [γ, Matrix.fromBlocks_multiply, hD12, hD21, Matrix.fromBlocks_one]
            inv_val := by simp [γ, Matrix.fromBlocks_multiply, hD12, hD21, Matrix.fromBlocks_one] }
        refine ⟨M, ?_, rfl⟩
        change (γ t)ᵀ * JC g * γ t = JC g
        have hD1T : (D₁ t)ᵀ = D₁ t := Matrix.diagonal_transpose _
        have hD2T : (D₂ t)ᵀ = D₂ t := Matrix.diagonal_transpose _
        simp [γ, JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          hD1T, hD2T, hD12, hD21]
    -- Now combine (a), (b), (c), (d) to span `X ∈ sp (Fin g) ℂ`!
    rcases (mem_sp_iff_blocks X).mp hA with ⟨hQ, hR, hS⟩
    have hP_mem : ∀ P : Matrix (Fin g) (Fin g) ℂ,
        Matrix.fromBlocks P 0 0 (-Pᵀ) ∈ lieAlgebra (spSubgroup g) := by
      intro P
      have hdecomp : P = ∑ i : Fin g, ∑ j : Fin g, P i j • matUnit i j := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hjc; simp [hjc.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hir
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hir.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hblk : Matrix.fromBlocks P 0 0 (-Pᵀ) =
          ∑ i : Fin g, ∑ j : Fin g, P i j • Matrix.fromBlocks (matUnit i j) 0 0 (-(matUnit i j)ᵀ) := by
        conv_lhs => rw [hdecomp]
        simp only [Matrix.transpose_sum, Matrix.transpose_smul]
        ext a b
        rcases a with a | a <;> rcases b with b | b <;>
          simp [Matrix.sum_apply, Matrix.smul_apply]
      rw [hblk]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ ?_
      by_cases hij : i = j
      · subst hij; exact hP_diag i
      · exact hP_off i j hij
    have hX_eq : X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 (-X.toBlocks₁₁ᵀ) +
        Matrix.fromBlocks 0 X.toBlocks₁₂ 0 0 +
        Matrix.fromBlocks 0 0 X.toBlocks₂₁ 0 := by
      rw [Matrix.fromBlocks_add, Matrix.fromBlocks_add]
      simp only [add_zero, zero_add]
      rw [← hS, Matrix.fromBlocks_toBlocks]
    rw [hX_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hP_mem _) (hQ_mem _ hQ)) (hR_mem _ hR)

/-- Exact Lie algebra of `gspSubgroup g`: `lieAlgebra (gspSubgroup g) = gspLieSubmodule g` (`g ≥ 1`)! -/
theorem lieAlgebra_gspSubgroup_eq (g : ℕ) (hg : 0 < g) :
    lieAlgebra (gspSubgroup g) = gspLieSubmodule g := by
  let i0 : Fin g := ⟨0, hg⟩
  have hJ0 : JC g (Sum.inr i0) (Sum.inl i0) = 1 := by
    simp [JC, Matrix.J, Matrix.fromBlocks]
  apply le_antisymm
  · intro X hX
    let muPoly := sympEntryPoly g (Sum.inr i0) (Sum.inl i0)
    refine ⟨(Xᵀ * JC g + JC g * X) (Sum.inr i0) (Sum.inl i0), ?_⟩
    ext i j
    let P := sympEntryPoly g i j - muPoly * MvPolynomial.C (JQ g i j)
    have hP : P ∈ vanishingQSet (gspSubgroup g : Set _) := by
      intro A hA
      rcases hA with ⟨μ, hA⟩
      have hsub : evalGL A P =
          evalGL A (sympEntryPoly g i j) - evalGL A muPoly * (JQ g i j : ℂ) := by
        unfold P evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_sympEntryPoly, evalGL_sympEntryPoly]
      have hJ : (JQ g i j : ℂ) = JC g i j := by
        have := congr_fun (congr_fun (JQ_map_eq_JC g) i) j
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ, hA]; simp [hJ0]
    have hd := hX P hP
    have hP_d : dEvalId P X =
        dEvalId (sympEntryPoly g i j) X - (JQ g i j : ℂ) * dEvalId muPoly X := by
      have hderiv_sub : ∀ (A B : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) ⊕ Unit) ℚ) (c : ℚ),
          dEvalId (A - B * MvPolynomial.C c) X = dEvalId A X - (c : ℂ) * dEvalId B X := by
        intro A B c
        unfold dEvalId evalGL
        simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
          map_mul, MvPolynomial.aeval_C, eq_ratCast]
        simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
        have hsum : ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g),
            (MvPolynomial.aeval (Sum.elim (fun ij ↦ ((1 : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ) ij.1 ij.2)
              (fun _ ↦ (((1 : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ).det : ℂˣ)⁻¹ : ℂ))))
              (MvPolynomial.pderiv (Sum.inl x) B) * (c : ℂ) * X x.1 x.2 =
            ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g),
            (c : ℂ) * ((MvPolynomial.aeval (Sum.elim (fun ij ↦ ((1 : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ) : Matrix _ _ ℂ) ij.1 ij.2)
              (fun _ ↦ (((1 : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ).det : ℂˣ)⁻¹ : ℂ))))
              (MvPolynomial.pderiv (Sum.inl x) B) * X x.1 x.2) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum]; ring
      exact hderiv_sub (sympEntryPoly g i j) muPoly (JQ g i j)
    rw [hP_d, dEvalId_sympEntryPoly, dEvalId_sympEntryPoly, sub_eq_zero] at hd
    have hJ : (JQ g i j : ℂ) = JC g i j := by
      have := congr_fun (congr_fun (JQ_map_eq_JC g) i) j
      simpa [RingHom.mapMatrix_apply] using this
    rw [hJ] at hd
    simpa [mul_comm] using hd
  · have hOne : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) ∈ lieAlgebra (gspSubgroup g) := by
      refine mem_lieAlgebra_of_curve (fun t ↦ (1 + t) • (1 : Matrix _ _ ℂ)) 1 (by simp) ?_ ?_ ?_
      · intro i j
        by_cases hij : i = j
        · subst hij
          simpa [Matrix.one_apply] using (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
        · simpa [Matrix.one_apply, hij] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
      · have hdet_eq : ∀ t : ℂ, ((1 + t) • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)).det =
            (1 + t) ^ (Fintype.card (Fin g ⊕ Fin g)) := by
          intro t; rw [Matrix.det_smul, Matrix.det_one, mul_one]
        have htr : Matrix.trace (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) =
            (Fintype.card (Fin g ⊕ Fin g) : ℂ) := by
          simp [Matrix.trace]
        rw [htr]
        have hadd : HasDerivAt (fun t : ℂ ↦ (1 : ℂ) + t) (1 : ℂ) 0 :=
          (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
        have hpow := hadd.fun_pow (Fintype.card (Fin g ⊕ Fin g))
        have hinv := hpow.fun_inv (by norm_num : ((1 : ℂ) + 0) ^ Fintype.card (Fin g ⊕ Fin g) ≠ 0)
        simp_rw [hdet_eq]
        simpa using hinv
      · filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
          (by norm_num : (1 : ℂ) + 0 ≠ 0)] with t ht
        have ht' : (1 : ℂ) + t ≠ 0 := ht
        let M : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℂ :=
          { val := (1 + t) • 1
            inv := (1 + t)⁻¹ • 1
            val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
              mul_inv_cancel₀ ht', one_smul]
            inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
              inv_mul_cancel₀ ht', one_smul] }
        refine ⟨M, ⟨Units.mk0 ((1 + t) * (1 + t)) (mul_ne_zero ht' ht'), ?_⟩, rfl⟩
        change ((1 + t) • (1 : Matrix _ _ ℂ))ᵀ * JC g * ((1 + t) • (1 : Matrix _ _ ℂ)) = _
        simp [Matrix.transpose_smul, smul_smul]
    have hsp_le : ∀ Y, Y ∈ LieAlgebra.Symplectic.sp (Fin g) ℂ → Y ∈ lieAlgebra (gspSubgroup g) := by
      intro Y hY
      have hY' : Y ∈ lieAlgebra (spSubgroup g) := (mem_lieAlgebra_spSubgroup_iff g Y).mpr hY
      intro P hP
      exact hY' P (fun A hA ↦ hP A (spSubgroup_le_gspSubgroup g hA))
    rintro X ⟨c, hX⟩
    have hsp : X - (c / 2) • (1 : Matrix _ _ ℂ) ∈ LieAlgebra.Symplectic.sp (Fin g) ℂ := by
      rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
      change (X - (c / 2) • 1)ᵀ * JC g = -(JC g * (X - (c / 2) • 1))
      rw [eq_neg_iff_add_eq_zero, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      have h2 : (c / 2) • JC g + (c / 2) • JC g = c • JC g := by
        rw [← add_smul]; ring_nf
      calc
        Xᵀ * JC g - (c / 2) • JC g + (JC g * X - (c / 2) • JC g)
            = (Xᵀ * JC g + JC g * X) - ((c / 2) • JC g + (c / 2) • JC g) := by abel
        _ = c • JC g - c • JC g := by rw [hX, h2]
        _ = 0 := sub_self _
    have hX_eq : X = (X - (c / 2) • 1) + (c / 2) • 1 := by abel
    rw [hX_eq]
    exact Submodule.add_mem _ (hsp_le _ hsp) (Submodule.smul_mem _ _ hOne)

/-- Exact characterization of `F0End (siegelRefFiltration g)`: a matrix preserves `F^1 = ℂ^g ⊕ 0`
iff its lower-left block `toBlocks₂₁ = 0`! -/
theorem mem_F0End_siegelRefFiltration_iff {g : ℕ}
    (X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    X ∈ F0End (siegelRefFiltration g) ↔ X.toBlocks₂₁ = 0 := by
  constructor
  · intro hX
    ext j i
    let e_i : (Fin g ⊕ Fin g) → ℂ := Pi.single (Sum.inl i) 1
    have he_mem : e_i ∈ siegelRefFiltration g 1 := by
      simp only [siegelRefFiltration, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte]
      intro k; simp [e_i]
    have hmul := hX 1 e_i he_mem
    simp only [siegelRefFiltration, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte] at hmul
    have hj : (X.mulVec e_i) (Sum.inr j) = 0 := hmul j
    simp only [Matrix.mulVec, dotProduct, e_i, Pi.single_apply, ↓reduceIte, mul_zero,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ] at hj
    exact hj
  · intro h21 p v hv
    by_cases hp0 : p ≤ 0
    · simp [siegelRefFiltration, hp0]
    · by_cases hp1 : p = 1
      · subst hp1
        simp only [siegelRefFiltration, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte] at hv ⊢
        intro j
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have h1 : ∑ i : Fin g, X (Sum.inr j) (Sum.inl i) * v (Sum.inl i) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have h0 : X (Sum.inr j) (Sum.inl i) = 0 := congr_fun (congr_fun h21 j) i
          rw [h0, zero_mul]
        have h2 : ∑ i : Fin g, X (Sum.inr j) (Sum.inr i) * v (Sum.inr i) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hv i, mul_zero]
        rw [h1, h2, add_zero]
      · simp only [siegelRefFiltration, hp0, hp1, ↓reduceIte, Submodule.mem_bot] at hv ⊢
        rw [hv, Matrix.mulVec_zero]

/-- **Exact Mumford-Tate Siegel Flag-Orbit Dimension:**
For every `g ≥ 1`, `flagOrbitDim (gspSubgroup g) (siegelRefFiltration g) = g * (g + 1) / 2`!
In particular: `1` (`g=1`), `3` (`g=2`), `6` (`g=3`), `10` (`g=4`)! -/
theorem flagOrbitDim_gspSubgroup (g : ℕ) (hg : 0 < g) :
    flagOrbitDim (gspSubgroup g) (siegelRefFiltration g) = g * (g + 1) / 2 := by
  unfold flagOrbitDim
  -- Define the surjective linear map `π : lieAlgebra (gspSubgroup g) →ₗ[ℂ] SymMatrices g`
  -- sending `A ↦ A.toBlocks₂₁`, whose kernel is EXACTLY `(F0End (siegelRefFiltration g)).comap subtype`!
  have hmem_sym : ∀ A : lieAlgebra (gspSubgroup g), A.1.toBlocks₂₁ ∈ SymMatrices g := by
    intro A
    have hA : A.1 ∈ gspLieSubmodule g := by rw [← lieAlgebra_gspSubgroup_eq g hg]; exact A.2
    rcases hA with ⟨c, hc⟩
    have hsp : A.1 - (c / 2) • 1 ∈ LieAlgebra.Symplectic.sp (Fin g) ℂ := by
      rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
      change (A.1 - (c / 2) • 1)ᵀ * JC g = -(JC g * (A.1 - (c / 2) • 1))
      rw [eq_neg_iff_add_eq_zero, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      have h2 : (c / 2) • JC g + (c / 2) • JC g = c • JC g := by rw [← add_smul]; ring_nf
      calc
        A.1ᵀ * JC g - (c / 2) • JC g + (JC g * A.1 - (c / 2) • JC g)
            = (A.1ᵀ * JC g + JC g * A.1) - ((c / 2) • JC g + (c / 2) • JC g) := by abel
        _ = c • JC g - c • JC g := by rw [hc, h2]
        _ = 0 := sub_self _
    have hR := ((mem_sp_iff_blocks _).mp hsp).2.1
    have heq21 : (A.1 - (c / 2) • (1 : Matrix _ _ ℂ)).toBlocks₂₁ = A.1.toBlocks₂₁ := by
      ext i j; simp [Matrix.toBlocks₂₁]
    change A.1.toBlocks₂₁ᵀ = A.1.toBlocks₂₁
    rwa [heq21] at hR
  let π : lieAlgebra (gspSubgroup g) →ₗ[ℂ] SymMatrices g :=
    { toFun := fun A ↦ ⟨A.1.toBlocks₂₁, hmem_sym A⟩
      map_add' := fun A B ↦ by ext i j; rfl
      map_smul' := fun c A ↦ by ext i j; rfl }
  have hker : LinearMap.ker π = (F0End (siegelRefFiltration g)).comap (lieAlgebra (gspSubgroup g)).subtype := by
    ext A
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      mem_F0End_siegelRefFiltration_iff, π, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff]
    rfl
  have hsurj : Function.Surjective π := by
    intro R
    have hR_sp : Matrix.fromBlocks 0 0 R.1 0 ∈ LieAlgebra.Symplectic.sp (Fin g) ℂ :=
      (mem_sp_iff_blocks _).mpr ⟨by simp, by simp; exact R.2, by simp⟩
    have hR_gsp : Matrix.fromBlocks 0 0 R.1 0 ∈ lieAlgebra (gspSubgroup g) := by
      rw [lieAlgebra_gspSubgroup_eq g hg]
      refine ⟨0, ?_⟩
      rw [zero_smul]
      rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
        Matrix.mul_neg] at hR_sp
      exact add_eq_zero_iff_eq_neg.mpr hR_sp
    refine ⟨⟨Matrix.fromBlocks 0 0 R.1 0, hR_gsp⟩, ?_⟩
    ext i j; simp [π]
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)
  rw [e.finrank_eq, finrank_symMatrices]

theorem flagOrbitDim_gsp_values :
    flagOrbitDim (gspSubgroup 1) (siegelRefFiltration 1) = 1 ∧
    flagOrbitDim (gspSubgroup 2) (siegelRefFiltration 2) = 3 ∧
    flagOrbitDim (gspSubgroup 3) (siegelRefFiltration 3) = 6 ∧
    flagOrbitDim (gspSubgroup 4) (siegelRefFiltration 4) = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [flagOrbitDim_gspSubgroup _ (by omega)]

end ConcreteSpGSp

/-! ### 4. Symplectic Block Grading, Jordan Triple Product from `sp_{2g}` Brackets, and Full-`W` Generation -/

section SymplecticJordanBracket

/-- Complex symmetric matrix predicate `Xᵀ = X`. -/
def IsComplexSymm {g : ℕ} (X : Matrix (Fin g) (Fin g) ℂ) : Prop := Xᵀ = X

/-- Embedding of the degree `0` block `gl_g(ℂ) ↪ sp_{2g}(ℂ)`: `P ↦ fromBlocks P 0 0 (-Pᵀ)`. -/
def spZero {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ) :
    LieAlgebra.Symplectic.sp (Fin g) ℂ :=
  ⟨Matrix.fromBlocks P 0 0 (-Pᵀ),
    (mem_sp_iff_blocks _).mpr ⟨by simp, by simp, by simp⟩⟩

theorem jordanTriple_isComplexSymm {g : ℕ} {X Y Z : Matrix (Fin g) (Fin g) ℂ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hZ : Zᵀ = Z) :
    (jordanTriple X Y Z)ᵀ = jordanTriple X Y Z := by
  have hYbar : (Y.map star)ᵀ = Y.map star := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact congr_arg star (congr_fun (congr_fun hY i) j)
  unfold jordanTriple
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, hX, hYbar, hZ, Matrix.mul_assoc, Matrix.mul_assoc,
    add_comm]

/-- Bracket `[spMinus X, spPlus Y] = spZero (-(Y * X))` inside `sp_{2g}(ℂ)`! -/
theorem sp_bracket_minus_plus {g : ℕ} {X Y : Matrix (Fin g) (Fin g) ℂ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    ⁅spMinus X hX, spPlus Y hY⁆ = spZero (-(Y * X)) := by
  apply Subtype.ext
  change Matrix.fromBlocks 0 0 X 0 * Matrix.fromBlocks 0 Y 0 0 -
      Matrix.fromBlocks 0 Y 0 0 * Matrix.fromBlocks 0 0 X 0 =
    Matrix.fromBlocks (-(Y * X)) 0 0 (-(-(Y * X))ᵀ)
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
    Matrix.transpose_neg, neg_neg, Matrix.transpose_mul, hX, hY]

/-- **the paper §7 Double-Bracket Identity (Proved Literally in `sp_{2g}(ℂ)`!):**
`⁅⁅spMinus X, spPlus Ȳ⁆, spMinus Z⁆ = spMinus (X * Ȳ * Z + Z * Ȳ * X) = spMinus (jordanTriple X Y Z)`! -/
theorem sp_double_bracket_eq_jordanTriple {g : ℕ} {X Y Z : Matrix (Fin g) (Fin g) ℂ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hZ : Zᵀ = Z) :
    have hYbar : (Y.map star)ᵀ = Y.map star := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
      exact congr_arg star (congr_fun (congr_fun hY i) j)
    ⁅⁅spMinus X hX, spPlus (Y.map star) hYbar⁆, spMinus Z hZ⁆ =
      spMinus (jordanTriple X Y Z) (jordanTriple_isComplexSymm hX hY hZ) := by
  intro hYbar
  rw [sp_bracket_minus_plus hX hYbar]
  apply Subtype.ext
  change Matrix.fromBlocks (-(Y.map star * X)) 0 0 (-(-(Y.map star * X))ᵀ) *
        Matrix.fromBlocks 0 0 Z 0 -
      Matrix.fromBlocks 0 0 Z 0 *
        Matrix.fromBlocks (-(Y.map star * X)) 0 0 (-(-(Y.map star * X))ᵀ) =
    Matrix.fromBlocks 0 0 (X * Y.map star * Z + Z * Y.map star * X) 0
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
    Matrix.transpose_neg, neg_neg, Matrix.transpose_mul, hX, hYbar, Matrix.mul_neg,
    Matrix.mul_assoc]

/-- **the paper §7 Full-`W` Generation Lemma (Proved Unconditionally!):**
If a `ℂ`-Lie subalgebra `𝔥 ≤ sp_{2g}(ℂ)` contains `spMinus X` and `spPlus X` for EVERY complex
symmetric matrix `X`, then `𝔥 = ⊤` (the full symplectic Lie algebra)! -/
theorem sp_full_minus_generates_sp {g : ℕ}
    (𝔥 : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin g) ℂ))
    (hMinus : ∀ (X : Matrix (Fin g) (Fin g) ℂ) (hX : Xᵀ = X), spMinus X hX ∈ 𝔥)
    (hPlus : ∀ (Y : Matrix (Fin g) (Fin g) ℂ) (hY : Yᵀ = Y), spPlus Y hY ∈ 𝔥) :
    𝔥 = ⊤ := by
  rw [eq_top_iff]
  -- First show `spZero (matUnit i j) ∈ 𝔥` for ALL `i, j : Fin g`!
  have hUnit : ∀ i j : Fin g, spZero (matUnit i j) ∈ 𝔥 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hM := hMinus (matUnit i i) (by ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm])
      have hP := hPlus (matUnit i i) (by ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm])
      have hbr := 𝔥.lie_mem hM hP
      rw [sp_bracket_minus_plus] at hbr
      have hmul : matUnit i i * matUnit i i = matUnit i i := by
        ext r c
        simp only [Matrix.mul_apply, matUnit_apply]
        rw [Finset.sum_eq_single i]
        · split_ifs <;> simp_all
        · intro k _ hki; simp [hki]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul] at hbr
      have hneg : spZero (matUnit i i) = -spZero (-matUnit i i) := by
        apply Subtype.ext; simp [spZero, Matrix.fromBlocks_neg]
      rw [hneg]
      exact 𝔥.neg_mem hbr
    · -- `matUnit i i * symmUnit i j = matUnit i j`!
      have hM := hMinus (symmUnit i j) (symmUnit_transpose i j)
      have hP := hPlus (matUnit i i) (by ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm])
      have hbr := 𝔥.lie_mem hM hP
      rw [sp_bracket_minus_plus] at hbr
      have hmul : matUnit i i * symmUnit i j = matUnit i j := by
        ext r c
        simp only [Matrix.mul_apply, matUnit_apply, symmUnit, hij, ↓reduceIte, Matrix.add_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hri : r = i
          · subst hri; by_cases hcj : c = j
            · subst hcj; simp [hij]
            · simp [hcj, hij]
          · simp [hri]
        · intro k _ hki; simp [hki]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul] at hbr
      have hneg : spZero (matUnit i j) = -spZero (-matUnit i j) := by
        apply Subtype.ext; simp [spZero, Matrix.fromBlocks_neg]
      rw [hneg]
      exact 𝔥.neg_mem hbr
  -- Hence `spZero P ∈ 𝔥` for ALL `P : Matrix (Fin g) (Fin g) ℂ`!
  have hZero : ∀ P : Matrix (Fin g) (Fin g) ℂ, spZero P ∈ 𝔥 := by
    intro P
    have hdecomp : spZero P = ∑ i : Fin g, ∑ j : Fin g, P i j • spZero (matUnit i j) := by
      apply Subtype.ext
      have hP : P = ∑ i : Fin g, ∑ j : Fin g, P i j • matUnit i j := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hjc; simp [hjc.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hir
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hir.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      change Matrix.fromBlocks P 0 0 (-Pᵀ) =
        (∑ i : Fin g, ∑ j : Fin g, P i j • Matrix.fromBlocks (matUnit i j) 0 0 (-(matUnit i j)ᵀ))
      conv_lhs => rw [hP]
      simp only [Matrix.transpose_sum, Matrix.transpose_smul]
      ext a b
      rcases a with a | a <;> rcases b with b | b <;>
        simp [Matrix.sum_apply, Matrix.smul_apply]
    rw [hdecomp]
    exact 𝔥.toSubmodule.sum_mem fun i _ ↦ 𝔥.toSubmodule.sum_mem fun j _ ↦
      𝔥.smul_mem _ (hUnit i j)
  -- Finally, every `A ∈ sp (Fin g) ℂ` is `spZero A₁₁ + spPlus A₁₂ + spMinus A₂₁`:
  intro A _
  rcases (mem_sp_iff_blocks A.1).mp A.2 with ⟨hQ, hR, hS⟩
  have hA_eq : A = spZero A.1.toBlocks₁₁ + spPlus A.1.toBlocks₁₂ hQ + spMinus A.1.toBlocks₂₁ hR := by
    apply Subtype.ext
    change A.1 = Matrix.fromBlocks A.1.toBlocks₁₁ 0 0 (-A.1.toBlocks₁₁ᵀ) +
      Matrix.fromBlocks 0 A.1.toBlocks₁₂ 0 0 +
      Matrix.fromBlocks 0 0 A.1.toBlocks₂₁ 0
    rw [Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp only [add_zero, zero_add]
    rw [← hS, Matrix.fromBlocks_toBlocks]
  rw [hA_eq]
  exact 𝔥.add_mem (𝔥.add_mem (hZero _) (hPlus _ hQ)) (hMinus _ hR)

end SymplecticJordanBracket

/-! ### 5. Full Takagi Unitary-Congruence Diagonalization & Hyperplane Obstruction (`g ≥ 3`) -/

section TakagiAndJordanObstruction

private def symBilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j

private lemma symBilin_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᵀ = A)
    (u v : EuclideanSpace ℂ (Fin n)) : symBilin A u v = symBilin A v u := by
  unfold symBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hji : A j i = A i j := congrFun (congrFun hA i) j
  rw [hji]; ring

private lemma symBilin_add_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    symBilin A (u₁ + u₂) v = symBilin A u₁ v + symBilin A u₂ v := by
  unfold symBilin; simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private lemma symBilin_add_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    symBilin A u (v₁ + v₂) = symBilin A u v₁ + symBilin A u v₂ := by
  unfold symBilin; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma symBilin_smul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    symBilin A (c • u) v = c * symBilin A u v := by
  unfold symBilin; simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma symBilin_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    symBilin A u (c • v) = c * symBilin A u v := by
  unfold symBilin
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma symBilin_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) : symBilin A u 0 = 0 := by simp [symBilin]

private lemma symBilin_eq_zero_of_isMaxOn_sphere {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᵀ = A) {v₀ : EuclideanSpace ℂ (Fin n)} (hv₀ : ‖v₀‖ = 1)
    (hmax : ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 →
      Complex.normSq (symBilin A v v) ≤ Complex.normSq (symBilin A v₀ v₀))
    {w : EuclideanSpace ℂ (Fin n)} (horth : inner ℂ v₀ w = 0) :
    symBilin A v₀ w = 0 := by
  by_cases hQ0 : symBilin A v₀ v₀ = 0
  · have hQall : ∀ v : EuclideanSpace ℂ (Fin n), symBilin A v v = 0 := by
      intro v
      by_cases hv : v = 0
      · subst hv; exact symBilin_zero_right A 0
      · have hnorm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
        let u : EuclideanSpace ℂ (Fin n) := ((‖v‖ : ℂ)⁻¹) • v
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hle := hmax u hu
        rw [hQ0, map_zero] at hle
        have hu0 : symBilin A u u = 0 :=
          Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
        rw [symBilin_smul_left, symBilin_smul_right] at hu0
        have hne : ((‖v‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left hne)).resolve_left hne
    have hpol : symBilin A (v₀ + w) (v₀ + w) =
        symBilin A v₀ v₀ + 2 * symBilin A v₀ w + symBilin A w w := by
      rw [symBilin_add_left, symBilin_add_right, symBilin_add_right, symBilin_comm hA w v₀]; ring
    rw [hQall (v₀ + w), hQall v₀, hQall w] at hpol
    have h2 : (2 : ℂ) * symBilin A v₀ w = 0 := by linear_combination -hpol
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · by_cases hw0 : w = 0
    · subst hw0; exact symBilin_zero_right A v₀
    · have hre_zero : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 → inner ℂ v₀ u = 0 →
          (symBilin A v₀ u * star (symBilin A v₀ v₀)).re = 0 := by
        intro u hu horthu
        let c0 : ℂ := symBilin A v₀ v₀
        let b0 : ℂ := symBilin A v₀ u
        let d0 : ℂ := symBilin A u u
        let γ : ℝ → EuclideanSpace ℂ (Fin n) :=
          fun t ↦ (Real.cos t : ℂ) • v₀ + (Real.sin t : ℂ) • u
        have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := by
          intro t
          have hinner_t : inner ℂ ((Real.cos t : ℂ) • v₀) ((Real.sin t : ℂ) • u) = 0 := by
            rw [inner_smul_left, inner_smul_right, horthu, mul_zero, mul_zero]
          have hsq : ‖γ t‖ ^ 2 = 1 := by
            dsimp only [γ]
            rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner_t]
            simp only [← sq, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv₀, hu, mul_one,
              sq_abs]
            exact Real.cos_sq_add_sin_sq t
          nlinarith [norm_nonneg (γ t)]
        have hQγ : ∀ t : ℝ, symBilin A (γ t) (γ t) =
            ((Real.cos t : ℂ) ^ 2) * c0 +
              (2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) * b0 +
              ((Real.sin t : ℂ) ^ 2) * d0 := by
          intro t
          dsimp only [γ, c0, b0, d0]
          rw [symBilin_add_left, symBilin_add_right, symBilin_add_right,
            symBilin_smul_left, symBilin_smul_right, symBilin_smul_left, symBilin_smul_right,
            symBilin_smul_left, symBilin_smul_right, symBilin_smul_left, symBilin_smul_right,
            symBilin_comm hA u v₀]
          ring
        let f : ℝ → ℝ := fun t ↦ Complex.normSq (symBilin A (γ t) (γ t))
        have hmax_f : IsLocalMax f 0 := by
          refine Filter.Eventually.of_forall fun t ↦ ?_
          have hγ0 : γ 0 = v₀ := by simp [γ]
          dsimp only [f]; rw [hγ0]; exact hmax (γ t) (hγ_norm t)
        let fre : ℝ → ℝ := fun t ↦
          (Real.cos t) ^ 2 * c0.re + (2 * Real.cos t * Real.sin t) * b0.re +
            (Real.sin t) ^ 2 * d0.re
        let fim : ℝ → ℝ := fun t ↦
          (Real.cos t) ^ 2 * c0.im + (2 * Real.cos t * Real.sin t) * b0.im +
            (Real.sin t) ^ 2 * d0.im
        have hf_eq : f = fun t ↦ (fre t) ^ 2 + (fim t) ^ 2 := by
          ext t; dsimp only [f, fre, fim]
          rw [hQγ t, Complex.normSq_apply]
          have hre_t : (((Real.cos t : ℂ) ^ 2) * c0 +
              (2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) * b0 +
              ((Real.sin t : ℂ) ^ 2) * d0).re = fre t := by
            simp only [fre, sq, Complex.add_re, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
          have him_t : (((Real.cos t : ℂ) ^ 2) * c0 +
              (2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) * b0 +
              ((Real.sin t : ℂ) ^ 2) * d0).im = fim t := by
            simp only [fim, sq, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
          rw [hre_t, him_t]; ring
        have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
        have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
        have hcos2 : HasDerivAt (fun t ↦ (Real.cos t) ^ 2) 0 0 := by simpa using hcos.fun_pow 2
        have hsin2 : HasDerivAt (fun t ↦ (Real.sin t) ^ 2) 0 0 := by simpa using hsin.fun_pow 2
        have hcs : HasDerivAt (fun t ↦ 2 * Real.cos t * Real.sin t) 2 0 := by
          have h1 : HasDerivAt (fun t ↦ 2 * Real.cos t) 0 0 := by simpa using hcos.const_mul 2
          simpa using HasDerivAt.fun_mul h1 hsin
        have hfre : HasDerivAt fre (2 * b0.re) 0 := by
          have h1 := HasDerivAt.fun_add (hcos2.mul_const c0.re) (hcs.mul_const b0.re)
          simpa [fre] using HasDerivAt.fun_add h1 (hsin2.mul_const d0.re)
        have hfim : HasDerivAt fim (2 * b0.im) 0 := by
          have h1 := HasDerivAt.fun_add (hcos2.mul_const c0.im) (hcs.mul_const b0.im)
          simpa [fim] using HasDerivAt.fun_add h1 (hsin2.mul_const d0.im)
        have hf_deriv : HasDerivAt f (2 * fre 0 * (2 * b0.re) + 2 * fim 0 * (2 * b0.im)) 0 := by
          rw [hf_eq]
          simpa [pow_one] using HasDerivAt.fun_add (hfre.fun_pow 2) (hfim.fun_pow 2)
        have hzero : 2 * fre 0 * (2 * b0.re) + 2 * fim 0 * (2 * b0.im) = 0 :=
          hmax_f.hasDerivAt_eq_zero hf_deriv
        have hfre0 : fre 0 = c0.re := by simp [fre]
        have hfim0 : fim 0 = c0.im := by simp [fim]
        rw [hfre0, hfim0] at hzero
        have : (b0 * star c0).re = b0.re * c0.re + b0.im * c0.im := by simp [Complex.mul_re]
        linarith
      have hwnorm : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℂ (Fin n) := ((‖w‖ : ℂ)⁻¹) • w
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwnorm.ne']
      have hu_orth : inner ℂ v₀ u = 0 := by simp [u, inner_smul_right, horth]
      have hre := hre_zero u hu_norm hu_orth
      have him_raw := hre_zero (Complex.I • u) (by simp [norm_smul, hu_norm])
        (by simp [inner_smul_right, hu_orth])
      rw [symBilin_smul_right] at him_raw
      have him : (symBilin A v₀ u * star (symBilin A v₀ v₀)).im = 0 := by
        have : (Complex.I * (symBilin A v₀ u * star (symBilin A v₀ v₀))).re =
            -(symBilin A v₀ u * star (symBilin A v₀ v₀)).im := by simp [Complex.mul_re]
        rw [mul_assoc] at him_raw; linarith
      have hprod0 : symBilin A v₀ u * star (symBilin A v₀ v₀) = 0 :=
        Complex.ext (by simpa using hre) (by simpa using him)
      have hBu0 : symBilin A v₀ u = 0 :=
        (mul_eq_zero.mp hprod0).resolve_right (star_ne_zero.mpr hQ0)
      rw [symBilin_smul_right] at hBu0
      exact (mul_eq_zero.mp hBu0).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr hwnorm.ne'))

/-- **Takagi / Autonne Unitary-Congruence Diagonalization (100% Unconditional):**
Every complex symmetric matrix `A` admits a unitary matrix `U` (`Uᴴ * U = 1`) such that
`Uᵀ * A * U` is diagonal. -/
theorem exists_unitary_congruence_diagonal :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), Aᵀ = A →
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ ∀ i j : Fin n, i ≠ j → (Uᵀ * A * U) i j = 0
  | 0, _, _ => ⟨1, by simp, fun i ↦ i.elim0⟩
  | n + 1, A, hA => by
    let S : Set (EuclideanSpace ℂ (Fin (n + 1))) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_nonempty : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
    have hcont_Q : Continuous (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ symBilin A v v) := by
      unfold symBilin
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      have hpi : ∀ k : Fin (n + 1), Continuous (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v k) :=
        fun k ↦ PiLp.continuous_apply 2 (fun _ ↦ ℂ) k
      exact ((hpi i).mul continuous_const).mul (hpi j)
    obtain ⟨v₀, hv₀S, hv₀max⟩ := hS_compact.exists_isMaxOn hS_nonempty
      (Complex.continuous_normSq.comp hcont_Q).continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀S
    have hmax : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖v‖ = 1 →
        Complex.normSq (symBilin A v v) ≤ Complex.normSq (symBilin A v₀ v₀) :=
      fun v hv ↦ hv₀max (by simpa [S] using hv)
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := (Submodule.span ℂ {v₀})ᗮ
    have hdimK : Module.finrank ℂ K = n := by
      have hspan_dim : Module.finrank ℂ (Submodule.span ℂ ({v₀} : Set _)) = 1 := by
        rw [finrank_span_singleton]
        intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({v₀} : Set _))
      rw [finrank_euclideanSpace_fin, hspan_dim] at hadd
      change 1 + Module.finrank ℂ K = n + 1 at hadd; omega
    let bK : OrthonormalBasis (Fin n) ℂ K :=
      (stdOrthonormalBasis ℂ K).reindex (Fintype.equivFinOfCardEq (by simp [hdimK]))
    let col : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
      Fin.cases v₀ (fun j ↦ (bK j : EuclideanSpace ℂ (Fin (n + 1))))
    have hcol_ortho : Orthonormal ℂ col := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [col, inner_self_eq_norm_sq_to_K, hv₀_norm]
      · have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bK j').2
        simpa [col, (Fin.succ_ne_zero j').symm] using h0
      · have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK i').2
        simpa [col, Fin.succ_ne_zero i'] using h0
      · simpa [col, Submodule.coe_inner] using (orthonormal_iff_ite.mp bK.orthonormal) i' j'
    let U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c ↦ col c r
    have hU₁_unitary : U₁ᴴ * U₁ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : inner ℂ (col i) (col j) = ∑ k : Fin (n + 1), star (col i k) * col j k := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ by simp [RCLike.inner_apply, mul_comm]
      have h := (orthonormal_iff_ite.mp hcol_ortho) i j
      rw [hinner] at h
      simpa [U₁, Matrix.conjTranspose_apply] using h
    have hU₁_entry : ∀ i j : Fin (n + 1), (U₁ᵀ * A * U₁) i j = symBilin A (col i) (col j) := by
      intro i j; unfold symBilin
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U₁, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hrow0 : ∀ j : Fin n, (U₁ᵀ * A * U₁) 0 j.succ = 0 := fun j ↦ by
      rw [hU₁_entry]
      exact symBilin_eq_zero_of_isMaxOn_sphere hA hv₀_norm hmax
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bK j).2)
    have hcol0 : ∀ i : Fin n, (U₁ᵀ * A * U₁) i.succ 0 = 0 := fun i ↦ by
      rw [hU₁_entry, symBilin_comm hA, ← hU₁_entry]; exact hrow0 i
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U₁ᵀ * A * U₁
    let A' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ M i.succ j.succ
    have hA' : A'ᵀ = A' := by
      ext i j; simp only [Matrix.transpose_apply, A', Matrix.of_apply, M]
      have hM : Mᵀ = M := by simp [M, Matrix.mul_assoc, Matrix.transpose_mul, hA]
      exact congrFun (congrFun hM i.succ) j.succ
    obtain ⟨U₂, hU₂_unit, hU₂_diag⟩ := exists_unitary_congruence_diagonal A' hA'
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases (0 : ℂ) (fun j' ↦ U₂ i' j') j) i
    have hV_unit : Vᴴ * V = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [V]
      · simp [V, (Fin.succ_ne_zero j').symm]
      · simp [V, Fin.succ_ne_zero i']
      · have h := congrFun (congrFun hU₂_unit i') j'
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simpa [V, Matrix.conjTranspose_apply] using h
    refine ⟨U₁ * V, ?_, ?_⟩
    · calc
        (U₁ * V)ᴴ * (U₁ * V) = Vᴴ * (U₁ᴴ * U₁) * V := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hU₁_unitary, Matrix.mul_one, hV_unit]
    · intro i j
      have hrew : (U₁ * V)ᵀ * A * (U₁ * V) = Vᵀ * M * V := by
        simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hrew]
      have hMV : ∀ r c : Fin (n + 1),
          (Vᵀ * M * V) r c = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), V a r * M a b * V b c := by
        intro r c; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hMV]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro hij; exact (hij rfl).elim
      · intro _
        rw [Fin.sum_univ_succ]
        have h1 : ∑ b : Fin (n + 1), V 0 0 * M 0 b * V b j'.succ = 0 := by
          rw [Fin.sum_univ_succ]
          have h0 : V 0 0 * M 0 0 * V 0 j'.succ = 0 := by simp [V]
          rw [h0, zero_add]
          refine Finset.sum_eq_zero fun b' _ ↦ ?_
          have hm : M 0 b'.succ = 0 := hrow0 b'
          simp [hm]
        have h2 : ∀ a' : Fin n, ∑ b : Fin (n + 1), V a'.succ 0 * M a'.succ b * V b j'.succ = 0 := by
          intro a'; simp [V]
        simp [h1, h2]
      · intro _
        rw [Fin.sum_univ_succ]
        have h1 : ∑ b : Fin (n + 1), V 0 i'.succ * M 0 b * V b 0 = 0 := by simp [V]
        have h2 : ∀ a' : Fin n, ∑ b : Fin (n + 1), V a'.succ i'.succ * M a'.succ b * V b 0 = 0 := by
          intro a'; rw [Fin.sum_univ_succ]
          have h0 : M a'.succ 0 = 0 := hcol0 a'
          simp [V, h0]
        simp [h1, h2]
      · intro hij
        have hsub := hU₂_diag i' j' (fun h ↦ hij (congrArg Fin.succ h))
        rw [Fin.sum_univ_succ]
        have h0 : ∑ b : Fin (n + 1), V 0 i'.succ * M 0 b * V b j'.succ = 0 := by simp [V]
        rw [h0, zero_add]
        have hsum : ∑ a' : Fin n, ∑ b : Fin (n + 1),
            V a'.succ i'.succ * M a'.succ b * V b j'.succ = (U₂ᵀ * A' * U₂) i' j' := by
          simp only [Fin.sum_univ_succ, V, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply,
            mul_zero, zero_add]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, A', Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hsum, hsub]

private lemma symmUnit_ne_apply {g : ℕ} {i j : Fin g} (hij : i ≠ j) (r c : Fin g) :
    symmUnit i j r c =
      (if r = i ∧ c = j then (1 : ℂ) else 0) + (if r = j ∧ c = i then 1 else 0) := by
  simp [symmUnit, hij, matUnit_apply]

private lemma symmUnit_conj {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    (symmUnit i j).map star = symmUnit i j := by
  ext r c; rw [Matrix.map_apply, symmUnit_ne_apply hij]; split_ifs <;> simp

/-- **the paper §7 Displayed Triple-Product Identity:**
For pairwise distinct `i, j, k : Fin g`, `jordanTriple S_{ij} S_{jk} S_{ki} = 2 E_{ii}`. -/
theorem jordanTriple_symmUnits {g : ℕ} {i j k : Fin g}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    jordanTriple (symmUnit i j) (symmUnit j k) (symmUnit k i) = (2 : ℂ) • matUnit i i := by
  have hki : k ≠ i := hik.symm
  unfold jordanTriple
  rw [symmUnit_conj hjk]
  ext r c
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    symmUnit_ne_apply hij, symmUnit_ne_apply hjk, symmUnit_ne_apply hki,
    matUnit_apply, Finset.sum_mul]
  have hterm1 : ∑ a : Fin g, ∑ b : Fin g,
      ((if r = i ∧ b = j then (1 : ℂ) else 0) + (if r = j ∧ b = i then 1 else 0)) *
      ((if b = j ∧ a = k then 1 else 0) + (if b = k ∧ a = j then 1 else 0)) *
      ((if a = k ∧ c = i then 1 else 0) + (if a = i ∧ c = k then 1 else 0)) =
      if r = i ∧ c = i then 1 else 0 := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · by_cases hr : r = i
        · subst hr; by_cases hc : c = r
          · subst hc; simp [hij.symm, hjk, hki]
          · simp [hc, hij.symm, hjk, hki]
        · by_cases hc : c = i
          · subst hc; simp [hr, hij.symm, hjk, hki]
          · simp [hr, hc, hjk, hki]
      · intro b _ hbj; simp [hbj, hjk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ hak
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases haj : a = j
      · subst haj; by_cases hbk : b = k
        · subst hbk; simp [hki, hjk, hjk.symm, hij.symm]
        · simp [hbk, hjk]
      · simp [hak, haj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hterm2 : ∑ a : Fin g, ∑ b : Fin g,
      ((if r = k ∧ b = i then (1 : ℂ) else 0) + (if r = i ∧ b = k then 1 else 0)) *
      ((if b = j ∧ a = k then 1 else 0) + (if b = k ∧ a = j then 1 else 0)) *
      ((if a = i ∧ c = j then 1 else 0) + (if a = j ∧ c = i then 1 else 0)) =
      if r = i ∧ c = i then 1 else 0 := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · by_cases hr : r = i
        · subst hr; by_cases hc : c = r
          · subst hc; simp [hij, hjk, hki.symm]
          · simp [hc, hij.symm, hjk, hki.symm]
        · by_cases hc : c = i
          · subst hc; simp [hr, hij, hjk, hki]
          · simp [hr, hc, hjk, hki]
      · intro b _ hbk; simp [hbk, hjk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ haj
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hak : a = k
      · subst hak; by_cases hbj : b = j
        · subst hbj; simp [hki, hjk, hjk.symm, hij.symm]
        · simp [hbj, hjk.symm]
      · simp [haj, hak]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hterm1, hterm2]; split_ifs <;> ring

private lemma unitary_congruence_triple {g : ℕ} {U X Y Z : Matrix (Fin g) (Fin g) ℂ}
    (hU : Uᴴ * U = 1) :
    (Uᵀ * X * U) * (Uᵀ * Y * U).map star * (Uᵀ * Z * U) =
      Uᵀ * (X * Y.map star * Z) * U := by
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUbarUt : U.map star * Uᵀ = 1 := by
    have ht := congrArg Matrix.transpose hU
    rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
    have hconj_t : (Uᴴ)ᵀ = U.map star := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj_t] at ht; exact mul_eq_one_comm.mp ht
  have hmap_mul : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B ↦ by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hconjUt : (Uᵀ).map star = Uᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  calc
    (Uᵀ * X * U) * (Uᵀ * Y * U).map star * (Uᵀ * Z * U)
        = (Uᵀ * X * U) * ((Uᵀ).map star * Y.map star * U.map star) * (Uᵀ * Z * U) := by
          rw [hmap_mul, hmap_mul]
    _ = Uᵀ * X * (U * Uᴴ) * Y.map star * (U.map star * Uᵀ) * Z * U := by
          rw [hconjUt]; simp [Matrix.mul_assoc]
    _ = Uᵀ * (X * Y.map star * Z) * U := by
          rw [hUUh, hUbarUt]; simp [Matrix.mul_assoc]

/-- **the paper §7 Hyperplane Obstruction (`g ≥ 3`, 100% Unconditional):**
For `g ≥ 3`, NO hyperplane `ker(X ↦ tr(A X))` (`A ∈ Sym_g(ℂ) \ {0}`) in `Sym_g(ℂ)` is closed
under the Jordan triple product `X Ȳ Z + Z Ȳ X`. -/
theorem jordan_triple_no_hyperplane (g : ℕ) (hg : 3 ≤ g)
    (A : Matrix (Fin g) (Fin g) ℂ) (hAsym : Aᵀ = A) (hAne : A ≠ 0) :
    ¬ (∀ X Y Z : Matrix (Fin g) (Fin g) ℂ,
        Xᵀ = X → Yᵀ = Y → Zᵀ = Z →
        (A * X).trace = 0 → (A * Y).trace = 0 → (A * Z).trace = 0 →
        (A * jordanTriple X Y Z).trace = 0) := by
  intro hclosed
  obtain ⟨U, hUunit, hDoff⟩ := exists_unitary_congruence_diagonal A hAsym
  let D : Matrix (Fin g) (Fin g) ℂ := Uᵀ * A * U
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hUunit
  have hUbarUt : U.map star * Uᵀ = 1 := by
    have ht := congrArg Matrix.transpose hUunit
    rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
    have hconj_t : (Uᴴ)ᵀ = U.map star := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj_t] at ht; exact mul_eq_one_comm.mp ht
  have hUtUbar : Uᵀ * U.map star = 1 := mul_eq_one_comm.mp hUbarUt
  have hA_eq : A = U.map star * D * Uᴴ := by
    symm
    calc U.map star * D * Uᴴ = (U.map star * Uᵀ) * A * (U * Uᴴ) := by simp [D, Matrix.mul_assoc]
      _ = A := by rw [hUbarUt, hUUh]; simp
  have htr_map : ∀ X : Matrix (Fin g) (Fin g) ℂ, (A * (U * X * Uᵀ)).trace = (D * X).trace := by
    intro X
    calc
      (A * (U * X * Uᵀ)).trace
          = (U.map star * D * (Uᴴ * U) * X * Uᵀ).trace := by rw [hA_eq]; simp [Matrix.mul_assoc]
      _ = (U.map star * (D * X * Uᵀ)).trace := by rw [hUunit]; simp [Matrix.mul_assoc]
      _ = ((D * X * Uᵀ) * U.map star).trace := Matrix.trace_mul_comm _ _
      _ = (D * X * (Uᵀ * U.map star)).trace := by simp [Matrix.mul_assoc]
      _ = (D * X).trace := by rw [hUtUbar, Matrix.mul_one]
  have hUt_unit : (Uᵀ)ᴴ * Uᵀ = 1 := by
    have : (Uᵀ)ᴴ = U.map star := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [this]; exact hUbarUt
  have hDclosed : ∀ X Y Z : Matrix (Fin g) (Fin g) ℂ,
      Xᵀ = X → Yᵀ = Y → Zᵀ = Z →
      (D * X).trace = 0 → (D * Y).trace = 0 → (D * Z).trace = 0 →
      (D * jordanTriple X Y Z).trace = 0 := by
    intro X Y Z hX hY hZ hDX hDY hDZ
    let X' := U * X * Uᵀ; let Y' := U * Y * Uᵀ; let Z' := U * Z * Uᵀ
    have h1 := hclosed X' Y' Z'
      (by simp [X', Matrix.transpose_mul, Matrix.mul_assoc, hX])
      (by simp [Y', Matrix.transpose_mul, Matrix.mul_assoc, hY])
      (by simp [Z', Matrix.transpose_mul, Matrix.mul_assoc, hZ])
      (by rw [htr_map]; exact hDX) (by rw [htr_map]; exact hDY) (by rw [htr_map]; exact hDZ)
    have htr1 := unitary_congruence_triple (U := Uᵀ) (X := X) (Y := Y) (Z := Z) hUt_unit
    have htr2 := unitary_congruence_triple (U := Uᵀ) (X := Z) (Y := Y) (Z := X) hUt_unit
    unfold jordanTriple at h1 ⊢
    simp only [Matrix.transpose_transpose] at htr1 htr2
    rw [show X' * Y'.map star * Z' = U * (X * Y.map star * Z) * Uᵀ from htr1,
      show Z' * Y'.map star * X' = U * (Z * Y.map star * X) * Uᵀ from htr2,
      show U * (X * Y.map star * Z) * Uᵀ + U * (Z * Y.map star * X) * Uᵀ =
        U * (X * Y.map star * Z + Z * Y.map star * X) * Uᵀ by simp [Matrix.mul_add, Matrix.add_mul],
      htr_map] at h1
    exact h1
  have hD_symUnit : ∀ i j : Fin g, i ≠ j → (D * symmUnit i j).trace = 0 := by
    intro i j hij; rw [Matrix.trace]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, symmUnit_ne_apply hij]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs
      have h1 : ¬ (r = i ∧ r = j) := fun ⟨hri, hrj⟩ ↦ hij (hri.symm.trans hrj)
      have h2 : ¬ (r = j ∧ r = i) := fun ⟨hrj, hri⟩ ↦ hij (hri.symm.trans hrj)
      simp [h1, h2]
    · have hDrs : D r s = 0 := hDoff r s hrs
      rw [hDrs, zero_mul]
  have hD_diag : ∀ i : Fin g, D i i = 0 := by
    intro i
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by simp; omega : 1 < Fintype.card (Fin g))
    obtain ⟨j, hji⟩ : ∃ j : Fin g, j ≠ i :=
      if hai : a = i then ⟨b, fun h ↦ hab (hai.trans h.symm)⟩ else ⟨a, hai⟩
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin g, k ≠ i ∧ k ≠ j := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin g)) ⊆ {i, j} := fun x _ ↦
        if hxi : x = i then by simp [hxi] else by simp [hall x hxi]
      have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      simp at hle; omega
    have hres := hDclosed (symmUnit i j) (symmUnit j k) (symmUnit k i)
      (symmUnit_transpose i j) (symmUnit_transpose j k) (symmUnit_transpose k i)
      (hD_symUnit i j hji.symm) (hD_symUnit j k hkj.symm) (hD_symUnit k i hki)
    rw [jordanTriple_symmUnits hji.symm hkj.symm hki.symm] at hres
    have htr_unit : (D * ((2 : ℂ) • matUnit i i)).trace = 2 * D i i := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
      rw [Matrix.trace, Finset.sum_eq_single i]
      · simp [Matrix.diag_apply, Matrix.mul_apply, matUnit_apply]
      · intro r _ hri; simp only [Matrix.diag_apply, Matrix.mul_apply, matUnit_apply]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [hri]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [htr_unit] at hres
    exact (mul_eq_zero.mp hres).resolve_left (by norm_num)
  have hD0 : D = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hD_diag i
    · exact hDoff i j hij
  apply hAne; rw [hA_eq, hD0]; simp

/-- **the paper §7 Codimension `≥ 2` Theorem for Proper Hodge-Stable Lie Subalgebras of `sp_{2g}(ℂ)` (`g ≥ 3`):**
For `g ≥ 3`, if `𝔥 < ⊤` is ANY proper `ℂ`-Lie subalgebra of `sp_{2g}(ℂ)` whose negative tangent
space `W = { X ∈ Sym_g(ℂ) | spMinus X ∈ 𝔥 }` is real-conjugate stable (`X ∈ W → spPlus X̄ ∈ 𝔥`),
then `dim_ℂ W + 2 ≤ g * (g + 1) / 2`! -/
theorem sp_proper_hodge_subalgebra_codim_ge_two (g : ℕ) (hg : 3 ≤ g)
    (𝔥 : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin g) ℂ))
    (hproper : 𝔥 < ⊤)
    (hconj : ∀ (X : Matrix (Fin g) (Fin g) ℂ) (hX : Xᵀ = X),
      spMinus X hX ∈ 𝔥 →
      spPlus (X.map star) (transpose_map_star hX) ∈ 𝔥) :
    Module.finrank ℂ (spNegSubmodule g 𝔥) + 2 ≤ g * (g + 1) / 2 := by
  set W : Submodule ℂ (SymMatrices g) := spNegSubmodule g 𝔥
  have hdim_tot : Module.finrank ℂ (SymMatrices g) = g * (g + 1) / 2 := finrank_symMatrices g
  have hle : Module.finrank ℂ W ≤ Module.finrank ℂ (SymMatrices g) := Submodule.finrank_le W
  -- Step 1: `W` is closed under `jordanTriple`!
  have hW_jordan : ∀ X Y Z : SymMatrices g, X ∈ W → Y ∈ W → Z ∈ W →
      (⟨jordanTriple X.1 Y.1 Z.1, jordanTriple_isComplexSymm X.2 Y.2 Z.2⟩ : SymMatrices g) ∈ W := by
    intro X Y Z hX hY hZ
    change spMinus (jordanTriple X.1 Y.1 Z.1) _ ∈ 𝔥
    rw [← sp_double_bracket_eq_jordanTriple X.2 Y.2 Z.2]
    exact 𝔥.lie_mem (𝔥.lie_mem hX (hconj Y.1 Y.2 hY)) hZ
  -- Step 2: `W ≠ ⊤` (else `𝔥 = ⊤` by `sp_full_minus_generates_sp`)!
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    apply hproper.ne
    apply sp_full_minus_generates_sp 𝔥
    · intro X hX
      have : (⟨X, hX⟩ : SymMatrices g) ∈ W := htop ▸ Submodule.mem_top
      exact this
    · intro Y hY
      have hYbar : (Y.map star)ᵀ = Y.map star := by
        ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
        exact congr_arg star (congr_fun (congr_fun hY i) j)
      have hM : spMinus (Y.map star) hYbar ∈ 𝔥 := by
        have : (⟨Y.map star, hYbar⟩ : SymMatrices g) ∈ W := htop ▸ Submodule.mem_top
        exact this
      have hP := hconj (Y.map star) hYbar hM
      have hinv : (Y.map star).map star = Y := by ext i j; simp
      have hPeq : spPlus Y hY = spPlus ((Y.map star).map star) (by rw [hinv]; exact hY) := by
        apply Subtype.ext; change Matrix.fromBlocks 0 Y 0 0 = Matrix.fromBlocks 0 ((Y.map star).map star) 0 0
        rw [hinv]
      rw [hPeq]; exact hP
  -- Step 3: `finrank W ≠ finrank (SymMatrices g)`!
  have hlt : Module.finrank ℂ W < Module.finrank ℂ (SymMatrices g) := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)
    rwa [finrank_top] at h
  -- Step 4: `finrank W + 1 ≠ finrank (SymMatrices g)` (else `W` is a hyperplane `ker(tr(A·-))`)!
  have hne_hyp : Module.finrank ℂ W + 1 ≠ Module.finrank ℂ (SymMatrices g) := by
    intro hhyp
    -- Quotient `SymMatrices g ⧸ W` has dimension `1`, hence admits a nonzero linear functional
    -- `ψ : SymMatrices g →ₗ[ℂ] ℂ` with `ker ψ = W`!
    have hq_dim : Module.finrank ℂ (SymMatrices g ⧸ W) = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      omega
    let eQ : (SymMatrices g ⧸ W) ≃ₗ[ℂ] ℂ :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hq_dim, Module.finrank_self])
    let ψ : SymMatrices g →ₗ[ℂ] ℂ := eQ.toLinearMap.comp W.mkQ
    have hkerψ : ∀ X : SymMatrices g, ψ X = 0 ↔ X ∈ W := by
      intro X
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    -- Represent `ψ(X) = (A * X).trace` for a symmetric matrix `A`!
    let A : Matrix (Fin g) (Fin g) ℂ :=
      Matrix.of fun i j ↦
        if i = j then ψ ⟨matUnit i i, by ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm]⟩
        else (1 / 2 : ℂ) * ψ ⟨symmUnit i j, symmUnit_transpose i j⟩
    have hAsym : Aᵀ = A := by
      ext i j
      simp only [Matrix.transpose_apply, A, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        have hsym : symmUnit j i = symmUnit i j := by
          simp [symmUnit, hij, hji, add_comm]
        simp [hij, hji, hsym]
    have htr_eq : ∀ X : SymMatrices g, (A * X.1).trace = ψ X := by
      intro X
      -- Expand `X = ∑_i X_{ii} E_{ii} + ∑_{i < j} X_{ij} S_{ij}`!
      have hX_sum : (2 : ℂ) • X =
          ∑ i : Fin g, ∑ j : Fin g,
            X.1 i j • (⟨if i = j then (2 : ℂ) • matUnit i i else symmUnit i j, by
              split_ifs with hij
              · subst hij; ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm]
              · exact symmUnit_transpose i j⟩ : SymMatrices g) := by
        apply Subtype.ext
        rw [Submodule.coe_smul, AddSubmonoidClass.coe_finsetSum]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        ext r c
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        by_cases hrc : r = c
        · subst hrc
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single r]
            · simp [matUnit_apply, mul_comm]
            · intro j _ hjr; simp [hjr.symm, symmUnit_ne_apply (Ne.symm hjr)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hir
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp [matUnit_apply, hir.symm]
            · simp [hij, symmUnit_ne_apply hij, hir.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hterm : ∀ i j : Fin g,
              X.1 i j * (if i = j then (2 : ℂ) • matUnit i i else symmUnit i j) r c =
              (if (i = r ∧ j = c) ∨ (i = c ∧ j = r) then X.1 i j else 0) := by
            intro i j
            by_cases hij : i = j
            · subst hij
              have hnot : ¬ ((i = r ∧ i = c) ∨ (i = c ∧ i = r)) := by
                rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
                · exact hrc h
                · exact hrc h.symm
              have hnot2 : ¬ (r = i ∧ c = i) := fun ⟨h1, h2⟩ ↦ hrc (h1.trans h2.symm)
              simp [hnot, hnot2, matUnit_apply]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), symmUnit_ne_apply hij]
              by_cases h1 : r = i ∧ c = j
              · rcases h1 with ⟨rfl, rfl⟩
                have h2 : ¬ (r = c ∧ c = r) := fun ⟨h, _⟩ ↦ hrc h
                simp [h2]
              · by_cases h2 : r = j ∧ c = i
                · rcases h2 with ⟨rfl, rfl⟩
                  have h3 : ¬ (r = c ∧ c = r) := fun ⟨h, _⟩ ↦ hrc h
                  simp [h3]
                · have h3 : ¬ ((i = r ∧ j = c) ∨ (i = c ∧ j = r)) := by
                    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · exact h1 ⟨rfl, rfl⟩
                    · exact h2 ⟨rfl, rfl⟩
                  simp [h1, h2, h3]
          simp_rw [hterm]
          have hpair : ∑ i : Fin g, ∑ j : Fin g,
              (if (i = r ∧ j = c) ∨ (i = c ∧ j = r) then X.1 i j else 0) = X.1 r c + X.1 c r := by
            rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero]
            have hfilt : (Finset.univ.filter fun p : Fin g × Fin g ↦
                (p.1 = r ∧ p.2 = c) ∨ (p.1 = c ∧ p.2 = r)) = {(r, c), (c, r)} := by
              ext ⟨a, b⟩; simp [Prod.ext_iff]
            rw [hfilt, Finset.sum_pair (by intro h; exact hrc (Prod.mk.inj h).1)]
          rw [hpair, show X.1 c r = X.1 r c from congr_fun (congr_fun X.2 r) c]; ring
      have hψ2 : 2 * ψ X = ∑ i : Fin g, ∑ j : Fin g,
          X.1 i j * (if i = j then 2 * A i i else 2 * A i j) := by
        have h1 := congr_arg ψ hX_sum
        rw [map_smul, map_sum] at h1
        simp only [smul_eq_mul, map_sum, map_smul] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        by_cases hij : i = j
        · subst hij
          have heq : (⟨if i = i then (2 : ℂ) • matUnit i i else symmUnit i i, by
              split_ifs with h
              · ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm]
              · exact symmUnit_transpose i i⟩ : SymMatrices g) =
              (2 : ℂ) • ⟨matUnit i i, by ext r c; simp [Matrix.transpose_apply, matUnit_apply, and_comm]⟩ := by
            apply Subtype.ext; simp
          rw [heq, map_smul]; simp [A]
        · simp [A, hij]
      have htr : (A * X.1).trace = ∑ i : Fin g, ∑ j : Fin g, A i j * X.1 i j := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show X.1 j i = X.1 i j from congr_fun (congr_fun X.2 i) j]
      rw [htr]
      have hmul2 : 2 * (∑ i : Fin g, ∑ j : Fin g, A i j * X.1 i j) = 2 * ψ X := by
        rw [hψ2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hij <;> [subst hij; skip] <;> ring
      exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hmul2)
    have hAne : A ≠ 0 := by
      intro hA0
      have hψ0 : ∀ X : SymMatrices g, ψ X = 0 := fun X ↦ by
        rw [← htr_eq X, hA0, Matrix.zero_mul, Matrix.trace_zero]
      apply hW_ne_top
      rw [eq_top_iff]
      intro X _
      exact (hkerψ X).mp (hψ0 X)
    -- Apply `jordan_triple_no_hyperplane`!
    apply jordan_triple_no_hyperplane g hg A hAsym hAne
    intro X Y Z hX hY hZ hAX hAY hAZ
    have hXW : (⟨X, hX⟩ : SymMatrices g) ∈ W := (hkerψ _).mp (by rwa [← htr_eq])
    have hYW : (⟨Y, hY⟩ : SymMatrices g) ∈ W := (hkerψ _).mp (by rwa [← htr_eq])
    have hZW : (⟨Z, hZ⟩ : SymMatrices g) ∈ W := (hkerψ _).mp (by rwa [← htr_eq])
    have hJW := hW_jordan ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ hXW hYW hZW
    rw [htr_eq ⟨jordanTriple X Y Z, jordanTriple_isComplexSymm hX hY hZ⟩]
    exact (hkerψ _).mpr hJW
  omega

end TakagiAndJordanObstruction

/-! ### 6. Subdirect Product Lemma (Goursat for Pairwise Non-Isomorphic Simple Lie Algebras) -/

section SubdirectProductSimpleLie

/-- Pointwise `LieRing` instance on a dependent product `∀ i : ι, L i` of Lie rings. -/
@[simp]
private lemma pi_lie_apply {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)]
    (x y : ∀ i, L i) (i : ι) : ⁅x, y⁆ i = ⁅x i, y i⁆ := rfl

/-- Auxiliary inductive step for the Subdirect Product Lemma on `n = Fintype.card ι` factors. -/
private theorem subdirect_product_eq_top_aux {K : Type*} [Field K] :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (_ : Fintype.card ι = n)
      (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)]
      [∀ i, LieAlgebra.IsSimple K (L i)]
      (_ : ∀ i j : ι, i ≠ j → IsEmpty (L i ≃ₗ⁅K⁆ L j))
      (H : LieSubalgebra K (∀ i, L i))
      (_ : ∀ i : ι, ∀ y : L i, ∃ x ∈ H, x i = y),
      H = ⊤
  | 0, ι, _, _, hcard, L, _, _, _, _, H, _ => by
      rw [eq_top_iff]
      intro x _
      have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      have hx0 : x = 0 := funext fun i ↦ hempty.elim i
      rw [hx0]; exact H.zero_mem
  | n + 1, ι, _, _, hcard, L, _, _, _, hNonIso, H, hSurj => by
      have hSingle : ∀ j : ι, ∀ y : L j, Pi.single j y ∈ H := by
        intro j
        let Ij : LieIdeal K (L j) :=
          { carrier := { y | Pi.single j y ∈ H }
            add_mem' := fun {a b} ha hb ↦ by change Pi.single j (a + b) ∈ H; rw [Pi.single_add]; exact H.add_mem ha hb
            zero_mem' := by change Pi.single j (0 : L j) ∈ H; rw [Pi.single_zero]; exact H.zero_mem
            smul_mem' := fun c {a} ha ↦ by change Pi.single j (c • a) ∈ H; rw [Pi.single_smul]; exact H.smul_mem c ha
            lie_mem := fun {a b} hb ↦ by
              rcases hSurj j a with ⟨x, hxH, hxj⟩
              have hmem : ⁅x, Pi.single j b⁆ ∈ H := H.lie_mem hxH hb
              have heq : ⁅x, Pi.single j b⁆ = Pi.single j ⁅a, b⁆ := by
                ext i
                rw [pi_lie_apply]
                by_cases hij : i = j
                · subst hij; simp [hxj]
                · simp [Pi.single_eq_of_ne hij]
              change Pi.single j ⁅a, b⁆ ∈ H
              rwa [← heq] }
        rcases (inferInstance : LieAlgebra.IsSimple K (L j)).eq_bot_or_eq_top Ij with hbot | htop
        · exfalso
          have hKk_top_or_bot : ∀ k : ι, k ≠ j →
              (∀ z : L k, ∃ x ∈ H, x k = z ∧ x j = 0) ∨
              (∀ x ∈ H, x j = 0 → x k = 0) := by
            intro k _
            let Kk : LieIdeal K (L k) :=
              { carrier := { z | ∃ x ∈ H, x k = z ∧ x j = 0 }
                add_mem' := fun {a b} ⟨xa, hxa, hxk, hxj⟩ ⟨xb, hxb, hxbk, hxbj⟩ ↦
                  ⟨xa + xb, H.add_mem hxa hxb, by simp [hxk, hxbk], by simp [hxj, hxbj]⟩
                zero_mem' := ⟨0, H.zero_mem, rfl, rfl⟩
                smul_mem' := fun c {a} ⟨xa, hxa, hxk, hxj⟩ ↦
                  ⟨c • xa, H.smul_mem c hxa, by simp [hxk], by simp [hxj]⟩
                lie_mem := fun {u z} ⟨x, hxH, hxk, hxj⟩ ↦ by
                  rcases hSurj k u with ⟨w, hwH, hwk⟩
                  exact ⟨⁅w, x⁆, H.lie_mem hwH hxH, by rw [pi_lie_apply, hwk, hxk],
                    by rw [pi_lie_apply, hxj, lie_zero]⟩ }
            rcases (inferInstance : LieAlgebra.IsSimple K (L k)).eq_bot_or_eq_top Kk with hKbot | hKtop
            · right; intro x hxH hxj
              have hmem : x k ∈ Kk := ⟨x, hxH, rfl, hxj⟩
              rw [hKbot] at hmem; exact hmem
            · left; intro z
              have hz : z ∈ Kk := hKtop ▸ LieSubmodule.mem_top z
              exact hz
          by_cases hex_dep : ∃ k : ι, k ≠ j ∧ (∀ x ∈ H, x j = 0 → x k = 0)
          · rcases hex_dep with ⟨k, hkj, hdep⟩
            let f : L j → L k := fun y ↦ (hSurj j y).choose k
            have hf_eq : ∀ x ∈ H, f (x j) = x k := by
              intro x hxH
              have hspec := (hSurj j (x j)).choose_spec
              have hdiff : (hSurj j (x j)).choose - x ∈ H := H.sub_mem hspec.1 hxH
              have hdj : ((hSurj j (x j)).choose - x) j = 0 := by simp [hspec.2]
              exact sub_eq_zero.mp (hdep _ hdiff hdj)
            let φ : L j →ₗ⁅K⁆ L k :=
              { toFun := f
                map_add' := fun a b ↦ by
                  rcases hSurj j a with ⟨xa, hxa, rfl⟩
                  rcases hSurj j b with ⟨xb, hxb, rfl⟩
                  have h1 := hf_eq (xa + xb) (H.add_mem hxa hxb)
                  rw [Pi.add_apply, Pi.add_apply] at h1
                  rw [h1, hf_eq xa hxa, hf_eq xb hxb]
                map_smul' := fun c a ↦ by
                  rcases hSurj j a with ⟨xa, hxa, rfl⟩
                  have h1 := hf_eq (c • xa) (H.smul_mem c hxa)
                  rw [Pi.smul_apply, Pi.smul_apply] at h1
                  rw [h1, hf_eq xa hxa]; rfl
                map_lie' := fun {a b} ↦ by
                  rcases hSurj j a with ⟨xa, hxa, rfl⟩
                  rcases hSurj j b with ⟨xb, hxb, rfl⟩
                  have h1 := hf_eq ⁅xa, xb⁆ (H.lie_mem hxa hxb)
                  rw [pi_lie_apply, pi_lie_apply] at h1
                  rw [h1, hf_eq xa hxa, hf_eq xb hxb] }
            have hφ_surj : Function.Surjective φ := fun z ↦ by
              rcases hSurj k z with ⟨x, hxH, hxk⟩
              exact ⟨x j, by change f (x j) = z; rw [hf_eq x hxH, hxk]⟩
            have hφ_inj : Function.Injective φ := by
              rw [← LieHom.ker_eq_bot]
              rcases (inferInstance : LieAlgebra.IsSimple K (L j)).eq_bot_or_eq_top φ.ker with hkb | hkt
              · exact hkb
              · exfalso
                apply (inferInstance : LieAlgebra.IsSimple K (L k)).non_abelian
                refine ⟨fun a b ↦ ?_⟩
                rcases hφ_surj a with ⟨a', rfl⟩
                have ha0 : a' ∈ φ.ker := hkt ▸ LieSubmodule.mem_top a'
                have ha0' : φ a' = 0 := ha0
                rw [ha0', zero_lie]
            exact (hNonIso j k hkj.symm).false (LieEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
          · push Not at hex_dep
            let ι' := { k : ι // k ≠ j }
            have hcard' : Fintype.card ι' = n := by
              have h := Fintype.card_subtype_compl (fun k : ι ↦ k = j)
              have h1 : Fintype.card { k : ι // k = j } = 1 := Fintype.card_unique
              change Fintype.card { k : ι // ¬ k = j } = n
              omega
            let H' : LieSubalgebra K (∀ k : ι', L k.1) :=
              { carrier := { x' | ∃ x ∈ H, x j = 0 ∧ ∀ k : ι', x k.1 = x' k }
                add_mem' := fun {a b} ⟨xa, hxa, hxj, ha⟩ ⟨xb, hxb, hxbj, hb⟩ ↦
                  ⟨xa + xb, H.add_mem hxa hxb, by simp [hxj, hxbj], fun k ↦ by simp [ha k, hb k]⟩
                zero_mem' := ⟨0, H.zero_mem, rfl, fun _ ↦ rfl⟩
                smul_mem' := fun c {a} ⟨xa, hxa, hxj, ha⟩ ↦
                  ⟨c • xa, H.smul_mem c hxa, by simp [hxj], fun k ↦ by simp [ha k]⟩
                lie_mem' := fun {a b} ⟨xa, hxa, hxj, ha⟩ ⟨xb, hxb, hxbj, hb⟩ ↦
                  ⟨⁅xa, xb⁆, H.lie_mem hxa hxb, by rw [pi_lie_apply, hxj, zero_lie],
                    fun k ↦ by rw [pi_lie_apply, pi_lie_apply, ha k, hb k]⟩ }
            have hSurj' : ∀ k : ι', ∀ z : L k.1, ∃ x' ∈ H', x' k = z := by
              intro k z
              have hor := hKk_top_or_bot k.1 k.2
              have hnot_bot : ¬ (∀ x ∈ H, x j = 0 → x k.1 = 0) := by
                intro hcontra
                rcases hex_dep k.1 k.2 with ⟨x, hxH, hxj, hxk⟩
                exact hxk (hcontra x hxH hxj)
              rcases hor.resolve_right hnot_bot z with ⟨x, hxH, hxk, hxj⟩
              exact ⟨fun i ↦ x i.1, ⟨x, hxH, hxj, fun _ ↦ rfl⟩, hxk⟩
            have hNonIso' : ∀ a b : ι', a ≠ b → IsEmpty (L a.1 ≃ₗ⁅K⁆ L b.1) :=
              fun a b hab ↦ hNonIso a.1 b.1 (fun h ↦ hab (Subtype.ext h))
            have hH'_top : H' = ⊤ :=
              subdirect_product_eq_top_aux n hcard' (fun k : ι' ↦ L k.1) hNonIso' H' hSurj'
            have hex_nz : ∃ y : L j, y ≠ 0 := by
              by_contra hall; push Not at hall
              apply (inferInstance : LieAlgebra.IsSimple K (L j)).non_abelian
              exact ⟨fun a b ↦ by rw [hall a, zero_lie]⟩
            rcases hex_nz with ⟨y, hy0⟩
            rcases hSurj j y with ⟨x, hxH, hxj⟩
            have hmem' : (fun k : ι' ↦ x k.1) ∈ H' := hH'_top ▸ LieSubalgebra.mem_top _
            rcases hmem' with ⟨x0, hx0H, hx0j, hx0eq⟩
            have hsing : x - x0 = Pi.single j y := by
              ext i
              by_cases hij : i = j
              · subst hij; simp [hxj, hx0j]
              · simp [Pi.single_eq_of_ne hij, hx0eq ⟨i, hij⟩]
            have hy_mem : y ∈ Ij := by
              change Pi.single j y ∈ H
              rw [← hsing]
              exact H.sub_mem hxH hx0H
            rw [hbot] at hy_mem
            exact hy0 hy_mem
        · intro y
          have hy : y ∈ Ij := htop ▸ LieSubmodule.mem_top y
          exact hy
      rw [eq_top_iff]
      intro x _
      have hsum : x = ∑ j : ι, Pi.single j (x j) := by
        ext i; simp [Finset.sum_apply]
      rw [hsum]
      exact H.toSubmodule.sum_mem fun j _ ↦ hSingle j (x j)

/-- **the paper §7 Subdirect Product Lemma (Goursat for Simple Lie Algebras, 100% Unconditional):**
Let `L : ι → Type*` be a finite family of **simple** Lie algebras over a field `K` that are
**pairwise non-isomorphic** (`∀ i j, i ≠ j → IsEmpty (L i ≃ₗ⁅K⁆ L j)`).
If a Lie subalgebra `H : LieSubalgebra K (∀ i, L i)` projects surjectively onto EVERY factor `L i`,
then `H = ⊤`! -/
theorem subdirect_product_eq_top_of_simple_noniso {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)]
    [∀ i, LieAlgebra.IsSimple K (L i)]
    (hNonIso : ∀ i j : ι, i ≠ j → IsEmpty (L i ≃ₗ⁅K⁆ L j))
    (H : LieSubalgebra K (∀ i, L i))
    (hSurj : ∀ i : ι, ∀ y : L i, ∃ x ∈ H, x i = y) :
    H = ⊤ :=
  subdirect_product_eq_top_aux (Fintype.card ι) rfl L hNonIso H hSurj

/-- **Pairwise non-isomorphism of `sp_{2g}(ℂ)` for distinct genera `g₁ ≠ g₂`:**
Follows immediately from `finrank_sp`: `g₁ * (2 * g₁ + 1) = g₂ * (2 * g₂ + 1) → g₁ = g₂`! -/
theorem sp_noniso_of_ne {g₁ g₂ : ℕ} (hne : g₁ ≠ g₂) :
    IsEmpty (LieAlgebra.Symplectic.sp (Fin g₁) ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin g₂) ℂ) := by
  refine ⟨fun e ↦ hne ?_⟩
  have hdim := e.toLinearEquiv.finrank_eq
  rw [finrank_sp, finrank_sp] at hdim
  nlinarith

end SubdirectProductSimpleLie

end MixedHodgeZP
