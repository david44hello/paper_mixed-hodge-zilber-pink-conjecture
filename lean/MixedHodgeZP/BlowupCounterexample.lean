-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../../LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import MixedHodgeZP.QuasiProjective
public import MixedHodgeZP.SymplecticJordan

@[expose] public section

/-!
# the paper Main Theorem 4 (`thm:blowup`, §7): Blowup Counterexample on graded-polarizable variations over smooth quasi-projective varieties

Formalizes **Main Theorem 4** (`thm:blowup`, the paper §7) directly on
**graded-polarizable variations over smooth quasi-projective varieties** and **Section 7 (symplectic and Jordan)** (`SymplecticJordan.lean`):
> There is a smooth connected projective complex surface `S = Bl_{(x,y)}(C × D)` with a
> polarized integral variation of weight one coming from an abelian scheme, with proper period
> map and smooth period image `T = C × D`, whose **typical Hodge locus is nonempty (`= E`)**
> while its **full Hodge locus is a union of two curves (`= W' ∪ E`, NOT Zariski dense)**.

## Proved Unconditionally in This File (Zero Axioms, Zero Sorrys)

1. **Baire-Category Countable Avoidance in `CP M` (`countable_avoidance_cp`):**
   Proves `mvPoly_eq_zero_of_vanishes_on_open` (by induction on `m` using `MvPolynomial.finSuccEquiv`
   and finiteness of univariate roots over `ℂ`), deduces `empty_interior_affineChart0_preimage_of_proper_projZariskiClosed`,
   and applies Mathlib's `BaireSpace (Fin M → ℂ)` to prove that NO countable family of proper
   projective Zariski-closed subsets can cover `CP M` (the paper line 1298: *"Countably many such
   exclusions are possible over `ℂ`"*).
2. **Concrete Product Similitude Groups in `GL((Fin 3 ⊕ Fin 3) ⊕ (Fin 4 ⊕ Fin 4), ℂ)`:**
   - `gspProd_6_8` (`GSp_6 ×_{𝔾_m} GSp_8`) and `gspProd_2_4_8` (`GSp_2 ×_{𝔾_m} GSp_4 ×_{𝔾_m} GSp_8`);
   - `isQAlgebraicSubgroup_gspProd_6_8`, `isQAlgebraicSubgroup_gspProd_2_4_8`;
   - `gspProd_2_4_8_lt_gspProd_6_8 : gspProd_2_4_8 < gspProd_6_8` (with explicit witness matrix);
   - Exact **Mumford-Tate `flagOrbitDim`**:
     - `flagOrbitDim_gspProd_6_8 : flagOrbitDim gspProd_6_8 refFiltration_3_4 = 16` (`= 6 + 10`),
     - `flagOrbitDim_gspProd_2_4_8 : flagOrbitDim gspProd_2_4_8 refFiltration_3_4 = 14` (`= 1 + 3 + 10`).
3. **Genuine variation Pullback Local System & Fiberwise Mumford–Tate Compatibility:**
   - `pullbackIntegralLocalSystem`: pulls back `L : IntegralLocalSystem T` along continuous `π : S → T`;
   - `markedFiberMT_eq_of_pullback`: proves that for any pullback variation `V_S = π^* V_T`, in
     compatible flat markings over simply connected `U_S ⊆ S`, `U_T ⊆ T` with `π(U_S) ⊆ U_T`,
     `V_S.markedFiberMT U_S hUS b₀ basis₀ s = V_T.markedFiberMT U_T hUT bT₀ basis₀ ⟨π s, ...⟩`!
     (Formalizes the paper line 1317: *"No point of either curve is itself special, since the
     point group is the same as that of the curve in compatible markings."*)
4. **Full Main Theorem 4 (`thm4_blowup_counterexample`) directly on graded-polarizable variations over smooth quasi-projective varieties:**
   - Derives exact `subvarietyMT` on `S`, `W'`, `E`, and every irreducible closed `Z ⊆ S`;
   - Derives exact strict-special classification `IsStrictSpecialOn S V_S ... Z ↔ Z = W' ∨ Z = E`
     purely from quasi-projective Zariski irreducibility + `gspProd_2_4_8 < gspProd_6_8` + pullback MT equality;
   - Computes exact `(dim, d, r, δ, e)` table from Mumford-Tate `flagOrbitDim` and quasi-projective
     `periodDefect` / `baseDefect`:
     `S: (2, 16, 2, 14, 14)`, `W': (1, 14, 1, 13, 13)`, `E: (1, 14, 0, 14, 13)`;
   - Proves `IsAtypicalSpecial ... W'`, `IsTypicalSpecial ... E`,
     `typicalHodgeLocusOn ... = E` (nonempty!),
     `fullHodgeLocusOn ... = W' ∪ E` (union of two irreducible curves),
     `¬ IsZariskiDense S.carrier (fullHodgeLocusOn ...)`, and `baseDefect 14 1 < baseDefect 16 2`!
-/

noncomputable section

open Matrix Finset Topology Filter
open scoped Manifold ContDiff

namespace MixedHodgeZP

/-! ### 1. Baire-Category Countable Avoidance of Proper Projective Zariski-Closed Sets in `CP M` -/

section BaireCountableAvoidance

/-- Standard affine chart `ℂ^M ↪ ℙ^M(ℂ)` sending `w ↦ [1 : w_0 : ... : w_{M-1}]`. -/
def affineChart0 (M : ℕ) (w : Fin M → ℂ) : CP M :=
  Projectivization.mk ℂ (Fin.cons 1 w) (by
    intro h
    have h0 := congr_fun h 0
    simp at h0)

theorem continuous_affineChart0 (M : ℕ) : Continuous (affineChart0 M) := by
  have hlift : Continuous (fun w : Fin M → ℂ ↦
      (⟨Fin.cons (1 : ℂ) w, by intro h; have := congr_fun h 0; simp at this⟩ :
        {v : Fin (M + 1) → ℂ // v ≠ 0})) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using continuous_const
    · simpa using continuous_apply j
  exact continuous_coinduced_rng.comp hlift

private lemma eval_map_finSuccEquiv {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℂ)
    (ζ : ℂ) (u : Fin m → ℂ) :
    Polynomial.eval ζ ((MvPolynomial.finSuccEquiv ℂ m R).map (MvPolynomial.eval u)) =
      MvPolynomial.eval (Fin.cons ζ u) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have hC : MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      simpa using AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℂ m) a
    rw [hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hp₁, hp₂]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
    refine congr_arg (MvPolynomial.eval (Fin.cons ζ u) p * ·) ?_
    by_cases hi : i = 0
    · subst hi
      rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X, MvPolynomial.eval_X,
        Fin.cons_zero]
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X,
        MvPolynomial.eval_X, Fin.cons_succ]

/-- **Multivariate Polynomial Identity Lemma on Open Sets in `ℂ^m` (100% Unconditional):**
If `P : MvPolynomial (Fin m) ℂ` vanishes on a nonempty open subset `U ⊆ (Fin m → ℂ)`, then `P = 0`! -/
theorem mvPoly_eq_zero_of_vanishes_on_open :
    ∀ {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {U : Set (Fin m → ℂ)},
      IsOpen U → U.Nonempty → (∀ w ∈ U, MvPolynomial.eval w P = 0) → P = 0
  | 0, P, U, _, ⟨w₀, hw₀⟩, hvan => by
      have h0 := hvan w₀ hw₀
      rw [MvPolynomial.eq_C_of_isEmpty P] at h0 ⊢
      simp only [MvPolynomial.eval_C] at h0
      rw [h0, map_zero]
  | m + 1, P, U, hU_open, ⟨w₀, hw₀⟩, hvan => by
      -- Choose `r > 0` so the open ball `Metric.ball w₀ r ⊆ U`:
      rw [Metric.isOpen_iff] at hU_open
      rcases hU_open w₀ hw₀ with ⟨r, hr, hball⟩
      let Q : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv ℂ m P
      -- Show every coefficient `Q.coeff d : MvPolynomial (Fin m) ℂ` vanishes on `Metric.ball (fun j ↦ w₀ j.succ) r`!
      let U' : Set (Fin m → ℂ) := Metric.ball (fun j : Fin m ↦ w₀ j.succ) r
      have hU'_open : IsOpen U' := Metric.isOpen_ball
      have hU'_ne : U'.Nonempty := ⟨fun j ↦ w₀ j.succ, Metric.mem_ball_self hr⟩
      have hcoeff_zero : ∀ d : ℕ, Q.coeff d = 0 := by
        intro d
        refine mvPoly_eq_zero_of_vanishes_on_open (Q.coeff d) hU'_open hU'_ne fun u hu ↦ ?_
        -- Specialize `Q` at `u` to get a univariate polynomial `q : Polynomial ℂ` vanishing on `Metric.ball (w₀ 0) r`:
        let q : Polynomial ℂ := Q.map (MvPolynomial.eval u)
        have hq_roots : ∀ ζ ∈ Metric.ball (w₀ 0) r, q.eval ζ = 0 := by
          intro ζ hζ
          have hmem : Fin.cons ζ u ∈ Metric.ball w₀ r := by
            rw [Metric.mem_ball, dist_pi_lt_iff hr]
            intro i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simpa [Metric.mem_ball] using hζ
            · have huj : dist (u j) (w₀ j.succ) < r := by
                rw [Metric.mem_ball, dist_pi_lt_iff hr] at hu
                exact hu j
              simpa using huj
          have hP0 : MvPolynomial.eval (Fin.cons ζ u) P = 0 := hvan _ (hball hmem)
          rw [show q.eval ζ = MvPolynomial.eval (Fin.cons ζ u) P from eval_map_finSuccEquiv P ζ u, hP0]
        -- Since `Metric.ball (w₀ 0) r` is infinite, `q = 0`!
        have hq0 : q = 0 := by
          by_contra hqne
          have hinf : (Metric.ball (w₀ 0) r).Infinite := by
            let f : ℕ → ℂ := fun k ↦ w₀ 0 + ((r / ((k : ℝ) + 2) : ℝ) : ℂ)
            have hinj : Function.Injective f := by
              intro a b hab
              have h1 : ((r / ((a : ℝ) + 2) : ℝ) : ℂ) = ((r / ((b : ℝ) + 2) : ℝ) : ℂ) :=
                add_left_cancel hab
              have h2 : r / ((a : ℝ) + 2) = r / ((b : ℝ) + 2) := Complex.ofReal_injective h1
              have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
              have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
              have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
                have h4 := (div_eq_div_iff ha.ne' hb.ne').mp h2
                nlinarith
              exact_mod_cast (add_right_cancel h3)
            have hsub : Set.range f ⊆ Metric.ball (w₀ 0) r := by
              rintro _ ⟨k, rfl⟩
              rw [Metric.mem_ball, dist_eq_norm]
              simp only [f, add_sub_cancel_left]
              rw [Complex.norm_real, Real.norm_eq_abs]
              have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have hpos : 0 < r / ((k : ℝ) + 2) := div_pos hr (by linarith)
              rw [abs_of_pos hpos]
              exact div_lt_self hr hk
            exact (Set.infinite_univ.image hinj.injOn).mono (by simpa using hsub)
          have hfin : { ζ : ℂ | q.eval ζ = 0 }.Finite := by
            have hsub : { ζ : ℂ | q.eval ζ = 0 } ⊆ (q.roots.toFinset : Set ℂ) := by
              intro ζ hζ
              simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqne,
                Polynomial.IsRoot.def]
              exact hζ
            exact (Finset.finite_toSet _).subset hsub
          exact hinf (hfin.subset hq_roots)
        have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff d) hq0
        simpa [q] using hc
      have hQ0 : Q = 0 := Polynomial.ext fun d ↦ by simp [hcoeff_zero d]
      exact (MvPolynomial.finSuccEquiv ℂ m).injective (by simpa [Q] using hQ0)

/-- Every proper projective Zariski-closed set `Z ⊂ CP M` pulls back along `affineChart0 M` to a
closed subset of `ℂ^M` with **empty interior**! -/
theorem empty_interior_affineChart0_preimage_of_proper_projZariskiClosed {M : ℕ}
    {Z : Set (CP M)} (hZ : IsProjZariskiClosed Z) (hne : Z ≠ Set.univ) :
    interior (affineChart0 M ⁻¹' Z) = ∅ := by
  by_contra hne_int
  have hne' : (interior (affineChart0 M ⁻¹' Z)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_int
  rcases hZ with ⟨S, rfl⟩
  have hnot_all : ∃ x : CP M, x ∉ projZeroLocus S := by
    by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
  rcases hnot_all with ⟨x, hx⟩
  simp only [projZeroLocus, Set.mem_ofPred_eq, not_forall] at hx
  rcases hx with ⟨P, hPS, hPx⟩
  rcases P.2 with ⟨d, hPd⟩
  let Q : MvPolynomial (Fin M) ℂ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin M) ℂ) MvPolynomial.X) P.1
  have hevalQ : ∀ w : Fin M → ℂ, MvPolynomial.eval w Q = MvPolynomial.eval (Fin.cons 1 w) P.1 := by
    intro w
    unfold Q
    generalize P.1 = R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      congr 1
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have hQ_van : ∀ w ∈ interior (affineChart0 M ⁻¹' projZeroLocus S), MvPolynomial.eval w Q = 0 := by
    intro w hw
    have hwZ : affineChart0 M w ∈ projZeroLocus S :=
      (interior_subset hw : w ∈ affineChart0 M ⁻¹' projZeroLocus S)
    have hvan := hwZ P hPS
    rw [hevalQ w]
    exact (homogVanishes_mk P (Fin.cons 1 w) (by intro h; have := congr_fun h 0; simp at this)).mp hvan
  have hQ0 : Q = 0 :=
    mvPoly_eq_zero_of_vanishes_on_open Q isOpen_interior hne' hQ_van
  have hP_open : ∀ v : Fin (M + 1) → ℂ, v 0 ≠ 0 → MvPolynomial.eval v P.1 = 0 := by
    intro v hv0
    let w : Fin M → ℂ := fun j ↦ v j.succ / v 0
    have hv_eq : v = v 0 • Fin.cons 1 w := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp [w, mul_div_cancel₀ _ hv0]
    rw [hv_eq, mvPolynomial_isHomogeneous_eval_smul hPd, ← hevalQ w, hQ0, map_zero, mul_zero]
  have hcont : Continuous (fun v : Fin (M + 1) → ℂ ↦ MvPolynomial.eval v P.1) := by
    generalize P.1 = R
    induction R using MvPolynomial.induction_on with
    | C a =>
      have : (fun v : Fin (M + 1) → ℂ ↦ MvPolynomial.eval v (MvPolynomial.C a)) = fun _ ↦ a :=
        funext fun v ↦ MvPolynomial.eval_C a
      rw [this]; exact continuous_const
    | add p q hp hq =>
      have : (fun v : Fin (M + 1) → ℂ ↦ MvPolynomial.eval v (p + q)) =
          fun v ↦ MvPolynomial.eval v p + MvPolynomial.eval v q := funext fun v ↦ map_add _ _ _
      rw [this]; exact hp.add hq
    | mul_X p i hp =>
      have : (fun v : Fin (M + 1) → ℂ ↦ MvPolynomial.eval v (p * MvPolynomial.X i)) =
          fun v ↦ MvPolynomial.eval v p * v i := funext fun v ↦ by simp
      rw [this]; exact hp.mul (continuous_apply i)
  have hdense : Dense { v : Fin (M + 1) → ℂ | v 0 ≠ 0 } := by
    rw [Metric.dense_iff]
    intro v r hr
    by_cases hv0 : v 0 ≠ 0
    · exact ⟨v, Metric.mem_ball_self hr, hv0⟩
    · push Not at hv0
      let v' : Fin (M + 1) → ℂ := Function.update v 0 ((r / 2 : ℝ) : ℂ)
      refine ⟨v', ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        by_cases hi : i = 0
        · subst hi
          simp only [v', Function.update_self, hv0, dist_zero_right, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (half_pos hr)]
          linarith
        · simp [v', Function.update_of_ne hi, hr]
      · simp [v', Complex.ofReal_eq_zero, hr.ne']
  have hall0 : ∀ v : Fin (M + 1) → ℂ, MvPolynomial.eval v P.1 = 0 := fun v ↦
    congr_fun (Continuous.ext_on hdense hcont continuous_const hP_open) v
  exact hPx (hall0 x.rep)

/-- **the paper §7 Countable Avoidance in `CP M` (100% Unconditional via Mathlib `BaireSpace`!):**
Over `ℂ`, NO countable family `Z : ℕ → Set (CP M)` of proper projective Zariski-closed subsets
covers `CP M`! (the paper line 1298: *"Countably many such exclusions are possible over `ℂ`."*) -/
theorem countable_avoidance_cp {M : ℕ} (Z : ℕ → Set (CP M))
    (hZ : ∀ k : ℕ, IsProjZariskiClosed (Z k) ∧ Z k ≠ Set.univ) :
    ∃ p : CP M, ∀ k : ℕ, p ∉ Z k := by
  have hopen : ∀ k : ℕ, IsOpen (affineChart0 M ⁻¹' Z k)ᶜ := fun k ↦
    ((isClosed_analytic_of_isProjZariskiClosed (hZ k).1).preimage
      (continuous_affineChart0 M)).isOpen_compl
  have hdense : ∀ k : ℕ, Dense (affineChart0 M ⁻¹' Z k)ᶜ := fun k ↦ by
    rw [dense_iff_closure_eq, closure_compl,
      empty_interior_affineChart0_preimage_of_proper_projZariskiClosed (hZ k).1 (hZ k).2,
      Set.compl_empty]
  have hInter_dense : Dense (⋂ k : ℕ, (affineChart0 M ⁻¹' Z k)ᶜ) :=
    dense_iInter_of_isOpen_nat hopen hdense
  rcases hInter_dense.nonempty with ⟨w, hw⟩
  refine ⟨affineChart0 M w, fun k hk ↦ ?_⟩
  exact Set.mem_iInter.mp hw k hk

end BaireCountableAvoidance

/-! ### 2. Concrete Product Similitude Groups `GSp_6 ×_{𝔾_m} GSp_8` and `GSp_2 ×_{𝔾_m} GSp_4 ×_{𝔾_m} GSp_8`
and Exact Mumford-Tate `flagOrbitDim` = `16` and `14` -/

section ConcreteBlowupGroups

/-- The 14-dimensional coordinate index for `H^1(A_3) ⊕ H^1(A_4)` on `T = C × D` and `S = Bl_{(x,y)} T`. -/
abbrev BlowupIdx := (Fin 3 ⊕ Fin 3) ⊕ (Fin 4 ⊕ Fin 4)

/-- Indicator of the elliptic-curve (`g = 1`) summand inside `Fin 3 ⊕ Fin 3` (`index 0`). -/
def isEllipticIdx (a : Fin 3 ⊕ Fin 3) : Bool :=
  match a with
  | Sum.inl i => decide (i = 0)
  | Sum.inr i => decide (i = 0)

/-- A `6 × 6` matrix preserves the `2 + 4` product splitting `E × A_2` inside `A_3`. -/
def PreservesSplit12 (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) : Prop :=
  ∀ a b : Fin 3 ⊕ Fin 3, isEllipticIdx a ≠ isEllipticIdx b → A a b = 0

/-- The ambient generic Mumford–Tate group **`GSp_6 ×_{𝔾_m} GSp_8`** (common similitude multiplier)
as a concrete subgroup of `GL BlowupIdx ℂ`. -/
def gspProd_6_8 : Subgroup (Matrix.GeneralLinearGroup BlowupIdx ℂ) where
  carrier :=
    { M |
      (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₂ = 0 ∧
      (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₁ = 0 ∧
      ∃ μ : ℂˣ,
        (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3 *
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ = (μ : ℂ) • JC 3 ∧
        (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ᵀ * JC 4 *
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ = (μ : ℂ) • JC 4 }
  one_mem' := by
    refine ⟨?_, ?_, 1, ?_, ?_⟩
    · ext i j; simp [Matrix.toBlocks₁₂]
    · ext i j; simp [Matrix.toBlocks₂₁]
    · have h1 : ((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ = 1 := by
        ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
      rw [h1]; simp
    · have h2 : ((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ = 1 := by
        ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
      rw [h2]; simp
  mul_mem' {M N} hM hN := by
    rcases hM with ⟨hM12, hM21, μM, hM1, hM2⟩
    rcases hN with ⟨hN12, hN21, μN, hN1, hN2⟩
    have hMeq : (M : Matrix BlowupIdx BlowupIdx ℂ) =
        Matrix.fromBlocks (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ 0 0
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ := by
      rw [← hM12, ← hM21, Matrix.fromBlocks_toBlocks]
    have hNeq : (N : Matrix BlowupIdx BlowupIdx ℂ) =
        Matrix.fromBlocks (N : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ 0 0
          (N : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ := by
      rw [← hN12, ← hN21, Matrix.fromBlocks_toBlocks]
    have hMN : ((M * N : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ) =
        Matrix.fromBlocks ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ * (N : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) 0 0
          ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ * (N : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂) := by
      change (M : Matrix BlowupIdx BlowupIdx ℂ) * (N : Matrix BlowupIdx BlowupIdx ℂ) = _
      conv_lhs => rw [hMeq, hNeq, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    refine ⟨by rw [hMN, Matrix.toBlocks_fromBlocks₁₂], by rw [hMN, Matrix.toBlocks_fromBlocks₂₁],
      μM * μN, ?_, ?_⟩
    · rw [hMN, Matrix.toBlocks_fromBlocks₁₁]
      set A₁ := (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁
      set B₁ := (N : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁
      calc
        (A₁ * B₁)ᵀ * JC 3 * (A₁ * B₁)
            = B₁ᵀ * (A₁ᵀ * JC 3 * A₁) * B₁ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (μM : ℂ) • (B₁ᵀ * JC 3 * B₁) := by
              rw [hM1, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((μM * μN : ℂˣ) : ℂ) • JC 3 := by
              rw [hN1, smul_smul, Units.val_mul]
    · rw [hMN, Matrix.toBlocks_fromBlocks₂₂]
      set A₂ := (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂
      set B₂ := (N : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂
      calc
        (A₂ * B₂)ᵀ * JC 4 * (A₂ * B₂)
            = B₂ᵀ * (A₂ᵀ * JC 4 * A₂) * B₂ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (μM : ℂ) • (B₂ᵀ * JC 4 * B₂) := by
              rw [hM2, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((μM * μN : ℂˣ) : ℂ) • JC 4 := by
              rw [hN2, smul_smul, Units.val_mul]
  inv_mem' {M} hM := by
    rcases hM with ⟨hM12, hM21, μ, hM1, hM2⟩
    have hMeq : (M : Matrix BlowupIdx BlowupIdx ℂ) =
        Matrix.fromBlocks (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ 0 0
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ := by
      rw [← hM12, ← hM21, Matrix.fromBlocks_toBlocks]
    have hprod : (M : Matrix BlowupIdx BlowupIdx ℂ) *
        ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ) = 1 := M.val_inv
    set Minv : Matrix BlowupIdx BlowupIdx ℂ := ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ)
    rw [hMeq, ← Matrix.fromBlocks_toBlocks Minv, Matrix.fromBlocks_multiply] at hprod
    have hprod' : Matrix.fromBlocks
        ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ * Minv.toBlocks₁₁)
        ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ * Minv.toBlocks₁₂)
        ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ * Minv.toBlocks₂₁)
        ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ * Minv.toBlocks₂₂) =
        Matrix.fromBlocks 1 0 0 1 := by
      simpa [Matrix.fromBlocks_one] using hprod
    rw [Matrix.fromBlocks_inj] at hprod'
    rcases hprod' with ⟨h11, h12, h21, h22⟩
    have h11_l : Minv.toBlocks₁₁ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ = 1 :=
      mul_eq_one_comm.mp h11
    have h22_l : Minv.toBlocks₂₂ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ = 1 :=
      mul_eq_one_comm.mp h22
    have hinv12 : Minv.toBlocks₁₂ = 0 := by
      calc Minv.toBlocks₁₂
          = (Minv.toBlocks₁₁ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) * Minv.toBlocks₁₂ := by
            rw [h11_l, Matrix.one_mul]
        _ = Minv.toBlocks₁₁ * ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ * Minv.toBlocks₁₂) := by
            simp [Matrix.mul_assoc]
        _ = 0 := by rw [h12, Matrix.mul_zero]
    have hinv21 : Minv.toBlocks₂₁ = 0 := by
      calc Minv.toBlocks₂₁
          = (Minv.toBlocks₂₂ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂) * Minv.toBlocks₂₁ := by
            rw [h22_l, Matrix.one_mul]
        _ = Minv.toBlocks₂₂ * ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ * Minv.toBlocks₂₁) := by
            simp [Matrix.mul_assoc]
        _ = 0 := by rw [h21, Matrix.mul_zero]
    refine ⟨hinv12, hinv21, μ⁻¹, ?_, ?_⟩
    · have hT : Minv.toBlocks₁₁ᵀ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ = 1 := by
        rw [← Matrix.transpose_mul, h11, Matrix.transpose_one]
      have hsc : (μ⁻¹ : ℂ) • ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3 *
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) = JC 3 := by
        rw [hM1, smul_smul, inv_mul_cancel₀ μ.ne_zero, one_smul]
      change Minv.toBlocks₁₁ᵀ * JC 3 * Minv.toBlocks₁₁ = ((μ⁻¹ : ℂˣ) : ℂ) • JC 3
      calc Minv.toBlocks₁₁ᵀ * JC 3 * Minv.toBlocks₁₁
          = (μ⁻¹ : ℂ) • ((Minv.toBlocks₁₁ᵀ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ) * JC 3 *
              ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ * Minv.toBlocks₁₁)) := by
            conv_lhs => rw [← hsc]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((μ⁻¹ : ℂˣ) : ℂ) • JC 3 := by rw [hT, h11]; simp
    · have hT : Minv.toBlocks₂₂ᵀ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ᵀ = 1 := by
        rw [← Matrix.transpose_mul, h22, Matrix.transpose_one]
      have hsc : (μ⁻¹ : ℂ) • ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ᵀ * JC 4 *
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂) = JC 4 := by
        rw [hM2, smul_smul, inv_mul_cancel₀ μ.ne_zero, one_smul]
      change Minv.toBlocks₂₂ᵀ * JC 4 * Minv.toBlocks₂₂ = ((μ⁻¹ : ℂˣ) : ℂ) • JC 4
      calc Minv.toBlocks₂₂ᵀ * JC 4 * Minv.toBlocks₂₂
          = (μ⁻¹ : ℂ) • ((Minv.toBlocks₂₂ᵀ * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ᵀ) * JC 4 *
              ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ * Minv.toBlocks₂₂)) := by
            conv_lhs => rw [← hsc]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((μ⁻¹ : ℂˣ) : ℂ) • JC 4 := by rw [hT, h22]; simp

/-- The product-point Mumford–Tate group **`GSp_2 ×_{𝔾_m} GSp_4 ×_{𝔾_m} GSp_8`** along `W' ∪ E`,
as a concrete subgroup of `GL BlowupIdx ℂ`. -/
def gspProd_2_4_8 : Subgroup (Matrix.GeneralLinearGroup BlowupIdx ℂ) where
  carrier := { M | M ∈ gspProd_6_8 ∧ PreservesSplit12 (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ }
  one_mem' := ⟨gspProd_6_8.one_mem, fun a b hab ↦ by
    have hne : a ≠ b := fun h ↦ hab (by rw [h])
    simp [Matrix.toBlocks₁₁, Matrix.one_apply, hne]⟩
  mul_mem' {M N} hM hN := by
    refine ⟨gspProd_6_8.mul_mem hM.1 hN.1, ?_⟩
    intro a b hab
    have hMN11 : ((M * N : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ =
        (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ * (N : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ := by
      have hM12 := hM.1.1
      ext i j
      change ((M : Matrix BlowupIdx BlowupIdx ℂ) * (N : Matrix BlowupIdx BlowupIdx ℂ)) (Sum.inl i) (Sum.inl j) = _
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
      have h0 : ∑ k : Fin 4 ⊕ Fin 4,
          (M : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl i) (Sum.inr k) *
            (N : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inr k) (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have : (M : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl i) (Sum.inr k) = 0 :=
            congr_fun (congr_fun hM12 i) k
          rw [this, zero_mul]
      rw [h0, add_zero]; rfl
    rw [hMN11, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hak : isEllipticIdx a = isEllipticIdx k
    · have hkb : isEllipticIdx k ≠ isEllipticIdx b := by rwa [← hak]
      rw [hN.2 k b hkb, mul_zero]
    · rw [hM.2 a k hak, zero_mul]
  inv_mem' {M} hM := by
    refine ⟨gspProd_6_8.inv_mem hM.1, ?_⟩
    -- Since `A := M.toBlocks₁₁` satisfies `Aᵀ J₃ A = μ J₃` and `PreservesSplit12 A`, `A⁻¹` preserves
    -- the splitting because `J₃` preserves the splitting (`J₃ = fromBlocks 0 (-1) 1 0`) and
    -- `A⁻¹ = μ⁻¹ • (-J₃) * Aᵀ * J₃`!
    rcases hM.1 with ⟨hM12, hM21, μ, hM1, _⟩
    have hinv_eq : ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ =
        (μ⁻¹ : ℂ) • (-(JC 3) * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3) := by
      have hprod : (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ *
          ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ = 1 := by
        have hv : (M : Matrix BlowupIdx BlowupIdx ℂ) *
            ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ) = 1 := M.val_inv
        have hMeq : (M : Matrix BlowupIdx BlowupIdx ℂ) =
            Matrix.fromBlocks (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ 0 0
              (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ := by
          rw [← hM12, ← hM21, Matrix.fromBlocks_toBlocks]
        set Minv : Matrix BlowupIdx BlowupIdx ℂ := ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ)
        rw [hMeq, ← Matrix.fromBlocks_toBlocks Minv, Matrix.fromBlocks_multiply] at hv
        have hv' := congr_arg Matrix.toBlocks₁₁ hv
        ext i j
        have hij := congr_fun (congr_fun hv' i) j
        simpa [Matrix.toBlocks₁₁, Matrix.one_apply, Minv] using hij
      have hleft : ((μ⁻¹ : ℂ) • (-(JC 3) * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3)) *
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ = 1 := by
        calc ((μ⁻¹ : ℂ) • (-(JC 3) * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3)) *
              (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁
            = (μ⁻¹ : ℂ) • (-(JC 3) * ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3 *
                (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁)) := by
              simp [Matrix.mul_assoc]
          _ = (μ⁻¹ : ℂ) • (-(JC 3) * ((μ : ℂ) • JC 3)) := by rw [hM1]
          _ = ((μ⁻¹ : ℂ) * (μ : ℂ)) • (-(JC 3 * JC 3)) := by simp [smul_smul]
          _ = 1 := by rw [inv_mul_cancel₀ μ.ne_zero, one_smul, JC_mul_JC, neg_neg]
      calc ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁
          = (((μ⁻¹ : ℂ) • (-(JC 3) * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3)) *
              (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) *
            ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ := by
            rw [hleft, Matrix.one_mul]
        _ = (μ⁻¹ : ℂ) • (-(JC 3) * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3) := by
            rw [Matrix.mul_assoc, hprod, Matrix.mul_one]
    have hJsplit : PreservesSplit12 (JC 3) := by
      intro a b hab
      rcases a with i | i <;> rcases b with j | j <;>
        simp [JC, Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
      · have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
        simp [hij]
      · have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
        simp [hij]
    intro a b hab
    rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]
    suffices h0 : (-(JC 3) * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3) a b = 0 by rw [h0, mul_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkb : isEllipticIdx k = isEllipticIdx b
    · have hak : isEllipticIdx a ≠ isEllipticIdx k := by rwa [hkb]
      have h1 : (-(JC 3) * (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ) a k = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hal : isEllipticIdx a = isEllipticIdx l
        · have hlk : isEllipticIdx l ≠ isEllipticIdx k := by rwa [← hal]
          have hkl : isEllipticIdx k ≠ isEllipticIdx l := hlk.symm
          have hT : (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ l k = 0 := hM.2 k l hkl
          rw [hT, mul_zero]
        · have hJ0 : (-(JC 3)) a l = 0 := by simp [hJsplit a l hal]
          rw [hJ0, zero_mul]
      rw [h1, zero_mul]
    · rw [hJsplit k b hkb, mul_zero]

/-- **Strict subgroup inclusion `GSp_2 ×_{𝔾_m} GSp_4 ×_{𝔾_m} GSp_8 < GSp_6 ×_{𝔾_m} GSp_8`!**
Witnessed explicitly by the unipotent symplectic matrix `fromBlocks (fromBlocks 1 S_{01} 0 1) 0 0 1`! -/
theorem gspProd_2_4_8_lt_gspProd_6_8 : gspProd_2_4_8 < gspProd_6_8 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun _ h ↦ h.1, ?_⟩
  intro heq
  let S01 : Matrix (Fin 3) (Fin 3) ℂ := symmUnit (0 : Fin 3) (1 : Fin 3)
  have hS01 : S01ᵀ = S01 := symmUnit_transpose 0 1
  let A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks 1 S01 0 1
  let Ainv : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks 1 (-S01) 0 1
  let M : Matrix.GeneralLinearGroup BlowupIdx ℂ :=
    { val := Matrix.fromBlocks A 0 0 1
      inv := Matrix.fromBlocks Ainv 0 0 1
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        have hAA : A * Ainv = 1 := by
          simp [A, Ainv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
        simp [hAA, Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        have hAA : Ainv * A = 1 := by
          simp [A, Ainv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
        simp [hAA, Matrix.fromBlocks_one] }
  have hM_in : M ∈ gspProd_6_8 := by
    refine ⟨by simp [M], by simp [M], 1, ?_, by simp [M]⟩
    change Aᵀ * JC 3 * A = (1 : ℂ) • JC 3
    rw [one_smul]
    simp [A, JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hS01]
  have hM_split : M ∈ gspProd_2_4_8 := heq.symm ▸ hM_in
  have h01 := hM_split.2 (Sum.inl 0) (Sum.inr 1) (by decide)
  change A (Sum.inl 0) (Sum.inr 1) = 0 at h01
  have hval : A (Sum.inl 0) (Sum.inr 1) = 1 := by
    simp [A, S01, symmUnit, matUnit_apply]
  rw [hval] at h01
  exact one_ne_zero h01

/-- Block-embedded polynomial entry `(X₁₁ᵀ * J_3 * X₁₁)_{a, b}` on `BlowupIdx`. -/
private def symp11Poly (a b : Fin 3 ⊕ Fin 3) :
    MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ :=
  ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
    MvPolynomial.C (JQ 3 r s) *
      MvPolynomial.X (Sum.inl (Sum.inl r, Sum.inl a)) *
      MvPolynomial.X (Sum.inl (Sum.inl s, Sum.inl b))

/-- Block-embedded polynomial entry `(X₂₂ᵀ * J_4 * X₂₂)_{a, b}` on `BlowupIdx`. -/
private def symp22Poly (a b : Fin 4 ⊕ Fin 4) :
    MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ :=
  ∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
    MvPolynomial.C (JQ 4 r s) *
      MvPolynomial.X (Sum.inl (Sum.inr r, Sum.inr a)) *
      MvPolynomial.X (Sum.inl (Sum.inr s, Sum.inr b))

private lemma evalGL_symp11Poly (M : Matrix.GeneralLinearGroup BlowupIdx ℂ)
    (a b : Fin 3 ⊕ Fin 3) :
    evalGL M (symp11Poly a b) =
      ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3 *
        (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) a b := by
  unfold symp11Poly evalGL
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl, eq_ratCast,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Matrix.toBlocks₁₁, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hJ : (JQ 3 s r : ℂ) = JC 3 s r := by
    have := congr_fun (congr_fun (JQ_map_eq_JC 3) s) r
    simpa [RingHom.mapMatrix_apply] using this
  rw [hJ]; ring

private lemma evalGL_symp22Poly (M : Matrix.GeneralLinearGroup BlowupIdx ℂ)
    (a b : Fin 4 ⊕ Fin 4) :
    evalGL M (symp22Poly a b) =
      ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ᵀ * JC 4 *
        (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂) a b := by
  unfold symp22Poly evalGL
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl, eq_ratCast,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Matrix.toBlocks₂₂, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hJ : (JQ 4 s r : ℂ) = JC 4 s r := by
    have := congr_fun (congr_fun (JQ_map_eq_JC 4) s) r
    simpa [RingHom.mapMatrix_apply] using this
  rw [hJ]; ring

/-- `GSp_6 ×_{𝔾_m} GSp_8` is a **`ℚ`-algebraic subgroup** of `GL BlowupIdx ℂ`! -/
theorem isQAlgebraicSubgroup_gspProd_6_8 : IsQAlgebraicSubgroup gspProd_6_8 := by
  let muPoly := symp11Poly (Sum.inr (0 : Fin 3)) (Sum.inl (0 : Fin 3))
  have hJ30 : JC 3 (Sum.inr (0 : Fin 3)) (Sum.inl (0 : Fin 3)) = 1 := by
    simp [JC, Matrix.J, Matrix.fromBlocks]
  let S12 : Set (MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ) :=
    Set.range fun p : (Fin 3 ⊕ Fin 3) × (Fin 4 ⊕ Fin 4) ↦
      MvPolynomial.X (Sum.inl (Sum.inl p.1, Sum.inr p.2))
  let S21 : Set (MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ) :=
    Set.range fun p : (Fin 4 ⊕ Fin 4) × (Fin 3 ⊕ Fin 3) ↦
      MvPolynomial.X (Sum.inl (Sum.inr p.1, Sum.inl p.2))
  let S11 : Set (MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ) :=
    Set.range fun p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) ↦
      symp11Poly p.1 p.2 - muPoly * MvPolynomial.C (JQ 3 p.1 p.2)
  let S22 : Set (MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ) :=
    Set.range fun p : (Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4) ↦
      symp22Poly p.1 p.2 - muPoly * MvPolynomial.C (JQ 4 p.1 p.2)
  refine isQAlgebraicSubgroup_of_eq_zeroLocus gspProd_6_8 (S12 ∪ S21 ∪ S11 ∪ S22) fun M ↦ ?_
  constructor
  · rintro ⟨h12, h21, μ, h1, h2⟩ P hP
    rcases hP with (((⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨⟨a, b⟩, rfl⟩) | ⟨⟨a, b⟩, rfl⟩)
    · simpa [evalGL, Matrix.toBlocks₁₂] using congr_fun (congr_fun h12 a) b
    · simpa [evalGL, Matrix.toBlocks₂₁] using congr_fun (congr_fun h21 a) b
    · dsimp only
      have hsub : evalGL M (symp11Poly a b - muPoly * MvPolynomial.C (JQ 3 a b)) =
          evalGL M (symp11Poly a b) - evalGL M muPoly * (JQ 3 a b : ℂ) := by
        unfold evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_symp11Poly, evalGL_symp11Poly]
      have hJ : (JQ 3 a b : ℂ) = JC 3 a b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 3) a) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ, h1]; simp [hJ30]
    · dsimp only
      have hsub : evalGL M (symp22Poly a b - muPoly * MvPolynomial.C (JQ 4 a b)) =
          evalGL M (symp22Poly a b) - evalGL M muPoly * (JQ 4 a b : ℂ) := by
        unfold evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_symp22Poly, evalGL_symp11Poly]
      have hJ : (JQ 4 a b : ℂ) = JC 4 a b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 4) a) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ, h1, h2]; simp [hJ30]
  · intro hall
    have h12 : (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₂ = 0 := by
      ext a b
      have h := hall _ (Or.inl (Or.inl (Or.inl ⟨(a, b), rfl⟩)))
      simpa [evalGL, Matrix.toBlocks₁₂] using h
    have h21 : (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₁ = 0 := by
      ext a b
      have h := hall _ (Or.inl (Or.inl (Or.inr ⟨(a, b), rfl⟩)))
      simpa [evalGL, Matrix.toBlocks₂₁] using h
    let μc : ℂ := ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3 *
      (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) (Sum.inr 0) (Sum.inl 0)
    have h1 : (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3 *
        (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ = μc • JC 3 := by
      ext a b
      have h := hall _ (Or.inl (Or.inr ⟨(a, b), rfl⟩))
      dsimp only at h
      have hsub : evalGL M (symp11Poly a b - muPoly * MvPolynomial.C (JQ 3 a b)) =
          evalGL M (symp11Poly a b) - evalGL M muPoly * (JQ 3 a b : ℂ) := by
        unfold evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_symp11Poly, evalGL_symp11Poly, sub_eq_zero] at h
      have hJ : (JQ 3 a b : ℂ) = JC 3 a b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 3) a) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ] at h; simpa [μc] using h
    have h2 : (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ᵀ * JC 4 *
        (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ = μc • JC 4 := by
      ext a b
      have h := hall _ (Or.inr ⟨(a, b), rfl⟩)
      dsimp only at h
      have hsub : evalGL M (symp22Poly a b - muPoly * MvPolynomial.C (JQ 4 a b)) =
          evalGL M (symp22Poly a b) - evalGL M muPoly * (JQ 4 a b : ℂ) := by
        unfold evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_symp22Poly, evalGL_symp11Poly, sub_eq_zero] at h
      have hJ : (JQ 4 a b : ℂ) = JC 4 a b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 4) a) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ] at h; simpa [μc] using h
    have hμ_ne : μc ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1
      have hMeq : (M : Matrix BlowupIdx BlowupIdx ℂ) =
          Matrix.fromBlocks (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ 0 0
            (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₂₂ := by
        rw [← h12, ← h21, Matrix.fromBlocks_toBlocks]
      have hprod : (M : Matrix BlowupIdx BlowupIdx ℂ) *
          ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ) = 1 := M.val_inv
      set Minv : Matrix BlowupIdx BlowupIdx ℂ := ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ)
      rw [hMeq, ← Matrix.fromBlocks_toBlocks Minv, Matrix.fromBlocks_multiply] at hprod
      have h11 : (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ *
          ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ = 1 := by
        have hv := congr_arg Matrix.toBlocks₁₁ hprod
        ext i j
        have hij := congr_fun (congr_fun hv i) j
        simpa [Matrix.toBlocks₁₁, Matrix.one_apply, Minv] using hij
      have h11T : ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ *
          (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ = 1 := by
        rw [← Matrix.transpose_mul, h11, Matrix.transpose_one]
      have hJ0 : JC 3 = 0 := by
        calc JC 3 = (((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ *
              (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ) * JC 3 *
              ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ *
                ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) := by
                rw [h11T, h11]; simp
          _ = ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ *
              ((M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ᵀ * JC 3 *
                (M : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁) *
              ((M⁻¹ : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix BlowupIdx BlowupIdx ℂ).toBlocks₁₁ := by
                simp [Matrix.mul_assoc]
          _ = 0 := by rw [h1]; simp
      have h10 := congr_fun (congr_fun hJ0 (Sum.inr 0)) (Sum.inl 0)
      rw [hJ30] at h10
      exact one_ne_zero h10
    exact ⟨h12, h21, Units.mk0 μc hμ_ne, h1, h2⟩

/-- `GSp_2 ×_{𝔾_m} GSp_4 ×_{𝔾_m} GSp_8` is a **`ℚ`-algebraic subgroup** of `GL BlowupIdx ℂ`! -/
theorem isQAlgebraicSubgroup_gspProd_2_4_8 : IsQAlgebraicSubgroup gspProd_2_4_8 := by
  let S_split : Set (MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ) :=
    { P | ∃ a b : Fin 3 ⊕ Fin 3, isEllipticIdx a ≠ isEllipticIdx b ∧
        P = MvPolynomial.X (Sum.inl (Sum.inl a, Sum.inl b)) }
  refine isQAlgebraicSubgroup_of_eq_zeroLocus gspProd_2_4_8
    (vanishingQSet (gspProd_6_8 : Set _) ∪ S_split) fun M ↦ ?_
  constructor
  · rintro ⟨h68, hsp⟩ P (hP68 | ⟨a, b, hab, rfl⟩)
    · exact hP68 M h68
    · simpa [evalGL, Matrix.toBlocks₁₁] using hsp a b hab
  · intro hall
    refine ⟨isQAlgebraicSubgroup_gspProd_6_8 M fun P hP ↦ hall P (Or.inl hP), fun a b hab ↦ ?_⟩
    have h := hall _ (Or.inr ⟨a, b, hab, rfl⟩)
    simpa [evalGL, Matrix.toBlocks₁₁] using h

/-- Direct-sum weight-1 reference filtration on `BlowupIdx → ℂ` (`siegelRefFiltration 3 ⊕ siegelRefFiltration 4`). -/
def refFiltration_3_4 : ℤ → Submodule ℂ (BlowupIdx → ℂ) :=
  fun p ↦
    if p ≤ 0 then ⊤
    else if p = 1 then
      { carrier := { v | (∀ j : Fin 3, v (Sum.inl (Sum.inr j)) = 0) ∧
                         (∀ j : Fin 4, v (Sum.inr (Sum.inr j)) = 0) }
        zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        add_mem' := fun {u v} hu hv ↦
          ⟨fun j ↦ by simp [hu.1 j, hv.1 j], fun j ↦ by simp [hu.2 j, hv.2 j]⟩
        smul_mem' := fun c u hu ↦
          ⟨fun j ↦ by simp [hu.1 j], fun j ↦ by simp [hu.2 j]⟩ }
    else ⊥

private lemma mem_F0End_refFiltration_3_4_iff (X : Matrix BlowupIdx BlowupIdx ℂ)
    (h12 : X.toBlocks₁₂ = 0) (h21 : X.toBlocks₂₁ = 0) :
    X ∈ F0End refFiltration_3_4 ↔
      X.toBlocks₁₁.toBlocks₂₁ = 0 ∧ X.toBlocks₂₂.toBlocks₂₁ = 0 := by
  constructor
  · intro hX
    refine ⟨?_, ?_⟩
    · ext j i
      let e : BlowupIdx → ℂ := Pi.single (Sum.inl (Sum.inl i)) 1
      have he : e ∈ refFiltration_3_4 1 := by
        simp only [refFiltration_3_4, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte]
        exact ⟨fun k ↦ by simp [e], fun k ↦ by simp [e]⟩
      have hmul := hX 1 e he
      simp only [refFiltration_3_4, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte] at hmul
      have hj := hmul.1 j
      simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      exact hj
    · ext j i
      let e : BlowupIdx → ℂ := Pi.single (Sum.inr (Sum.inl i)) 1
      have he : e ∈ refFiltration_3_4 1 := by
        simp only [refFiltration_3_4, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte]
        exact ⟨fun k ↦ by simp [e], fun k ↦ by simp [e]⟩
      have hmul := hX 1 e he
      simp only [refFiltration_3_4, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte] at hmul
      have hj := hmul.2 j
      simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      exact hj
  · rintro ⟨h1, h2⟩ p v hv
    by_cases hp0 : p ≤ 0
    · simp [refFiltration_3_4, hp0]
    · by_cases hp1 : p = 1
      · subst hp1
        simp only [refFiltration_3_4, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte] at hv ⊢
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
          have ha : ∑ i : Fin 3, X (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) * v (Sum.inl (Sum.inl i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              have h0 : X (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) = 0 := congr_fun (congr_fun h1 j) i
              rw [h0, zero_mul]
          have hb : ∑ i : Fin 3, X (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr i)) * v (Sum.inl (Sum.inr i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [hv.1 i, mul_zero]
          have hc : ∑ k : Fin 4 ⊕ Fin 4, X (Sum.inl (Sum.inr j)) (Sum.inr k) * v (Sum.inr k) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have h0 : X (Sum.inl (Sum.inr j)) (Sum.inr k) = 0 := congr_fun (congr_fun h12 (Sum.inr j)) k
              rw [h0, zero_mul]
          rw [ha, hb, hc]; simp
        · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          have ha : ∑ k : Fin 3 ⊕ Fin 3, X (Sum.inr (Sum.inr j)) (Sum.inl k) * v (Sum.inl k) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have h0 : X (Sum.inr (Sum.inr j)) (Sum.inl k) = 0 := congr_fun (congr_fun h21 (Sum.inr j)) k
              rw [h0, zero_mul]
          rw [ha, zero_add, Fintype.sum_sum_type]
          have hb : ∑ i : Fin 4, X (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) * v (Sum.inr (Sum.inl i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              have h0 : X (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) = 0 := congr_fun (congr_fun h2 j) i
              rw [h0, zero_mul]
          have hc : ∑ i : Fin 4, X (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr i)) * v (Sum.inr (Sum.inr i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [hv.2 i, mul_zero]
          rw [hb, hc, add_zero]
      · simp only [refFiltration_3_4, hp0, hp1, ↓reduceIte, Submodule.mem_bot] at hv ⊢
        rw [hv, Matrix.mulVec_zero]

/-- Helper: directional derivative of `symp11Poly` at `1` equals `(X₁₁ᵀ J₃ + J₃ X₁₁)_{a, b}`. -/
private lemma dEvalId_symp11Poly (a b : Fin 3 ⊕ Fin 3) (X : Matrix BlowupIdx BlowupIdx ℂ) :
    dEvalId (symp11Poly a b) X = (X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁) a b := by
  -- Pull back along the natural inclusion of `(Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) ⊕ Unit` into `BlowupIdx × BlowupIdx ⊕ Unit`
  -- by direct expansion (same 2-sum calculation as `dEvalId_sympEntryPoly`):
  unfold dEvalId symp11Poly
  have hunit : MvPolynomial.pderiv (Sum.inr () : BlowupIdx × BlowupIdx ⊕ Unit)
      (∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
        MvPolynomial.C (JQ 3 r s) * MvPolynomial.X (Sum.inl (Sum.inl r, Sum.inl a)) *
          MvPolynomial.X (Sum.inl (Sum.inl s, Sum.inl b))) = 0 := by
    simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      Pi.single_apply, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  rw [hunit]
  have hz0 : evalGL (1 : Matrix.GeneralLinearGroup BlowupIdx ℂ) 0 = 0 := by unfold evalGL; simp
  rw [hz0, zero_mul, sub_zero]
  simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    zero_mul, zero_add, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    eq_ratCast, evalGL, Sum.elim_inl, Units.val_one]
  let ev : MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ →ₐ[ℚ] ℂ :=
    MvPolynomial.aeval
      (Sum.elim (fun ij : BlowupIdx × BlowupIdx ↦ (1 : Matrix BlowupIdx BlowupIdx ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ).det : ℂˣ)⁻¹ : ℂ)))
  have hterm : ∀ ij : BlowupIdx × BlowupIdx,
      (∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
        ((JQ 3 r s : ℂ) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inl r, Sum.inl a)))) *
          (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl s) (Sum.inl b) +
         (JQ 3 r s : ℂ) * (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl r) (Sum.inl a) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inl s, Sum.inl b)))))) * X ij.1 ij.2 =
      (match ij with
       | (Sum.inl u, Sum.inl v) =>
           ((JQ 3 u b : ℂ) * (if v = a then 1 else 0) + (JQ 3 a u : ℂ) * (if v = b then 1 else 0)) *
             X (Sum.inl u) (Sum.inl v)
       | _ => 0) := by
    rintro ⟨p, q⟩
    rcases p with u | u <;> rcases q with v | v
    · congr 1
      simp only [Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, apply_ite ev, map_one, map_zero]
      simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
          (JQ 3 r s : ℂ) * (if r = u ∧ a = v then 1 else 0) *
            (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl s) (Sum.inl b) =
          (JQ 3 u b : ℂ) * (if v = a then 1 else 0) := by
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single b]
          · simp [eq_comm]
          · intro s _ hsb; simp [hsb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hru
          exact Finset.sum_eq_zero fun s _ ↦ by simp [hru]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
          (JQ 3 r s : ℂ) * (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl r) (Sum.inl a) *
            (if s = u ∧ b = v then 1 else 0) = (JQ 3 a u : ℂ) * (if v = b then 1 else 0) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single u]
          · simp [eq_comm]
          · intro s _ hsu; simp [hsu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hra
          exact Finset.sum_eq_zero fun s _ ↦ by simp [hra]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]
    · simp
    · simp
    · simp
  have hall := Finset.sum_congr rfl fun ij (_ : ij ∈ Finset.univ) ↦ hterm ij
  change (∑ ij : BlowupIdx × BlowupIdx,
      (∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
        ((JQ 3 r s : ℂ) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inl r, Sum.inl a)))) *
          (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl s) (Sum.inl b) +
         (JQ 3 r s : ℂ) * (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inl r) (Sum.inl a) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inl s, Sum.inl b)))))) * X ij.1 ij.2) = _
  rw [hall, Fintype.sum_prod_type, Fintype.sum_sum_type]
  refine Eq.trans ?_ (show ∑ u : Fin 3 ⊕ Fin 3, ∑ v : Fin 3 ⊕ Fin 3,
      ((JQ 3 u b : ℂ) * (if v = a then 1 else 0) + (JQ 3 a u : ℂ) * (if v = b then 1 else 0)) *
        X (Sum.inl u) (Sum.inl v) = (X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁) a b by
    simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    have hS1 : ∑ u : Fin 3 ⊕ Fin 3, ∑ v : Fin 3 ⊕ Fin 3,
        (if v = b then (JQ 3 a u : ℂ) * X (Sum.inl u) (Sum.inl v) else 0) = (JC 3 * X.toBlocks₁₁) a b := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.toBlocks₁₁,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hJ : (JQ 3 a u : ℂ) = JC 3 a u := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 3) a) u
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ]
    have hS2 : ∑ u : Fin 3 ⊕ Fin 3, ∑ v : Fin 3 ⊕ Fin 3,
        (if v = a then (JQ 3 u b : ℂ) * X (Sum.inl u) (Sum.inl v) else 0) = (X.toBlocks₁₁ᵀ * JC 3) a b := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.toBlocks₁₁, Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hJ : (JQ 3 u b : ℂ) = JC 3 u b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 3) u) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ, mul_comm]
    rw [hS1, hS2]; rfl)
  rw [Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl), add_zero]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun _ _ ↦ rfl), add_zero]

private lemma dEvalId_symp22Poly (a b : Fin 4 ⊕ Fin 4) (X : Matrix BlowupIdx BlowupIdx ℂ) :
    dEvalId (symp22Poly a b) X = (X.toBlocks₂₂ᵀ * JC 4 + JC 4 * X.toBlocks₂₂) a b := by
  unfold dEvalId symp22Poly
  have hunit : MvPolynomial.pderiv (Sum.inr () : BlowupIdx × BlowupIdx ⊕ Unit)
      (∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
        MvPolynomial.C (JQ 4 r s) * MvPolynomial.X (Sum.inl (Sum.inr r, Sum.inr a)) *
          MvPolynomial.X (Sum.inl (Sum.inr s, Sum.inr b))) = 0 := by
    simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      Pi.single_apply, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  rw [hunit]
  have hz0 : evalGL (1 : Matrix.GeneralLinearGroup BlowupIdx ℂ) 0 = 0 := by unfold evalGL; simp
  rw [hz0, zero_mul, sub_zero]
  simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    zero_mul, zero_add, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    eq_ratCast, evalGL, Sum.elim_inl, Units.val_one]
  let ev : MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ →ₐ[ℚ] ℂ :=
    MvPolynomial.aeval
      (Sum.elim (fun ij : BlowupIdx × BlowupIdx ↦ (1 : Matrix BlowupIdx BlowupIdx ℂ) ij.1 ij.2)
        (fun _ : Unit ↦ (((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ).det : ℂˣ)⁻¹ : ℂ)))
  have hterm : ∀ ij : BlowupIdx × BlowupIdx,
      (∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
        ((JQ 4 r s : ℂ) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inr r, Sum.inr a)))) *
          (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inr s) (Sum.inr b) +
         (JQ 4 r s : ℂ) * (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inr r) (Sum.inr a) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inr s, Sum.inr b)))))) * X ij.1 ij.2 =
      (match ij with
       | (Sum.inr u, Sum.inr v) =>
           ((JQ 4 u b : ℂ) * (if v = a then 1 else 0) + (JQ 4 a u : ℂ) * (if v = b then 1 else 0)) *
             X (Sum.inr u) (Sum.inr v)
       | _ => 0) := by
    rintro ⟨p, q⟩
    rcases p with u | u <;> rcases q with v | v
    · simp
    · simp
    · simp
    · congr 1
      simp only [Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, apply_ite ev,
        map_one, map_zero]
      simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
          (JQ 4 r s : ℂ) * (if r = u ∧ a = v then 1 else 0) *
            (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inr s) (Sum.inr b) =
          (JQ 4 u b : ℂ) * (if v = a then 1 else 0) := by
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single b]
          · simp [eq_comm]
          · intro s _ hsb; simp [hsb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hru
          exact Finset.sum_eq_zero fun s _ ↦ by simp [hru]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
          (JQ 4 r s : ℂ) * (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inr r) (Sum.inr a) *
            (if s = u ∧ b = v then 1 else 0) = (JQ 4 a u : ℂ) * (if v = b then 1 else 0) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single u]
          · simp [eq_comm]
          · intro s _ hsu; simp [hsu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hra
          exact Finset.sum_eq_zero fun s _ ↦ by simp [hra]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]
  have hall := Finset.sum_congr rfl fun ij (_ : ij ∈ Finset.univ) ↦ hterm ij
  change (∑ ij : BlowupIdx × BlowupIdx,
      (∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
        ((JQ 4 r s : ℂ) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inr r, Sum.inr a)))) *
          (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inr s) (Sum.inr b) +
         (JQ 4 r s : ℂ) * (1 : Matrix BlowupIdx BlowupIdx ℂ) (Sum.inr r) (Sum.inr a) *
          (ev (Pi.single (M := fun _ : BlowupIdx × BlowupIdx ⊕ Unit ↦ MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ)
            (Sum.inl ij) 1 (Sum.inl (Sum.inr s, Sum.inr b)))))) * X ij.1 ij.2) = _
  rw [hall, Fintype.sum_prod_type, Fintype.sum_sum_type]
  refine Eq.trans ?_ (show ∑ u : Fin 4 ⊕ Fin 4, ∑ v : Fin 4 ⊕ Fin 4,
      ((JQ 4 u b : ℂ) * (if v = a then 1 else 0) + (JQ 4 a u : ℂ) * (if v = b then 1 else 0)) *
        X (Sum.inr u) (Sum.inr v) = (X.toBlocks₂₂ᵀ * JC 4 + JC 4 * X.toBlocks₂₂) a b by
    simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    have hS1 : ∑ u : Fin 4 ⊕ Fin 4, ∑ v : Fin 4 ⊕ Fin 4,
        (if v = b then (JQ 4 a u : ℂ) * X (Sum.inr u) (Sum.inr v) else 0) = (JC 4 * X.toBlocks₂₂) a b := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.toBlocks₂₂,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hJ : (JQ 4 a u : ℂ) = JC 4 a u := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 4) a) u
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ]
    have hS2 : ∑ u : Fin 4 ⊕ Fin 4, ∑ v : Fin 4 ⊕ Fin 4,
        (if v = a then (JQ 4 u b : ℂ) * X (Sum.inr u) (Sum.inr v) else 0) = (X.toBlocks₂₂ᵀ * JC 4) a b := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.toBlocks₂₂, Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hJ : (JQ 4 u b : ℂ) = JC 4 u b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 4) u) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ, mul_comm]
    rw [hS1, hS2]; rfl)
  rw [Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl), zero_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun _ _ ↦ rfl), zero_add]

/-- Helper: every element `X ∈ lieAlgebra gspProd_6_8` is block-diagonal with equal similitude
scalars `c₀` on both symplectic blocks `X₁₁, X₂₂` (`X₁₁ᵀ J₃ + J₃ X₁₁ = c₀ • J₃` and
`X₂₂ᵀ J₄ + J₄ X₂₂ = c₀ • J₄`). -/
private lemma lieAlgebra_gspProd_6_8_similitude {X : Matrix BlowupIdx BlowupIdx ℂ}
    (hX : X ∈ lieAlgebra gspProd_6_8) :
    X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧
    let c0 : ℂ := (X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁) (Sum.inr 0) (Sum.inl 0)
    X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁ = c0 • JC 3 ∧
    X.toBlocks₂₂ᵀ * JC 4 + JC 4 * X.toBlocks₂₂ = c0 • JC 4 := by
  have h12 : X.toBlocks₁₂ = 0 := by
    ext a b
    let P : MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ :=
      MvPolynomial.X (Sum.inl (Sum.inl a, Sum.inr b))
    have hP : P ∈ vanishingQSet (gspProd_6_8 : Set _) := fun M hM ↦ by
      simpa [P, evalGL, Matrix.toBlocks₁₂] using congr_fun (congr_fun hM.1 a) b
    have hd := hX P hP
    simpa [P, dEvalId, evalGL, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.toBlocks₁₂] using hd
  have h21 : X.toBlocks₂₁ = 0 := by
    ext a b
    let P : MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ :=
      MvPolynomial.X (Sum.inl (Sum.inr a, Sum.inl b))
    have hP : P ∈ vanishingQSet (gspProd_6_8 : Set _) := fun M hM ↦ by
      simpa [P, evalGL, Matrix.toBlocks₂₁] using congr_fun (congr_fun hM.2.1 a) b
    have hd := hX P hP
    simpa [P, dEvalId, evalGL, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.toBlocks₂₁] using hd
  let muPoly := symp11Poly (Sum.inr (0 : Fin 3)) (Sum.inl (0 : Fin 3))
  have hJ30 : JC 3 (Sum.inr (0 : Fin 3)) (Sum.inl (0 : Fin 3)) = 1 := by
    simp [JC, Matrix.J, Matrix.fromBlocks]
  have hderiv_sub : ∀ (A B : MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ) (c : ℚ),
      dEvalId (A - B * MvPolynomial.C c) X = dEvalId A X - (c : ℂ) * dEvalId B X := by
    intro A B c
    unfold dEvalId evalGL
    simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
      map_mul, MvPolynomial.aeval_C, eq_ratCast, sub_mul, Finset.sum_sub_distrib, mul_sub,
      Finset.mul_sum]
    have hsum : ∑ x : BlowupIdx × BlowupIdx,
        (MvPolynomial.aeval (Sum.elim (fun ij ↦ ((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix _ _ ℂ) ij.1 ij.2)
          (fun _ ↦ (((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ).det : ℂˣ)⁻¹ : ℂ))))
          (MvPolynomial.pderiv (Sum.inl x) B) * (c : ℂ) * X x.1 x.2 =
        ∑ x : BlowupIdx × BlowupIdx,
        (c : ℂ) * ((MvPolynomial.aeval (Sum.elim (fun ij ↦ ((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ) : Matrix _ _ ℂ) ij.1 ij.2)
          (fun _ ↦ (((1 : Matrix.GeneralLinearGroup BlowupIdx ℂ).det : ℂˣ)⁻¹ : ℂ))))
          (MvPolynomial.pderiv (Sum.inl x) B) * X x.1 x.2) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]; ring
  let c0 : ℂ := (X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁) (Sum.inr 0) (Sum.inl 0)
  have hEq3 : X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁ = c0 • JC 3 := by
    ext a b
    let P := symp11Poly a b - muPoly * MvPolynomial.C (JQ 3 a b)
    have hP : P ∈ vanishingQSet (gspProd_6_8 : Set _) := fun M hM ↦ by
      rcases hM with ⟨_, _, μ, h1, _⟩
      have hsub : evalGL M P = evalGL M (symp11Poly a b) - evalGL M muPoly * (JQ 3 a b : ℂ) := by
        unfold P evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_symp11Poly, evalGL_symp11Poly]
      have hJ : (JQ 3 a b : ℂ) = JC 3 a b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 3) a) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ, h1]; simp [hJ30]
    have hd := hX P hP
    rw [hderiv_sub, dEvalId_symp11Poly, dEvalId_symp11Poly, sub_eq_zero] at hd
    have hJ : (JQ 3 a b : ℂ) = JC 3 a b := by
      have := congr_fun (congr_fun (JQ_map_eq_JC 3) a) b
      simpa [RingHom.mapMatrix_apply] using this
    rw [hJ] at hd; simpa [c0, mul_comm] using hd
  have hEq4 : X.toBlocks₂₂ᵀ * JC 4 + JC 4 * X.toBlocks₂₂ = c0 • JC 4 := by
    ext a b
    let P := symp22Poly a b - muPoly * MvPolynomial.C (JQ 4 a b)
    have hP : P ∈ vanishingQSet (gspProd_6_8 : Set _) := fun M hM ↦ by
      rcases hM with ⟨_, _, μ, h1, h2⟩
      have hsub : evalGL M P = evalGL M (symp22Poly a b) - evalGL M muPoly * (JQ 4 a b : ℂ) := by
        unfold P evalGL; simp [map_sub, map_mul, eq_ratCast]
      rw [hsub, evalGL_symp22Poly, evalGL_symp11Poly]
      have hJ : (JQ 4 a b : ℂ) = JC 4 a b := by
        have := congr_fun (congr_fun (JQ_map_eq_JC 4) a) b
        simpa [RingHom.mapMatrix_apply] using this
      rw [hJ, h1, h2]; simp [hJ30]
    have hd := hX P hP
    rw [hderiv_sub, dEvalId_symp22Poly, dEvalId_symp11Poly, sub_eq_zero] at hd
    have hJ : (JQ 4 a b : ℂ) = JC 4 a b := by
      have := congr_fun (congr_fun (JQ_map_eq_JC 4) a) b
      simpa [RingHom.mapMatrix_apply] using this
    rw [hJ] at hd; simpa [c0, mul_comm] using hd
  exact ⟨h12, h21, hEq3, hEq4⟩

/-- Helper: every element `X ∈ lieAlgebra gspProd_6_8` is block-diagonal with symmetric lower-left
subblocks `(X₁₁.toBlocks₂₁, X₂₂.toBlocks₂₁) ∈ SymMatrices 3 × SymMatrices 4`. -/
private lemma lieAlgebra_gspProd_6_8_blocks {X : Matrix BlowupIdx BlowupIdx ℂ}
    (hX : X ∈ lieAlgebra gspProd_6_8) :
    X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧
    X.toBlocks₁₁.toBlocks₂₁ ∈ SymMatrices 3 ∧ X.toBlocks₂₂.toBlocks₂₁ ∈ SymMatrices 4 := by
  rcases lieAlgebra_gspProd_6_8_similitude hX with ⟨h12, h21, hEq3, hEq4⟩
  have hsym3 : X.toBlocks₁₁.toBlocks₂₁ ∈ SymMatrices 3 := by
    change X.toBlocks₁₁.toBlocks₂₁ᵀ = X.toBlocks₁₁.toBlocks₂₁
    ext i j
    have h1 := congr_fun (congr_fun hEq3 (Sum.inl i)) (Sum.inl j)
    have hJ0 : JC 3 (Sum.inl i) (Sum.inl j) = 0 := by simp [JC, Matrix.J, Matrix.fromBlocks]
    rw [Matrix.smul_apply, hJ0, smul_zero] at h1
    have hL : (X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁) (Sum.inl i) (Sum.inl j) =
        X.toBlocks₁₁.toBlocks₂₁ j i - X.toBlocks₁₁.toBlocks₂₁ i j := by
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp [JC, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.toBlocks₂₁, sub_eq_add_neg]
    rw [hL, sub_eq_zero] at h1
    exact h1
  have hsym4 : X.toBlocks₂₂.toBlocks₂₁ ∈ SymMatrices 4 := by
    change X.toBlocks₂₂.toBlocks₂₁ᵀ = X.toBlocks₂₂.toBlocks₂₁
    ext i j
    have h1 := congr_fun (congr_fun hEq4 (Sum.inl i)) (Sum.inl j)
    have hJ0 : JC 4 (Sum.inl i) (Sum.inl j) = 0 := by simp [JC, Matrix.J, Matrix.fromBlocks]
    rw [Matrix.smul_apply, hJ0, smul_zero] at h1
    have hL : (X.toBlocks₂₂ᵀ * JC 4 + JC 4 * X.toBlocks₂₂) (Sum.inl i) (Sum.inl j) =
        X.toBlocks₂₂.toBlocks₂₁ j i - X.toBlocks₂₂.toBlocks₂₁ i j := by
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp [JC, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.toBlocks₂₁, sub_eq_add_neg]
    rw [hL, sub_eq_zero] at h1
    exact h1
  exact ⟨h12, h21, hsym3, hsym4⟩

/-- Helper: any lower-left symmetric pair `(R₃, R₄) ∈ SymMatrices 3 × SymMatrices 4` lifts to a
unipotent tangent vector in `lieAlgebra gspProd_6_8` (and in `lieAlgebra gspProd_2_4_8` when `R₃`
splits as `1 + 2`)! -/
private lemma lowerBlock_mem_lieAlgebra_gspProd (R₃ : SymMatrices 3) (R₄ : SymMatrices 4) :
    Matrix.fromBlocks (Matrix.fromBlocks 0 0 R₃.1 0) 0 0 (Matrix.fromBlocks 0 0 R₄.1 0) ∈
      lieAlgebra gspProd_6_8 := by
  let N : Matrix BlowupIdx BlowupIdx ℂ :=
    Matrix.fromBlocks (Matrix.fromBlocks 0 0 R₃.1 0) 0 0 (Matrix.fromBlocks 0 0 R₄.1 0)
  have hN2 : N * N = 0 := by
    simp [N, Matrix.fromBlocks_multiply]
  have htr : Matrix.trace N = 0 := by
    simp [N, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  refine mem_lieAlgebra_of_curve (fun t ↦ 1 + t • N) N (by simp) ?_ ?_ ?_
  · intro i j
    have h1 : HasDerivAt (fun t : ℂ ↦ (1 : Matrix BlowupIdx BlowupIdx ℂ) i j + t * N i j) (0 + 1 * N i j) 0 :=
      (hasDerivAt_const (0 : ℂ) _).add ((hasDerivAt_id (0 : ℂ)).mul_const (N i j))
    simpa using h1
  · have hdet1 : ∀ t : ℂ, (1 + t • N).det = 1 := by
      intro t
      have heq : 1 + t • N =
          Matrix.fromBlocks (Matrix.fromBlocks 1 0 (t • R₃.1) 1) 0 0
            (Matrix.fromBlocks 1 0 (t • R₄.1) 1) := by
        rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
        simp only [smul_zero, add_zero]
        congr 1
        · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
        · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
      simp [heq]
    have hfun : (fun t : ℂ ↦ (1 + t • N).det⁻¹) = fun _ ↦ 1 := by
      funext t; rw [hdet1 t, inv_one]
    rw [hfun, htr, neg_zero]
    exact hasDerivAt_const (0 : ℂ) (1 : ℂ)
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    let M : Matrix.GeneralLinearGroup BlowupIdx ℂ :=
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
    have hMeq : (M : Matrix BlowupIdx BlowupIdx ℂ) =
        Matrix.fromBlocks (Matrix.fromBlocks 1 0 (t • R₃.1) 1) 0 0
          (Matrix.fromBlocks 1 0 (t • R₄.1) 1) := by
      change 1 + t • N = _
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      simp only [smul_zero, add_zero]
      congr 1
      · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
      · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
    refine ⟨M, ?_, rfl⟩
    refine ⟨by rw [hMeq]; simp, by rw [hMeq]; simp, 1, ?_, ?_⟩
    · rw [hMeq]; simp only [Matrix.toBlocks_fromBlocks₁₁, Units.val_one, one_smul]
      have hR3 : R₃.1ᵀ = R₃.1 := R₃.2
      simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_smul, hR3]
    · rw [hMeq]; simp only [Matrix.toBlocks_fromBlocks₂₂, Units.val_one, one_smul]
      have hR4 : R₄.1ᵀ = R₄.1 := R₄.2
      simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_smul, hR4]

/-- **Exact Mumford-Tate `flagOrbitDim` for `GSp_6 ×_{𝔾_m} GSp_8`: `d(S) = 6 + 10 = 16`!** -/
theorem flagOrbitDim_gspProd_6_8 :
    flagOrbitDim gspProd_6_8 refFiltration_3_4 = 16 := by
  unfold flagOrbitDim
  let π : lieAlgebra gspProd_6_8 →ₗ[ℂ] (SymMatrices 3 × SymMatrices 4) :=
    { toFun := fun X ↦
        (⟨X.1.toBlocks₁₁.toBlocks₂₁, (lieAlgebra_gspProd_6_8_blocks X.2).2.2.1⟩,
         ⟨X.1.toBlocks₂₂.toBlocks₂₁, (lieAlgebra_gspProd_6_8_blocks X.2).2.2.2⟩)
      map_add' := fun X Y ↦ by ext i j <;> rfl
      map_smul' := fun c X ↦ by ext i j <;> rfl }
  have hker : LinearMap.ker π = (F0End refFiltration_3_4).comap (lieAlgebra gspProd_6_8).subtype := by
    ext X
    have hblk := lieAlgebra_gspProd_6_8_blocks X.2
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      mem_F0End_refFiltration_3_4_iff X.1 hblk.1 hblk.2.1, π, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero, Subtype.ext_iff]
    rfl
  have hsurj : Function.Surjective π := by
    rintro ⟨R₃, R₄⟩
    refine ⟨⟨Matrix.fromBlocks (Matrix.fromBlocks 0 0 R₃.1 0) 0 0 (Matrix.fromBlocks 0 0 R₄.1 0),
      lowerBlock_mem_lieAlgebra_gspProd R₃ R₄⟩, ?_⟩
    ext i j <;> simp [π]
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)
  rw [e.finrank_eq, Module.finrank_prod, finrank_symMatrices, finrank_symMatrices]

/-- Split symmetric `3 × 3` matrices: `R ∈ Sym_3(ℂ)` with `R 0 1 = R 0 2 = R 1 0 = R 2 0 = 0`,
isomorphic to `ℂ × Sym_2(ℂ)` of dimension `1 + 3 = 4`. -/
def SplitSym3 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := { R | Rᵀ = R ∧ ∀ i j : Fin 3, (decide (i = 0) ≠ decide (j = 0)) → R i j = 0 }
  zero_mem' := ⟨by simp, fun _ _ _ ↦ rfl⟩
  add_mem' {X Y} hX hY :=
    ⟨by rw [Matrix.transpose_add, hX.1, hY.1], fun i j hij ↦ by simp [hX.2 i j hij, hY.2 i j hij]⟩
  smul_mem' c X hX :=
    ⟨by rw [Matrix.transpose_smul, hX.1], fun i j hij ↦ by simp [hX.2 i j hij]⟩

theorem finrank_splitSym3 : Module.finrank ℂ SplitSym3 = 4 := by
  let e : SplitSym3 ≃ₗ[ℂ] (ℂ × SymMatrices 2) :=
    { toFun := fun R ↦
        (R.1 0 0, ⟨Matrix.of fun i j : Fin 2 ↦ R.1 i.succ j.succ, by
          ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
          exact congr_fun (congr_fun R.2.1 i.succ) j.succ⟩)
      map_add' := fun X Y ↦ by ext <;> rfl
      map_smul' := fun c X ↦ by ext <;> rfl
      invFun := fun ⟨c, B⟩ ↦
        ⟨Matrix.of fun i j : Fin 3 ↦
          Fin.cases (Fin.cases c (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B.1 i' j') j) i,
         ⟨by
           ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
           refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
           · rfl
           · rfl
           · rfl
           · exact congr_fun (congr_fun B.2 i') j',
          by
           intro i j hij
           fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at hij ⊢ <;> rfl⟩⟩
      left_inv := fun R ↦ by
        apply Subtype.ext; ext i j; simp only [Matrix.of_apply]
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rfl
        · exact (R.2.2 0 j'.succ (by simp [Fin.succ_ne_zero])).symm
        · exact (R.2.2 i'.succ 0 (by simp [Fin.succ_ne_zero])).symm
        · rfl
      right_inv := fun ⟨c, B⟩ ↦ by ext <;> simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self, finrank_symMatrices]

/-- **Exact Mumford-Tate `flagOrbitDim` for `GSp_2 ×_{𝔾_m} GSp_4 ×_{𝔾_m} GSp_8`: `d(W') = d(E) = 1 + 3 + 10 = 14`!** -/
theorem flagOrbitDim_gspProd_2_4_8 :
    flagOrbitDim gspProd_2_4_8 refFiltration_3_4 = 14 := by
  unfold flagOrbitDim
  have hle_lie : lieAlgebra gspProd_2_4_8 ≤ lieAlgebra gspProd_6_8 := by
    intro X hX P hP
    exact hX P (fun M hM ↦ hP M hM.1)
  have hsplit_lie : ∀ X : lieAlgebra gspProd_2_4_8, X.1.toBlocks₁₁.toBlocks₂₁ ∈ SplitSym3 := by
    intro X
    have hblk := lieAlgebra_gspProd_6_8_blocks (hle_lie X.2)
    refine ⟨hblk.2.2.1, fun i j hij ↦ ?_⟩
    let P : MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ :=
      MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr i), Sum.inl (Sum.inl j)))
    have hP : P ∈ vanishingQSet (gspProd_2_4_8 : Set _) := fun M hM ↦ by
      have h0 := hM.2 (Sum.inr i) (Sum.inl j) hij
      simpa [P, evalGL, Matrix.toBlocks₁₁] using h0
    have hd := X.2 P hP
    simpa [P, dEvalId, evalGL, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₁] using hd
  let π : lieAlgebra gspProd_2_4_8 →ₗ[ℂ] (SplitSym3 × SymMatrices 4) :=
    { toFun := fun X ↦
        (⟨X.1.toBlocks₁₁.toBlocks₂₁, hsplit_lie X⟩,
         ⟨X.1.toBlocks₂₂.toBlocks₂₁, (lieAlgebra_gspProd_6_8_blocks (hle_lie X.2)).2.2.2⟩)
      map_add' := fun X Y ↦ by ext i j <;> rfl
      map_smul' := fun c X ↦ by ext i j <;> rfl }
  have hker : LinearMap.ker π = (F0End refFiltration_3_4).comap (lieAlgebra gspProd_2_4_8).subtype := by
    ext X
    have hblk := lieAlgebra_gspProd_6_8_blocks (hle_lie X.2)
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      mem_F0End_refFiltration_3_4_iff X.1 hblk.1 hblk.2.1, π, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero, Subtype.ext_iff]
    rfl
  have hsurj : Function.Surjective π := by
    rintro ⟨R₃, R₄⟩
    let N : Matrix BlowupIdx BlowupIdx ℂ :=
      Matrix.fromBlocks (Matrix.fromBlocks 0 0 R₃.1 0) 0 0 (Matrix.fromBlocks 0 0 R₄.1 0)
    have hN_mem : N ∈ lieAlgebra gspProd_2_4_8 := by
      have hN2 : N * N = 0 := by simp [N, Matrix.fromBlocks_multiply]
      have htr : Matrix.trace N = 0 := by simp [N, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
      refine mem_lieAlgebra_of_curve (fun t ↦ 1 + t • N) N (by simp) ?_ ?_ ?_
      · intro i j
        have h1 : HasDerivAt (fun t : ℂ ↦ (1 : Matrix BlowupIdx BlowupIdx ℂ) i j + t * N i j) (0 + 1 * N i j) 0 :=
          (hasDerivAt_const (0 : ℂ) _).add ((hasDerivAt_id (0 : ℂ)).mul_const (N i j))
        simpa using h1
      · have hdet1 : ∀ t : ℂ, (1 + t • N).det = 1 := by
          intro t
          have heq : 1 + t • N =
              Matrix.fromBlocks (Matrix.fromBlocks 1 0 (t • R₃.1) 1) 0 0
                (Matrix.fromBlocks 1 0 (t • R₄.1) 1) := by
            rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
            simp only [smul_zero, add_zero]
            congr 1
            · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
            · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
          simp [heq]
        have hfun : (fun t : ℂ ↦ (1 + t • N).det⁻¹) = fun _ ↦ 1 := by
          funext t; rw [hdet1 t, inv_one]
        rw [hfun, htr, neg_zero]
        exact hasDerivAt_const (0 : ℂ) (1 : ℂ)
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        let M : Matrix.GeneralLinearGroup BlowupIdx ℂ :=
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
        have hMeq : (M : Matrix BlowupIdx BlowupIdx ℂ) =
            Matrix.fromBlocks (Matrix.fromBlocks 1 0 (t • R₃.1) 1) 0 0
              (Matrix.fromBlocks 1 0 (t • R₄.1) 1) := by
          change 1 + t • N = _
          rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
          simp only [smul_zero, add_zero]
          congr 1
          · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
          · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
        refine ⟨M, ⟨?_, ?_⟩, rfl⟩
        · refine ⟨by rw [hMeq]; simp, by rw [hMeq]; simp, 1, ?_, ?_⟩
          · rw [hMeq]; simp only [Matrix.toBlocks_fromBlocks₁₁, Units.val_one, one_smul]
            simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
              Matrix.transpose_smul, R₃.2.1]
          · rw [hMeq]; simp only [Matrix.toBlocks_fromBlocks₂₂, Units.val_one, one_smul]
            have hR4 : R₄.1ᵀ = R₄.1 := R₄.2
            simp [JC, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
              Matrix.transpose_smul, hR4]
        · rw [hMeq]; simp only [Matrix.toBlocks_fromBlocks₁₁]
          intro a b hab
          rcases a with i | i <;> rcases b with j | j
          · have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
            simp [Matrix.fromBlocks, hij]
          · simp [Matrix.fromBlocks]
          · simp [Matrix.fromBlocks, R₃.2.2 i j hab]
          · have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
            simp [Matrix.fromBlocks, hij]
    refine ⟨⟨N, hN_mem⟩, ?_⟩
    ext i j <;> simp [π, N]
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)
  rw [e.finrank_eq, Module.finrank_prod, finrank_splitSym3, finrank_symMatrices]

end ConcreteBlowupGroups

/-! ### 3. variation Pullback Local System & Compatible-Marking Fiberwise Mumford–Tate Equality -/

section PullbackLocalSystem

/-- Pushforward of path homotopy classes along a continuous map `π : S → T`. -/
def pathQuotMap {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (π : S → T) (hπ : Continuous π) {a b : S} :
    Path.Homotopic.Quotient a b → Path.Homotopic.Quotient (π a) (π b) :=
  Quotient.lift (fun p ↦ Path.Homotopic.Quotient.mk (p.map hπ))
    (fun _ _ ⟨H⟩ ↦ Quotient.sound ⟨H.map ⟨π, hπ⟩⟩)

/-- **Genuine variation Pullback of an Integral Local System** along a continuous map `π : S → T`! -/
def pullbackIntegralLocalSystem {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (π : S → T) (hπ : Continuous π) (L : IntegralLocalSystem T) :
    IntegralLocalSystem S where
  fiber s := L.fiber (π s)
  addCommGroup s := L.addCommGroup (π s)
  finite s := L.finite (π s)
  free s := L.free (π s)
  qFiber s := L.qFiber (π s)
  qAddCommGroup s := L.qAddCommGroup (π s)
  qModule s := L.qModule (π s)
  qFinite s := L.qFinite (π s)
  cFiber s := L.cFiber (π s)
  cAddCommGroup s := L.cAddCommGroup (π s)
  cModule s := L.cModule (π s)
  cFinite s := L.cFinite (π s)
  ιℚ s := L.ιℚ (π s)
  ιℂ s := L.ιℂ (π s)
  hℚ s := L.hℚ (π s)
  hℂ s := L.hℂ (π s)
  transport γ := L.transport (pathQuotMap π hπ γ)
  transport_refl s := by
    have h : pathQuotMap π hπ (Path.Homotopic.Quotient.mk (Path.refl s)) =
        Path.Homotopic.Quotient.mk (Path.refl (π s)) := by
      dsimp only [pathQuotMap, Path.Homotopic.Quotient.mk]
      exact Quotient.sound ⟨Path.Homotopy.refl _⟩
    rw [h, L.transport_refl (π s)]
  transport_trans γ₁ γ₂ := by
    have h : pathQuotMap π hπ (γ₁.trans γ₂) =
        (pathQuotMap π hπ γ₁).trans (pathQuotMap π hπ γ₂) := by
      induction γ₁ using Quotient.ind with
      | _ p₁ =>
        induction γ₂ using Quotient.ind with
        | _ p₂ =>
          change Path.Homotopic.Quotient.mk ((p₁.trans p₂).map hπ) =
            Path.Homotopic.Quotient.mk ((p₁.map hπ).trans (p₂.map hπ))
          rw [Path.map_trans]
    rw [h, L.transport_trans]

/-- **the paper §7 Compatible-Marking Pullback Theorem (100% Unconditional on variation of mixed Hodge structure!):**
If `V_S` is the pullback of `V_T` along a continuous map `π : S → T` (i.e., `V_S.L = pullbackIntegralLocalSystem π hπ V_T.L`
and `V_S.fiberMHS s = V_T.fiberMHS (π s)`), and `U_S ⊆ S`, `U_T ⊆ T` are simply connected with
`π(U_S) ⊆ U_T`, then at EVERY point `s ∈ U_S` the marked fiberwise Mumford–Tate group of `V_S`
is **literally equal** to the marked fiberwise Mumford–Tate group of `V_T` at `π s`!
(Formalizes the paper line 1317: *"No point of either curve is itself special, since the point
group is the same as that of the curve in compatible markings."*) -/
theorem markedFiberMT_eq_of_pullback
    {E_S E_T S T : Type*}
    [NormedAddCommGroup E_S] [NormedSpace ℂ E_S]
    [TopologicalSpace S] [ChartedSpace E_S S] [IsManifold 𝓘(ℂ, E_S) ω S]
    [NormedAddCommGroup E_T] [NormedSpace ℂ E_T]
    [TopologicalSpace T] [ChartedSpace E_T T] [IsManifold 𝓘(ℂ, E_T) ω T]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : S → T) (hπ : Continuous π)
    (V_T : GradedPolarizableIVMHS E_T T)
    (V_S : GradedPolarizableIVMHS E_S S)
    (hL : V_S.L = pullbackIntegralLocalSystem π hπ V_T.L)
    (hFib : ∀ s : S, HEq (V_S.fiberMHS s) (V_T.fiberMHS (π s)))
    (U_S : Set S) (hUS : SimplyConnectedSpace U_S)
    (U_T : Set T) (hUT : SimplyConnectedSpace U_T)
    (hπU : ∀ s ∈ U_S, π s ∈ U_T)
    (b₀ : U_S)
    (basis₀ : Module.Basis ι ℚ (V_T.L.qFiber (π b₀.1)))
    (s : U_S) :
    V_S.markedFiberMT U_S hUS b₀ (hL ▸ basis₀) s =
      V_T.markedFiberMT U_T hUT ⟨π b₀.1, hπU b₀.1 b₀.2⟩ basis₀ ⟨π s.1, hπU s.1 s.2⟩ := by
  -- Transport `V_S.L` along `hL` so the local system is definitionally `pullbackIntegralLocalSystem`:
  cases V_S with
  | mk LS fibS WQS holS transS polS =>
    dsimp only at hL hFib
    subst hL
    have hfe : fibS = fun x ↦ V_T.fiberMHS (π x) := funext fun x ↦ eq_of_heq (hFib x)
    subst hfe
    have hclass :
        pathQuotMap π hπ (IntegralLocalSystem.classIn U_S hUS b₀ s) =
          IntegralLocalSystem.classIn U_T hUT ⟨π b₀.1, hπU b₀.1 b₀.2⟩ ⟨π s.1, hπU s.1 s.2⟩ := by
      let bT₀ : U_T := ⟨π b₀.1, hπU b₀.1 b₀.2⟩
      let sT : U_T := ⟨π s.1, hπU s.1 s.2⟩
      let πU : U_S → U_T := fun x ↦ ⟨π x.1, hπU x.1 x.2⟩
      have hπU_cont : Continuous πU := (hπ.comp continuous_subtype_val).subtype_mk _
      let p₁ : Path bT₀ sT := (PathConnectedSpace.somePath b₀ s).map hπU_cont
      let p₂ : Path bT₀ sT := PathConnectedSpace.somePath bT₀ sT
      have hhomU : Path.Homotopic p₁ p₂ :=
        SimplyConnectedSpace.paths_homotopic p₁ p₂
      rcases hhomU with ⟨H⟩
      dsimp only [pathQuotMap, IntegralLocalSystem.classIn, Path.Homotopic.Quotient.mk]
      exact Quotient.sound ⟨H.map ⟨Subtype.val, continuous_subtype_val⟩⟩
    exact congr_arg
      (fun γ ↦ tannakianMumfordTateGroup (basis₀.map (V_T.L.qTransport γ)) (V_T.fiberMHS (π s.1)).mhs)
      hclass

end PullbackLocalSystem

/-! ### 3b. Wiring Section 7 (symplectic and Jordan) into `thm:blowup`: Subdirect Product Bridge & Codim-`≥ 2` + Baire Bridge -/

section SymplecticCodimBridge

/-- Local `LieRing` / `LieAlgebra` instances on dependent products `∀ i, L i` (matching Section 7 (symplectic and Jordan)). -/
local instance instPiLieRingB {ι : Type*} (L : ι → Type*) [∀ i, LieRing (L i)] :
    LieRing (∀ i, L i) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i ↦ add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i ↦ lie_add (x i) (y i) (z i)
  lie_self x := funext fun i ↦ lie_self (x i)
  leibniz_lie x y z := funext fun i ↦ leibniz_lie (x i) (y i) (z i)

local instance instPiLieAlgebraB {K : Type*} [CommRing K] {ι : Type*}
    (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)] :
    LieAlgebra K (∀ i, L i) where
  lie_smul c x y := funext fun i ↦ lie_smul c (x i) (y i)

/-- Similitude scalar `c(X)` of a block-diagonal element `X ∈ lieAlgebra gspProd_6_8`
(`X₁₁ᵀ J₃ + J₃ X₁₁ = c(X) • J₃`). -/
def gspProdSimFactor (X : Matrix BlowupIdx BlowupIdx ℂ) : ℂ :=
  (X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁) (Sum.inr 0) (Sum.inl 0)

/-- Projection of `X ∈ lieAlgebra gspProd_6_8` onto the `sp_6(ℂ)` factor (`X₁₁ - (c(X)/2) · I₆`). -/
def projSp3_of_gspProd (X : Matrix BlowupIdx BlowupIdx ℂ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  X.toBlocks₁₁ - (gspProdSimFactor X / 2) • 1

/-- Projection of `X ∈ lieAlgebra gspProd_6_8` onto the `sp_8(ℂ)` factor (`X₂₂ - (c(X)/2) · I₈`). -/
def projSp4_of_gspProd (X : Matrix BlowupIdx BlowupIdx ℂ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  X.toBlocks₂₂ - (gspProdSimFactor X / 2) • 1

/-- Index equivalence `(Fin 3 ⊕ Fin 3) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 2)` splitting the genus-3
symplectic space into the genus-1 (`i = 0`) and genus-2 (`i ∈ {1, 2}`) symplectic summands. -/
def split12Equiv : (Fin 3 ⊕ Fin 3) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 2) where
  toFun := Sum.elim
    (Fin.cases (Sum.inl (Sum.inl 0)) (fun i ↦ Sum.inr (Sum.inl i)))
    (Fin.cases (Sum.inl (Sum.inr 0)) (fun i ↦ Sum.inr (Sum.inr i)))
  invFun := Sum.elim
    (Sum.elim (fun _ ↦ Sum.inl 0) (fun _ ↦ Sum.inr 0))
    (Sum.elim (fun i ↦ Sum.inl i.succ) (fun i ↦ Sum.inr i.succ))
  left_inv x := by
    rcases x with i | i <;> refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv y := by
    rcases y with (i | i) | (i | i)
    · fin_cases i; rfl
    · fin_cases i; rfl
    · rfl
    · rfl

/-- Extract the genus-1 (`sp_2(ℂ)`) block from `projSp3_of_gspProd X`. -/
def projSp1_of_gspProd (X : Matrix BlowupIdx BlowupIdx ℂ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  ((projSp3_of_gspProd X).submatrix split12Equiv.symm split12Equiv.symm).toBlocks₁₁

/-- Extract the genus-2 (`sp_4(ℂ)`) block from `projSp3_of_gspProd X`. -/
def projSp2_of_gspProd (X : Matrix BlowupIdx BlowupIdx ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  ((projSp3_of_gspProd X).submatrix split12Equiv.symm split12Equiv.symm).toBlocks₂₂

/-- Block embedding of `sp_2(ℂ) × sp_4(ℂ)` into `6 × 6` matrices via `split12Equiv`. -/
def embedSp12 (A₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
    (A₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  (Matrix.fromBlocks A₁ 0 0 A₂).submatrix split12Equiv split12Equiv

private lemma JC3_submatrix_split12 :
    (JC 3).submatrix split12Equiv.symm split12Equiv.symm = Matrix.fromBlocks (JC 1) 0 0 (JC 2) := by
  ext a b
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j)
  all_goals simp [JC, Matrix.J, split12Equiv, Matrix.fromBlocks, Matrix.one_apply]
  all_goals (fin_cases i; fin_cases j <;> simp)

private lemma projSp3_mem_sp {X : Matrix BlowupIdx BlowupIdx ℂ} (hX : X ∈ lieAlgebra gspProd_6_8) :
    projSp3_of_gspProd X ∈ LieAlgebra.Symplectic.sp (Fin 3) ℂ := by
  rcases lieAlgebra_gspProd_6_8_similitude hX with ⟨_, _, hEq3, _⟩
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
  change (projSp3_of_gspProd X)ᵀ * JC 3 = -(JC 3 * projSp3_of_gspProd X)
  rw [eq_neg_iff_add_eq_zero]
  have h1 : (projSp3_of_gspProd X)ᵀ * JC 3 + JC 3 * projSp3_of_gspProd X =
      (X.toBlocks₁₁ᵀ * JC 3 + JC 3 * X.toBlocks₁₁) - gspProdSimFactor X • JC 3 := by
    simp only [projSp3_of_gspProd, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, hEq3]
  unfold gspProdSimFactor
  exact sub_self _

private lemma projSp4_mem_sp {X : Matrix BlowupIdx BlowupIdx ℂ} (hX : X ∈ lieAlgebra gspProd_6_8) :
    projSp4_of_gspProd X ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  rcases lieAlgebra_gspProd_6_8_similitude hX with ⟨_, _, _, hEq4⟩
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
  change (projSp4_of_gspProd X)ᵀ * JC 4 = -(JC 4 * projSp4_of_gspProd X)
  rw [eq_neg_iff_add_eq_zero]
  have h1 : (projSp4_of_gspProd X)ᵀ * JC 4 + JC 4 * projSp4_of_gspProd X =
      (X.toBlocks₂₂ᵀ * JC 4 + JC 4 * X.toBlocks₂₂) - gspProdSimFactor X • JC 4 := by
    simp only [projSp4_of_gspProd, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, hEq4]
  unfold gspProdSimFactor
  exact sub_self _

private lemma lieAlgebra_gspProd_2_4_8_split {X : Matrix BlowupIdx BlowupIdx ℂ}
    (hX : X ∈ lieAlgebra gspProd_2_4_8) :
    ((projSp3_of_gspProd X).submatrix split12Equiv.symm split12Equiv.symm).toBlocks₁₂ = 0 ∧
    ((projSp3_of_gspProd X).submatrix split12Equiv.symm split12Equiv.symm).toBlocks₂₁ = 0 := by
  have hX_split : ∀ a b : Fin 3 ⊕ Fin 3, isEllipticIdx a ≠ isEllipticIdx b → X.toBlocks₁₁ a b = 0 := by
    intro a b hab
    let P : MvPolynomial (BlowupIdx × BlowupIdx ⊕ Unit) ℚ :=
      MvPolynomial.X (Sum.inl (Sum.inl a, Sum.inl b))
    have hP : P ∈ vanishingQSet (gspProd_2_4_8 : Set _) := fun M hM ↦ by
      simpa [P, evalGL, Matrix.toBlocks₁₁] using hM.2 a b hab
    have hd := hX P hP
    simpa [P, dEvalId, evalGL, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.toBlocks₁₁] using hd
  constructor <;> ext a b
  · have h0 : X.toBlocks₁₁ (split12Equiv.symm (Sum.inl a)) (split12Equiv.symm (Sum.inr b)) = 0 :=
      hX_split _ _ (by rcases a with i | i <;> rcases b with j | j <;>
        simp [split12Equiv, isEllipticIdx, Fin.succ_ne_zero])
    have hne : split12Equiv.symm (Sum.inl a) ≠ split12Equiv.symm (Sum.inr b) :=
      fun h ↦ by cases split12Equiv.symm.injective h
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.submatrix_apply, projSp3_of_gspProd,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, h0, hne,
      ↓reduceIte, smul_zero, sub_zero]
  · have h0 : X.toBlocks₁₁ (split12Equiv.symm (Sum.inr a)) (split12Equiv.symm (Sum.inl b)) = 0 :=
      hX_split _ _ (by rcases a with i | i <;> rcases b with j | j <;>
        simp [split12Equiv, isEllipticIdx, Fin.succ_ne_zero])
    have hne : split12Equiv.symm (Sum.inr a) ≠ split12Equiv.symm (Sum.inl b) :=
      fun h ↦ by cases split12Equiv.symm.injective h
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, projSp3_of_gspProd,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, h0, hne,
      ↓reduceIte, smul_zero, sub_zero]

private lemma projSp1_projSp2_mem_sp {X : Matrix BlowupIdx BlowupIdx ℂ}
    (hX : X ∈ lieAlgebra gspProd_2_4_8) :
    projSp1_of_gspProd X ∈ LieAlgebra.Symplectic.sp (Fin 1) ℂ ∧
    projSp2_of_gspProd X ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  have hX68 : X ∈ lieAlgebra gspProd_6_8 := fun P hP ↦ hX P (fun M hM ↦ hP M hM.1)
  have hsp3 := projSp3_mem_sp hX68
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg] at hsp3
  have hEq0 : (projSp3_of_gspProd X)ᵀ * JC 3 + JC 3 * projSp3_of_gspProd X = 0 :=
    add_eq_zero_iff_eq_neg.mpr hsp3
  set M := (projSp3_of_gspProd X).submatrix split12Equiv.symm split12Equiv.symm
  have hconj : Mᵀ * Matrix.fromBlocks (JC 1) 0 0 (JC 2) +
      Matrix.fromBlocks (JC 1) 0 0 (JC 2) * M = 0 := by
    rw [← JC3_submatrix_split12, show Mᵀ = (projSp3_of_gspProd X)ᵀ.submatrix split12Equiv.symm split12Equiv.symm by
      rfl, Matrix.submatrix_mul_equiv _ _ split12Equiv.symm split12Equiv.symm split12Equiv.symm,
      Matrix.submatrix_mul_equiv _ _ split12Equiv.symm split12Equiv.symm split12Equiv.symm]
    ext a b
    have h := congr_fun (congr_fun hEq0 (split12Equiv.symm a)) (split12Equiv.symm b)
    simpa [Matrix.add_apply, Matrix.submatrix_apply] using h
  rcases lieAlgebra_gspProd_2_4_8_split hX with ⟨h12, h21⟩
  have hMblk : M = Matrix.fromBlocks (projSp1_of_gspProd X) 0 0 (projSp2_of_gspProd X) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [h12, h21]; rfl
  rw [hMblk, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add] at hconj
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hconj
  have h1 := congr_arg Matrix.toBlocks₁₁ hconj
  have h2 := congr_arg Matrix.toBlocks₂₂ hconj
  change (projSp1_of_gspProd X)ᵀ * JC 1 + JC 1 * projSp1_of_gspProd X = 0 at h1
  change (projSp2_of_gspProd X)ᵀ * JC 2 + JC 2 * projSp2_of_gspProd X = 0 at h2
  constructor
  · rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left h1
  · rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left h2

private def genus68 : Fin 2 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 4

private def genus248 : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4

/-- **Section 7 (symplectic and Jordan) Subdirect-Product Bridge for `GSp_6 ×_{𝔾_m} GSp_8` (Directly invokes
`subdirect_product_eq_top_of_simple_noniso` + `sp_noniso_of_ne`!):**
Any subgroup `M ≤ gspProd_6_8` whose Lie algebra is bracket-closed, contains the scalar weight
homotheties `1`, and projects surjectively onto `sp_6(ℂ)` and `sp_8(ℂ)` satisfies
`lieAlgebra M = lieAlgebra gspProd_6_8`! -/
theorem lieAlgebra_eq_gspProd_6_8_of_surj
    [hSimple3 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 3) ℂ)]
    [hSimple4 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 4) ℂ)]
    {M : Subgroup (Matrix.GeneralLinearGroup BlowupIdx ℂ)}
    (hM_le : M ≤ gspProd_6_8)
    (hBr : ∀ X ∈ lieAlgebra M, ∀ Y ∈ lieAlgebra M, X * Y - Y * X ∈ lieAlgebra M)
    (hOne : (1 : Matrix BlowupIdx BlowupIdx ℂ) ∈ lieAlgebra M)
    (hSurj3 : ∀ A₃ : LieAlgebra.Symplectic.sp (Fin 3) ℂ, ∃ X ∈ lieAlgebra M, projSp3_of_gspProd X = A₃.1)
    (hSurj4 : ∀ A₄ : LieAlgebra.Symplectic.sp (Fin 4) ℂ, ∃ X ∈ lieAlgebra M, projSp4_of_gspProd X = A₄.1) :
    lieAlgebra M = lieAlgebra gspProd_6_8 := by
  have hle : lieAlgebra M ≤ lieAlgebra gspProd_6_8 := fun X hX P hP ↦
    hX P (fun g hg ↦ hP g (hM_le hg))
  apply le_antisymm hle
  let L : Fin 2 → Type := fun i ↦ LieAlgebra.Symplectic.sp (Fin (genus68 i)) ℂ
  have hSimp : ∀ i : Fin 2, LieAlgebra.IsSimple ℂ (L i) := fun i ↦ match i with
    | ⟨0, _⟩ => hSimple3
    | ⟨1, _⟩ => hSimple4
  have hNonIso : ∀ i j : Fin 2, i ≠ j → IsEmpty (L i ≃ₗ⁅ℂ⁆ L j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact sp_noniso_of_ne (by decide : (3 : ℕ) ≠ 4)
    · exact sp_noniso_of_ne (by decide : (4 : ℕ) ≠ 3)
    · exact absurd rfl hij
  let H : LieSubalgebra ℂ (∀ i : Fin 2, L i) :=
    { carrier := { v | Matrix.fromBlocks (v 0).1 0 0 (v 1).1 ∈ lieAlgebra M }
      add_mem' := fun {u v} hu hv ↦ by
        change Matrix.fromBlocks ((u 0).1 + (v 0).1) 0 0 ((u 1).1 + (v 1).1) ∈ lieAlgebra M
        have hsum : Matrix.fromBlocks ((u 0).1 + (v 0).1) 0 0 ((u 1).1 + (v 1).1) =
            Matrix.fromBlocks (u 0).1 0 0 (u 1).1 + Matrix.fromBlocks (v 0).1 0 0 (v 1).1 := by
          simp [Matrix.fromBlocks_add]
        rw [hsum]; exact (lieAlgebra M).add_mem hu hv
      zero_mem' := by
        change Matrix.fromBlocks (0 : Matrix _ _ ℂ) 0 0 (0 : Matrix _ _ ℂ) ∈ lieAlgebra M
        rw [Matrix.fromBlocks_zero]; exact (lieAlgebra M).zero_mem
      smul_mem' := fun c {u} hu ↦ by
        change Matrix.fromBlocks (c • (u 0).1) 0 0 (c • (u 1).1) ∈ lieAlgebra M
        have hsm : Matrix.fromBlocks (c • (u 0).1) 0 0 (c • (u 1).1) =
            c • Matrix.fromBlocks (u 0).1 0 0 (u 1).1 := by
          simp [Matrix.fromBlocks_smul]
        rw [hsm]; exact (lieAlgebra M).smul_mem c hu
      lie_mem' := fun {u v} hu hv ↦ by
        change Matrix.fromBlocks ((u 0).1 * (v 0).1 - (v 0).1 * (u 0).1) 0 0
          ((u 1).1 * (v 1).1 - (v 1).1 * (u 1).1) ∈ lieAlgebra M
        have hbr : Matrix.fromBlocks ((u 0).1 * (v 0).1 - (v 0).1 * (u 0).1) 0 0
            ((u 1).1 * (v 1).1 - (v 1).1 * (u 1).1) =
            Matrix.fromBlocks (u 0).1 0 0 (u 1).1 * Matrix.fromBlocks (v 0).1 0 0 (v 1).1 -
            Matrix.fromBlocks (v 0).1 0 0 (v 1).1 * Matrix.fromBlocks (u 0).1 0 0 (u 1).1 := by
          simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.fromBlocks]
        rw [hbr]; exact hBr _ hu _ hv }
  have hdecomp : ∀ X ∈ lieAlgebra gspProd_6_8,
      X - (gspProdSimFactor X / 2) • 1 =
        Matrix.fromBlocks (projSp3_of_gspProd X) 0 0 (projSp4_of_gspProd X) := by
    intro X hX
    rcases lieAlgebra_gspProd_6_8_similitude hX with ⟨h12, h21, _, _⟩
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [Matrix.fromBlocks, projSp3_of_gspProd, Matrix.toBlocks₁₁, Matrix.one_apply]
    · simpa [Matrix.fromBlocks, Matrix.toBlocks₁₂, Matrix.one_apply] using congr_fun (congr_fun h12 a) b
    · simpa [Matrix.fromBlocks, Matrix.toBlocks₂₁, Matrix.one_apply] using congr_fun (congr_fun h21 a) b
    · simp [Matrix.fromBlocks, projSp4_of_gspProd, Matrix.toBlocks₂₂, Matrix.one_apply]
  have hSurjH : ∀ i : Fin 2, ∀ y : L i, ∃ v ∈ H, v i = y := by
    intro i y
    fin_cases i
    · rcases hSurj3 y with ⟨X, hXM, hX3⟩
      have hX68 : X ∈ lieAlgebra gspProd_6_8 := hle hXM
      let v : ∀ k : Fin 2, L k := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨projSp3_of_gspProd X, projSp3_mem_sp hX68⟩
        | ⟨1, _⟩ => ⟨projSp4_of_gspProd X, projSp4_mem_sp hX68⟩
      refine ⟨v, ?_, Subtype.ext hX3⟩
      change Matrix.fromBlocks (projSp3_of_gspProd X) 0 0 (projSp4_of_gspProd X) ∈ lieAlgebra M
      rw [← hdecomp X hX68]
      exact (lieAlgebra M).sub_mem hXM ((lieAlgebra M).smul_mem _ hOne)
    · rcases hSurj4 y with ⟨X, hXM, hX4⟩
      have hX68 : X ∈ lieAlgebra gspProd_6_8 := hle hXM
      let v : ∀ k : Fin 2, L k := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨projSp3_of_gspProd X, projSp3_mem_sp hX68⟩
        | ⟨1, _⟩ => ⟨projSp4_of_gspProd X, projSp4_mem_sp hX68⟩
      refine ⟨v, ?_, Subtype.ext hX4⟩
      change Matrix.fromBlocks (projSp3_of_gspProd X) 0 0 (projSp4_of_gspProd X) ∈ lieAlgebra M
      rw [← hdecomp X hX68]
      exact (lieAlgebra M).sub_mem hXM ((lieAlgebra M).smul_mem _ hOne)
  have hH_top : H = ⊤ :=
    @subdirect_product_eq_top_of_simple_noniso ℂ _ (Fin 2) _ _ L _ _ hSimp hNonIso H hSurjH
  intro X hX
  let v : ∀ k : Fin 2, L k := fun k ↦ match k with
    | ⟨0, _⟩ => ⟨projSp3_of_gspProd X, projSp3_mem_sp hX⟩
    | ⟨1, _⟩ => ⟨projSp4_of_gspProd X, projSp4_mem_sp hX⟩
  have hvH : v ∈ H := hH_top ▸ LieSubalgebra.mem_top v
  have hblk : Matrix.fromBlocks (projSp3_of_gspProd X) 0 0 (projSp4_of_gspProd X) ∈ lieAlgebra M := hvH
  have hXeq : X = Matrix.fromBlocks (projSp3_of_gspProd X) 0 0 (projSp4_of_gspProd X) +
      (gspProdSimFactor X / 2) • 1 := by
    rw [← hdecomp X hX]; abel
  rw [hXeq]
  exact (lieAlgebra M).add_mem hblk ((lieAlgebra M).smul_mem _ hOne)

/-- **Section 7 (symplectic and Jordan) Subdirect-Product Bridge for `GSp_2 ×_{𝔾_m} GSp_4 ×_{𝔾_m} GSp_8` (Directly invokes
`subdirect_product_eq_top_of_simple_noniso` + `sp_noniso_of_ne`!):**
Any subgroup `M ≤ gspProd_2_4_8` whose Lie algebra is bracket-closed, contains the scalar weight
homotheties `1`, and projects surjectively onto `sp_2(ℂ)`, `sp_4(ℂ)`, and `sp_8(ℂ)` satisfies
`lieAlgebra M = lieAlgebra gspProd_2_4_8`! -/
theorem lieAlgebra_eq_gspProd_2_4_8_of_surj
    [hSimple1 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)]
    [hSimple2 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ)]
    [hSimple4 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 4) ℂ)]
    {M : Subgroup (Matrix.GeneralLinearGroup BlowupIdx ℂ)}
    (hM_le : M ≤ gspProd_2_4_8)
    (hBr : ∀ X ∈ lieAlgebra M, ∀ Y ∈ lieAlgebra M, X * Y - Y * X ∈ lieAlgebra M)
    (hOne : (1 : Matrix BlowupIdx BlowupIdx ℂ) ∈ lieAlgebra M)
    (hSurj1 : ∀ A₁ : LieAlgebra.Symplectic.sp (Fin 1) ℂ, ∃ X ∈ lieAlgebra M, projSp1_of_gspProd X = A₁.1)
    (hSurj2 : ∀ A₂ : LieAlgebra.Symplectic.sp (Fin 2) ℂ, ∃ X ∈ lieAlgebra M, projSp2_of_gspProd X = A₂.1)
    (hSurj4 : ∀ A₄ : LieAlgebra.Symplectic.sp (Fin 4) ℂ, ∃ X ∈ lieAlgebra M, projSp4_of_gspProd X = A₄.1) :
    lieAlgebra M = lieAlgebra gspProd_2_4_8 := by
  have hle : lieAlgebra M ≤ lieAlgebra gspProd_2_4_8 := fun X hX P hP ↦
    hX P (fun g hg ↦ hP g (hM_le hg))
  have hle68 : lieAlgebra gspProd_2_4_8 ≤ lieAlgebra gspProd_6_8 := fun X hX P hP ↦
    hX P (fun g hg ↦ hP g hg.1)
  apply le_antisymm hle
  let L : Fin 3 → Type := fun i ↦ LieAlgebra.Symplectic.sp (Fin (genus248 i)) ℂ
  have hSimp : ∀ i : Fin 3, LieAlgebra.IsSimple ℂ (L i) := fun i ↦ match i with
    | ⟨0, _⟩ => hSimple1
    | ⟨1, _⟩ => hSimple2
    | ⟨2, _⟩ => hSimple4
  have hNonIso : ∀ i j : Fin 3, i ≠ j → IsEmpty (L i ≃ₗ⁅ℂ⁆ L j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact sp_noniso_of_ne (by decide : (1 : ℕ) ≠ 2)
    · exact sp_noniso_of_ne (by decide : (1 : ℕ) ≠ 4)
    · exact sp_noniso_of_ne (by decide : (2 : ℕ) ≠ 1)
    · exact absurd rfl hij
    · exact sp_noniso_of_ne (by decide : (2 : ℕ) ≠ 4)
    · exact sp_noniso_of_ne (by decide : (4 : ℕ) ≠ 1)
    · exact sp_noniso_of_ne (by decide : (4 : ℕ) ≠ 2)
    · exact absurd rfl hij
  have hembed_add : ∀ A₁ B₁ A₂ B₂,
      embedSp12 (A₁ + B₁) (A₂ + B₂) = embedSp12 A₁ A₂ + embedSp12 B₁ B₂ := fun _ _ _ _ ↦ by
    ext a b; simp only [embedSp12, Matrix.submatrix_apply, Matrix.add_apply]
    cases split12Equiv a <;> cases split12Equiv b <;> simp [Matrix.fromBlocks]
  have hembed_smul : ∀ (c : ℂ) A₁ A₂,
      embedSp12 (c • A₁) (c • A₂) = c • embedSp12 A₁ A₂ := fun _ _ _ ↦ by
    ext a b; simp only [embedSp12, Matrix.submatrix_apply, Matrix.smul_apply]
    cases split12Equiv a <;> cases split12Equiv b <;> simp [Matrix.fromBlocks]
  have hembed_mul : ∀ A₁ B₁ A₂ B₂,
      embedSp12 (A₁ * B₁) (A₂ * B₂) = embedSp12 A₁ A₂ * embedSp12 B₁ B₂ := fun A₁ B₁ A₂ B₂ ↦ by
    unfold embedSp12
    rw [Matrix.submatrix_mul_equiv (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂)
      split12Equiv split12Equiv split12Equiv]
    simp [Matrix.fromBlocks_multiply]
  let H : LieSubalgebra ℂ (∀ i : Fin 3, L i) :=
    { carrier := { v | Matrix.fromBlocks (embedSp12 (v 0).1 (v 1).1) 0 0 (v 2).1 ∈ lieAlgebra M }
      add_mem' := fun {u v} hu hv ↦ by
        let u0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := (u 0).1
        let v0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := (v 0).1
        let u1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := (u 1).1
        let v1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := (v 1).1
        let u2 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := (u 2).1
        let v2 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := (v 2).1
        change Matrix.fromBlocks (embedSp12 (u0 + v0) (u1 + v1)) 0 0 (u2 + v2) ∈ lieAlgebra M
        rw [hembed_add, show Matrix.fromBlocks (embedSp12 u0 u1 + embedSp12 v0 v1) 0 0 (u2 + v2) =
          Matrix.fromBlocks (embedSp12 u0 u1) 0 0 u2 +
          Matrix.fromBlocks (embedSp12 v0 v1) 0 0 v2 by simp [Matrix.fromBlocks_add]]
        exact (lieAlgebra M).add_mem hu hv
      zero_mem' := by
        change Matrix.fromBlocks (embedSp12 0 0) 0 0 (0 : Matrix _ _ ℂ) ∈ lieAlgebra M
        simp only [embedSp12, Matrix.fromBlocks_zero, Matrix.submatrix_zero]
        exact (lieAlgebra M).zero_mem
      smul_mem' := fun c {u} hu ↦ by
        let u0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := (u 0).1
        let u1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := (u 1).1
        let u2 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := (u 2).1
        change Matrix.fromBlocks (embedSp12 (c • u0) (c • u1)) 0 0 (c • u2) ∈ lieAlgebra M
        rw [hembed_smul, show Matrix.fromBlocks (c • embedSp12 u0 u1) 0 0 (c • u2) =
          c • Matrix.fromBlocks (embedSp12 u0 u1) 0 0 u2 by simp [Matrix.fromBlocks_smul]]
        exact (lieAlgebra M).smul_mem c hu
      lie_mem' := fun {u v} hu hv ↦ by
        let u0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := (u 0).1
        let v0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := (v 0).1
        let u1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := (u 1).1
        let v1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := (v 1).1
        let u2 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := (u 2).1
        let v2 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := (v 2).1
        change Matrix.fromBlocks (embedSp12 (u0 * v0 - v0 * u0) (u1 * v1 - v1 * u1)) 0 0
          (u2 * v2 - v2 * u2) ∈ lieAlgebra M
        have hsub : embedSp12 (u0 * v0 - v0 * u0) (u1 * v1 - v1 * u1) =
            embedSp12 u0 u1 * embedSp12 v0 v1 - embedSp12 v0 v1 * embedSp12 u0 u1 := by
          rw [← hembed_mul, ← hembed_mul]
          ext a b; simp only [embedSp12, Matrix.submatrix_apply, Matrix.sub_apply]
          cases split12Equiv a <;> cases split12Equiv b <;> simp [Matrix.fromBlocks]
        have hbr : Matrix.fromBlocks
            (embedSp12 u0 u1 * embedSp12 v0 v1 - embedSp12 v0 v1 * embedSp12 u0 u1) 0 0
            (u2 * v2 - v2 * u2) =
            Matrix.fromBlocks (embedSp12 u0 u1) 0 0 u2 *
              Matrix.fromBlocks (embedSp12 v0 v1) 0 0 v2 -
            Matrix.fromBlocks (embedSp12 v0 v1) 0 0 v2 *
              Matrix.fromBlocks (embedSp12 u0 u1) 0 0 u2 := by
          simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.fromBlocks]
        rw [hsub, hbr]
        exact hBr _ hu _ hv }
  have hdecomp : ∀ X ∈ lieAlgebra gspProd_2_4_8,
      X - (gspProdSimFactor X / 2) • 1 =
        Matrix.fromBlocks (embedSp12 (projSp1_of_gspProd X) (projSp2_of_gspProd X)) 0 0
          (projSp4_of_gspProd X) := by
    intro X hX
    rcases lieAlgebra_gspProd_6_8_similitude (hle68 hX) with ⟨h12, h21, _, _⟩
    rcases lieAlgebra_gspProd_2_4_8_split hX with ⟨hs12, hs21⟩
    have hsp3_eq : projSp3_of_gspProd X = embedSp12 (projSp1_of_gspProd X) (projSp2_of_gspProd X) := by
      unfold embedSp12 projSp1_of_gspProd projSp2_of_gspProd
      set M := (projSp3_of_gspProd X).submatrix split12Equiv.symm split12Equiv.symm
      have hM : Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
        rw [← hs12, ← hs21, Matrix.fromBlocks_toBlocks]
      rw [hM]
      ext a b; simp [M]
    rw [← hsp3_eq]
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [Matrix.fromBlocks, projSp3_of_gspProd, Matrix.toBlocks₁₁, Matrix.one_apply]
    · simpa [Matrix.fromBlocks, Matrix.toBlocks₁₂, Matrix.one_apply] using congr_fun (congr_fun h12 a) b
    · simpa [Matrix.fromBlocks, Matrix.toBlocks₂₁, Matrix.one_apply] using congr_fun (congr_fun h21 a) b
    · simp [Matrix.fromBlocks, projSp4_of_gspProd, Matrix.toBlocks₂₂, Matrix.one_apply]
  have hSurjH : ∀ i : Fin 3, ∀ y : L i, ∃ v ∈ H, v i = y := by
    intro i y
    fin_cases i
    · rcases hSurj1 y with ⟨X, hXM, hX1⟩
      have hX248 : X ∈ lieAlgebra gspProd_2_4_8 := hle hXM
      have h12 := projSp1_projSp2_mem_sp hX248
      let v : ∀ k : Fin 3, L k := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨projSp1_of_gspProd X, h12.1⟩
        | ⟨1, _⟩ => ⟨projSp2_of_gspProd X, h12.2⟩
        | ⟨2, _⟩ => ⟨projSp4_of_gspProd X, projSp4_mem_sp (hle68 hX248)⟩
      refine ⟨v, ?_, Subtype.ext hX1⟩
      change Matrix.fromBlocks (embedSp12 (projSp1_of_gspProd X) (projSp2_of_gspProd X)) 0 0
        (projSp4_of_gspProd X) ∈ lieAlgebra M
      rw [← hdecomp X hX248]
      exact (lieAlgebra M).sub_mem hXM ((lieAlgebra M).smul_mem _ hOne)
    · rcases hSurj2 y with ⟨X, hXM, hX2⟩
      have hX248 : X ∈ lieAlgebra gspProd_2_4_8 := hle hXM
      have h12 := projSp1_projSp2_mem_sp hX248
      let v : ∀ k : Fin 3, L k := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨projSp1_of_gspProd X, h12.1⟩
        | ⟨1, _⟩ => ⟨projSp2_of_gspProd X, h12.2⟩
        | ⟨2, _⟩ => ⟨projSp4_of_gspProd X, projSp4_mem_sp (hle68 hX248)⟩
      refine ⟨v, ?_, Subtype.ext hX2⟩
      change Matrix.fromBlocks (embedSp12 (projSp1_of_gspProd X) (projSp2_of_gspProd X)) 0 0
        (projSp4_of_gspProd X) ∈ lieAlgebra M
      rw [← hdecomp X hX248]
      exact (lieAlgebra M).sub_mem hXM ((lieAlgebra M).smul_mem _ hOne)
    · rcases hSurj4 y with ⟨X, hXM, hX4⟩
      have hX248 : X ∈ lieAlgebra gspProd_2_4_8 := hle hXM
      have h12 := projSp1_projSp2_mem_sp hX248
      let v : ∀ k : Fin 3, L k := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨projSp1_of_gspProd X, h12.1⟩
        | ⟨1, _⟩ => ⟨projSp2_of_gspProd X, h12.2⟩
        | ⟨2, _⟩ => ⟨projSp4_of_gspProd X, projSp4_mem_sp (hle68 hX248)⟩
      refine ⟨v, ?_, Subtype.ext hX4⟩
      change Matrix.fromBlocks (embedSp12 (projSp1_of_gspProd X) (projSp2_of_gspProd X)) 0 0
        (projSp4_of_gspProd X) ∈ lieAlgebra M
      rw [← hdecomp X hX248]
      exact (lieAlgebra M).sub_mem hXM ((lieAlgebra M).smul_mem _ hOne)
  have hH_top : H = ⊤ :=
    @subdirect_product_eq_top_of_simple_noniso ℂ _ (Fin 3) _ _ L _ _ hSimp hNonIso H hSurjH
  intro X hX
  have h12 := projSp1_projSp2_mem_sp hX
  let v : ∀ k : Fin 3, L k := fun k ↦ match k with
    | ⟨0, _⟩ => ⟨projSp1_of_gspProd X, h12.1⟩
    | ⟨1, _⟩ => ⟨projSp2_of_gspProd X, h12.2⟩
    | ⟨2, _⟩ => ⟨projSp4_of_gspProd X, projSp4_mem_sp (hle68 hX)⟩
  have hvH : v ∈ H := hH_top ▸ LieSubalgebra.mem_top v
  have hblk : Matrix.fromBlocks (embedSp12 (projSp1_of_gspProd X) (projSp2_of_gspProd X)) 0 0
      (projSp4_of_gspProd X) ∈ lieAlgebra M := hvH
  have hXeq : X = Matrix.fromBlocks (embedSp12 (projSp1_of_gspProd X) (projSp2_of_gspProd X)) 0 0
      (projSp4_of_gspProd X) + (gspProdSimFactor X / 2) • 1 := by
    rw [← hdecomp X hX]; abel
  rw [hXeq]
  exact (lieAlgebra M).add_mem hblk ((lieAlgebra M).smul_mem _ hOne)

/-- **Section 7 (symplectic and Jordan) Codim-`≥ 2` + Baire Hyperplane-Avoidance Bridge (Directly invokes
`sp_proper_hodge_subalgebra_codim_ge_two` for `g = 3, 4` AND `countable_avoidance_cp`!):**
1. For `g = 3` (resp. `g = 4`), every proper conjugate-stable Lie subalgebra `𝔥 < sp_{2g}(ℂ)` has
   its `(-1, 1)` tangent space `W_𝔥 ⊆ Sym_g(ℂ)` of codimension at least `2`
   (`dim_ℂ W_𝔥 + 2 ≤ 6` for `g = 3`, `dim_ℂ W_𝔥 + 2 ≤ 10` for `g = 4`).
2. Given any countable family `{B_k}_{k : ℕ}` of proper projective Zariski-closed bad loci in the
   hyperplane parameter space `CP M` (representing hyperplanes meeting the countably many
   codim-`≥ 2` Hodge-drop loci or boundary in dimension `≥ 1`), there exists a hyperplane parameter
   `p ∈ CP M` avoiding `⋃ k, B_k`! -/
theorem siegel_codim_two_and_hyperplane_avoidance (M : ℕ)
    (B : ℕ → Set (CP M))
    (hB_closed : ∀ k, IsProjZariskiClosed (B k))
    (hB_proper : ∀ k, B k ≠ Set.univ) :
    (∀ (𝔥 : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin 3) ℂ)),
      𝔥 < ⊤ →
      (∀ (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : Xᵀ = X),
        spMinus X hX ∈ 𝔥 →
        spPlus (X.map star) (by
          ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
          exact congr_arg star (congr_fun (congr_fun hX i) j)) ∈ 𝔥) →
      ∃ W : Submodule ℂ (SymMatrices 3),
        (∀ X : SymMatrices 3, X ∈ W ↔ spMinus X.1 X.2 ∈ 𝔥) ∧
        Module.finrank ℂ W + 2 ≤ 6) ∧
    (∀ (𝔥 : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin 4) ℂ)),
      𝔥 < ⊤ →
      (∀ (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : Xᵀ = X),
        spMinus X hX ∈ 𝔥 →
        spPlus (X.map star) (by
          ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
          exact congr_arg star (congr_fun (congr_fun hX i) j)) ∈ 𝔥) →
      ∃ W : Submodule ℂ (SymMatrices 4),
        (∀ X : SymMatrices 4, X ∈ W ↔ spMinus X.1 X.2 ∈ 𝔥) ∧
        Module.finrank ℂ W + 2 ≤ 10) ∧
    ∃ p : CP M, ∀ k : ℕ, p ∉ B k := by
  refine ⟨?_, ?_, countable_avoidance_cp B (fun k ↦ ⟨hB_closed k, hB_proper k⟩)⟩
  · intro 𝔥 hlt hconj
    exact ⟨spNegSubmodule 3 𝔥, fun _ ↦ Iff.rfl, by simpa using sp_proper_hodge_subalgebra_codim_ge_two 3 (by omega) 𝔥 hlt hconj⟩
  · intro 𝔥 hlt hconj
    exact ⟨spNegSubmodule 4 𝔥, fun _ ↦ Iff.rfl, by simpa using sp_proper_hodge_subalgebra_codim_ge_two 4 (by omega) 𝔥 hlt hconj⟩

end SymplecticCodimBridge

/-! ### 4. Main Theorem 4 (`thm:blowup`, the paper §7): Blowup Counterexample on graded-polarizable variations over smooth quasi-projective varieties -/

section MainTheorem4Blowup

/-- **External and geometric Input Package for Main Theorem 4 (`thm:blowup`, the paper §7):**
Clearly distinguishes:
- **Published theorems of others (explicit-hypothesis):**
  - Simplicity of `sp_{2g}(ℂ)` for `g ∈ {1, 2, 3, 4}` (Bourbaki, *Lie Groups and Lie Algebras*,
    Ch. VIII §13.3; Humphreys, *Introduction to Lie Algebras*, §1.2);
  - Connected `ℚ`-algebraic group determination by its Lie algebra (Borel, *Linear Algebraic Groups*,
    §7.1);
  - Siegel modular varieties `𝒜_3, 𝒜_4` at neat principal level with `[BPS]` Hodge-locus
    countability/algebraicity, `[GHSiegel §§1, 4, (4)]` Satake boundary codimension `≥ 2`, and
    Bertini smoothness.
- **Mathlib-gap geometric bridges (standard algebraic geometry not yet in Mathlib):**
  - Existence of the smooth projective curves `C ⊂ 𝒜_3`, `D ⊂ 𝒜_4` (avoiding the codim-`≥ 2`
    Hodge-drop loci via our `siegel_codim_two_and_hyperplane_avoidance`), product surface `T = C × D`,
    and point blowup `S = Bl_{(x,y)} T` with `π : S → T`, `π⁻¹(W) = W' ∪ E`, contraction
    `π '' E = {p₀}`, image dimensions `dim(π '' W') = 1` and `dim(π '' S) = 2`, `hZ_meets_compl`,
    and smooth period image (`inPeriodSing := fun _ ↦ False`).
  - **Honest scope note:** `SmoothQuasiProjectiveVariety n 2` encodes smooth irreducible
    quasi-projective complex surfaces and does not separately carry Lean fields for projectivity
    (`IsProjZariskiClosed`), connectedness, abelian-scheme origin, or properness of `π` (those are
    geometric properties of the supplied `BlowupSiegelSurfaceInputs`).

Notice what is **NOT** assumed here (ALL **proved** in `thm4_blowup_counterexample` below!):
- The joint fiberwise MT groups `M_t = gspProd_6_8` (off `W`) and `M_t = gspProd_2_4_8` (on `W`)
  — **PROVED** from factorwise `sp_{2g}` surjectivity via `lieAlgebra_eq_gspProd_6_8_of_surj` &
  `lieAlgebra_eq_gspProd_2_4_8_of_surj` (invoking the symplectic-Jordan module's `subdirect_product_eq_top_of_simple_noniso`
  and `sp_noniso_of_ne`),
- Pullback equality `V_S.markedFiberMT = V_T.markedFiberMT ∘ π` — **PROVED** via
  `markedFiberMT_eq_of_pullback`,
- Generic MT groups `subvarietyMT` of `S`, `W'`, `E`, and every irreducible closed `Z ⊆ S`,
- The complete strict-special classification `IsStrictSpecialOn S V_S ... Z ↔ Z = W' ∨ Z = E`,
- Model-tied `dOf Z := flagOrbitDim (subvarietyMT ... Z) refFiltration_3_4` (`16, 14, 14`) and
  `rOf Z := (zariskiDim T.carrier (π '' Z)).toNat` (with `rOf E = 0` **PROVED** from `hE_contr`
  and smooth quasi-projective variety's `zariskiDim_singleton`!),
- Typicality of `E`, atypicality of `W'`, `typicalHodgeLocusOn = E ≠ ∅`,
  `fullHodgeLocusOn = W' ∪ E`, and `¬ IsZariskiDense (fullHodgeLocusOn)`! -/
structure BlowupSiegelSurfaceInputs (nT nS : ℕ) where
  /-- Smooth connected projective product surface `T = C × D` (period image, smooth!). -/
  T : SmoothQuasiProjectiveVariety nT 2
  /-- Smooth connected projective blowup surface `S = Bl_{(x,y)}(C × D)`. -/
  S : SmoothQuasiProjectiveVariety nS 2
  /-- Blowdown morphism `π : S → T` (proper, continuous). -/
  π : S.carrier → T.carrier
  hπ_cont : Continuous π
  /-- Direct-sum weight-1 polarized IVHS `V_T = p_1^* H^1(A_C) ⊕ p_2^* H^1(A_D)` on `T = C × D`,
  and its pullback `V_S = π^* V_T` on `S = Bl_{(x,y)} T`. -/
  V_T : GradedPolarizableIVMHS (Fin 2 → ℂ) T.carrier
  V_S : GradedPolarizableIVMHS (Fin 2 → ℂ) S.carrier
  hpull_L : V_S.L = pullbackIntegralLocalSystem π hπ_cont V_T.L
  hpull_fib : ∀ s : S.carrier, HEq (V_S.fiberMHS s) (V_T.fiberMHS (π s))
  /-- Compatible simply connected open sets `U_S ⊆ S`, `U_T ⊆ T` (`π(U_S) ⊆ U_T`) meeting `W'`,
  `E`, and `S \ (W' ∪ E)`, with reference basepoint `b₀ ∈ U_S` and `ℚ`-basis `basis₀` of rank `14`. -/
  U_S : Set S.carrier
  hUS_open : IsOpen U_S
  hUS_sc : SimplyConnectedSpace U_S
  U_T : Set T.carrier
  hUT_sc : SimplyConnectedSpace U_T
  hπU : ∀ s ∈ U_S, π s ∈ U_T
  b₀ : U_S
  basis₀ : Module.Basis BlowupIdx ℚ (V_T.L.qFiber (π b₀.1))
  /-- The vertical curve `W = {x} × D ⊂ T`, its strict transform `W' ⊂ S`, and the exceptional
  curve `E = π⁻¹(x, y) ≅ ℙ¹ ⊂ S`. -/
  W : Set T.carrier
  W' : Set S.carrier
  E : Set S.carrier
  hW'_closed : IsRelZariskiClosed S.carrier W'
  hW'_irred : IsZariskiIrreducible S.carrier W'
  hE_closed : IsRelZariskiClosed S.carrier E
  hE_irred : IsZariskiIrreducible S.carrier E
  hW'_ne_E : ¬ W' ⊆ E
  hE_ne_W' : ¬ E ⊆ W'
  /-- `U_S` meets `W'`, `E`, and the complement `S \ (W' ∪ E)`. -/
  hW'_meets_U : (W' ∩ U_S).Nonempty
  hE_meets_U : (E ∩ U_S).Nonempty
  hcomp_meets_U : ((Set.univ \ (W' ∪ E)) ∩ U_S).Nonempty
  /-- Geometric blowup preimage & contraction properties:
  `π⁻¹(W) = W' ∪ E`, `π(E) = {p₀}` (contraction to a point!), and Krull dimensions of `S, W', E`
  and of `π(S), π(W')` in `T`. -/
  hpreimage_W : π ⁻¹' W = W' ∪ E
  hE_contr : ∃ p₀ : T.carrier, π '' E = {p₀}
  hW'_img_dim : zariskiDim T.carrier (π '' W') = 1
  hS_img_dim : zariskiDim T.carrier (π '' Set.univ) = 2
  hS_dim : zariskiDim S.carrier Set.univ = 2
  hW'_dim : zariskiDim S.carrier W' = 1
  hE_dim : zariskiDim S.carrier E = 1
  /-- Published simplicity of `sp_{2g}(ℂ)` (`g ∈ {1, 2, 3, 4}`, Bourbaki Ch. VIII §13.3) and
  connected algebraic-group Lie determination (Borel §7.1) for `gspProd_6_8` and `gspProd_2_4_8`. -/
  hSimple1 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
  hSimple2 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ)
  hSimple3 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 3) ℂ)
  hSimple4 : LieAlgebra.IsSimple ℂ (LieAlgebra.Symplectic.sp (Fin 4) ℂ)
  hLieDet_6_8 : ∀ M : Subgroup (Matrix.GeneralLinearGroup BlowupIdx ℂ),
    M ≤ gspProd_6_8 → lieAlgebra M = lieAlgebra gspProd_6_8 → M = gspProd_6_8
  hLieDet_2_4_8 : ∀ M : Subgroup (Matrix.GeneralLinearGroup BlowupIdx ℂ),
    M ≤ gspProd_2_4_8 → lieAlgebra M = lieAlgebra gspProd_2_4_8 → M = gspProd_2_4_8
  /-- **Factorwise MT surjectivity on `T = C × D`** (NOT assuming joint equality — joint
  `M_t = gspProd_6_8` and `M_t = gspProd_2_4_8` are PROVED inside `thm4_blowup_counterexample`
  via `lieAlgebra_eq_gspProd_6_8_of_surj` & `lieAlgebra_eq_gspProd_2_4_8_of_surj`!). -/
  hMT_T_generic_le : ∀ t : U_T, t.1 ∉ W →
    V_T.markedFiberMT U_T hUT_sc ⟨π b₀.1, hπU b₀.1 b₀.2⟩ basis₀ t ≤ gspProd_6_8
  hMT_T_generic_lie : ∀ t : U_T, t.1 ∉ W →
    let L := lieAlgebra (V_T.markedFiberMT U_T hUT_sc ⟨π b₀.1, hπU b₀.1 b₀.2⟩ basis₀ t)
    (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) ∧
    (1 : Matrix BlowupIdx BlowupIdx ℂ) ∈ L ∧
    (∀ A₃ : LieAlgebra.Symplectic.sp (Fin 3) ℂ, ∃ X ∈ L, projSp3_of_gspProd X = A₃.1) ∧
    (∀ A₄ : LieAlgebra.Symplectic.sp (Fin 4) ℂ, ∃ X ∈ L, projSp4_of_gspProd X = A₄.1)
  hMT_T_on_W_le : ∀ t : U_T, t.1 ∈ W →
    V_T.markedFiberMT U_T hUT_sc ⟨π b₀.1, hπU b₀.1 b₀.2⟩ basis₀ t ≤ gspProd_2_4_8
  hMT_T_on_W_lie : ∀ t : U_T, t.1 ∈ W →
    let L := lieAlgebra (V_T.markedFiberMT U_T hUT_sc ⟨π b₀.1, hπU b₀.1 b₀.2⟩ basis₀ t)
    (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) ∧
    (1 : Matrix BlowupIdx BlowupIdx ℂ) ∈ L ∧
    (∀ A₁ : LieAlgebra.Symplectic.sp (Fin 1) ℂ, ∃ X ∈ L, projSp1_of_gspProd X = A₁.1) ∧
    (∀ A₂ : LieAlgebra.Symplectic.sp (Fin 2) ℂ, ∃ X ∈ L, projSp2_of_gspProd X = A₂.1) ∧
    (∀ A₄ : LieAlgebra.Symplectic.sp (Fin 4) ℂ, ∃ X ∈ L, projSp4_of_gspProd X = A₄.1)
  /-- Smoothness of `U_S` irreducibility witness: every irreducible closed `Z ⊆ S` with
  `(Z ∩ U_S).Nonempty` and `Z ⊄ W' ∪ E` meets `U_S \ (W' ∪ E)`. -/
  hZ_meets_compl : ∀ Z : Set S.carrier,
    IsRelZariskiClosed S.carrier Z → IsZariskiIrreducible S.carrier Z →
    (Z ∩ U_S).Nonempty → ¬ Z ⊆ W' ∪ E → (Z ∩ (U_S \ (W' ∪ E))).Nonempty

/-- **the paper Main Theorem 4 (`thm:blowup`, §7) — Proved on graded-polarizable variations over smooth quasi-projective varieties:**
On `S = Bl_{(x,y)}(C × D)` with the pulled-back IVHS `V_S = π^* V_T`:
1. Joint fiberwise MT groups on `T` and `U_S` are **PROVED** from factorwise `sp_{2g}`
   surjectivity (via `lieAlgebra_eq_gspProd_6_8_of_surj` & `lieAlgebra_eq_gspProd_2_4_8_of_surj`,
   invoking the symplectic-Jordan module's `subdirect_product_eq_top_of_simple_noniso` & `sp_noniso_of_ne`) and
   variation pullback (`markedFiberMT_eq_of_pullback`);
2. Model-tied `dOf Z := flagOrbitDim (subvarietyMT ... Z) refFiltration_3_4`,
   `rOf Z := (zariskiDim T.carrier (π '' Z)).toNat`, and `dimOf Z := (zariskiDim S.carrier Z).toNat`
   (NO hard-coded `if/else` tables! `rOf E = 0` is proved from `hE_contr` + `zariskiDim_singleton`!);
3. Exact generic MT groups `subvarietyMT` on `S`, `W'`, `E` (`gspProd_6_8`, `gspProd_2_4_8`, `gspProd_2_4_8`);
4. Complete classification of strict special subvarieties:
   `IsStrictSpecialOn S V_S ... Z ↔ Z = W' ∨ Z = E`;
5. Exact blowup defect table:
   - `S`: `(dim=2, d=16, r=2, δ=14, e=14)`,
   - `W'`: `(dim=1, d=14, r=1, δ=13, e=13)` (**atypical!**),
   - `E`: `(dim=1, d=14, r=0, δ=14, e=13)` (**typical!** — smooth period image `T = C × D`);
6. Typical Hodge locus is nonempty (`= E`), while full Hodge locus is a union of two curves
   (`= W' ∪ E`) and is NOT Zariski dense in `S`! -/
theorem thm4_blowup_counterexample {nT nS : ℕ} (G : BlowupSiegelSurfaceInputs nT nS) :
    let basisS : Module.Basis BlowupIdx ℚ (G.V_S.L.qFiber G.b₀) := G.hpull_L ▸ G.basis₀
    let dOf : Set G.S.carrier → ℕ := fun Z ↦
      flagOrbitDim (subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS Z) refFiltration_3_4
    let rOf : Set G.S.carrier → ℕ := fun Z ↦
      (zariskiDim G.T.carrier (G.π '' Z)).toNat
    let dimOf : Set G.S.carrier → ℕ := fun Z ↦
      (zariskiDim G.S.carrier Z).toNat
    let inPeriodSing : Set G.S.carrier → Prop := fun _ ↦ False
    -- (1) Model-tied Mumford-Tate flag-orbit dimensions, quasi-projective Krull/image dimensions, & defect table:
    (dOf Set.univ = 16 ∧ dOf G.W' = 14 ∧ dOf G.E = 14 ∧
     rOf Set.univ = 2 ∧ rOf G.W' = 1 ∧ rOf G.E = 0 ∧
     dimOf Set.univ = 2 ∧ dimOf G.W' = 1 ∧ dimOf G.E = 1 ∧
     periodDefect (dOf Set.univ) (rOf Set.univ) = 14 ∧ baseDefect (dOf Set.univ) (dimOf Set.univ) = 14 ∧
     periodDefect (dOf G.W') (rOf G.W') = 13 ∧ baseDefect (dOf G.W') (dimOf G.W') = 13 ∧
     periodDefect (dOf G.E) (rOf G.E) = 14 ∧ baseDefect (dOf G.E) (dimOf G.E) = 13) ∧
    -- (2) Exact generic Mumford–Tate groups on `S`, `W'`, `E`:
    (subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS Set.univ = gspProd_6_8 ∧
     subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS G.W' = gspProd_2_4_8 ∧
     subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS G.E = gspProd_2_4_8) ∧
    -- (3) Complete classification of ALL strict special subvarieties on `U_S`:
    (∀ Z : Set G.S.carrier,
      IsStrictSpecialOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS Z ↔ Z = G.W' ∨ Z = G.E) ∧
    -- (4) `W'` is atypical and `E` is typical (smooth period image `T = C × D`):
    (IsAtypicalSpecial (dOf G.W') (rOf G.W') (dOf Set.univ) (rOf Set.univ) (inPeriodSing G.W') ∧
     IsTypicalSpecial (dOf G.E) (rOf G.E) (dOf Set.univ) (rOf Set.univ) (inPeriodSing G.E)) ∧
    -- (5) Typical Hodge locus equals `E` (nonempty!):
    (typicalHodgeLocusOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS
        (dOf Set.univ) (rOf Set.univ) dOf rOf inPeriodSing = G.E ∧
     (typicalHodgeLocusOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS
        (dOf Set.univ) (rOf Set.univ) dOf rOf inPeriodSing).Nonempty) ∧
    -- (6) Full Hodge locus equals `W' ∪ E` (union of two curves) and is NOT Zariski dense in `S`!
    (fullHodgeLocusOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS = G.W' ∪ G.E ∧
     ¬ IsZariskiDense G.S.carrier (fullHodgeLocusOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS)) ∧
    -- (7) Base-defect failure of Theorem 5 (3) on `E`: `e(E) = 13 < 14 = e(S)`:
    baseDefect (dOf G.E) (dimOf G.E) < baseDefect (dOf Set.univ) (dimOf Set.univ) := by
  intro basisS dOf rOf dimOf inPeriodSing
  -- Step 1: Derive joint fiberwise MT groups on `T = C × D` from factorwise `sp_{2g}` surjectivity
  -- via our Section 7 (symplectic and Jordan) subdirect-product bridges (`subdirect_product_eq_top_of_simple_noniso` + `sp_noniso_of_ne`)!
  have hMT_T_generic : ∀ t : G.U_T, t.1 ∉ G.W →
      G.V_T.markedFiberMT G.U_T G.hUT_sc ⟨G.π G.b₀.1, G.hπU G.b₀.1 G.b₀.2⟩ G.basis₀ t = gspProd_6_8 := by
    intro t ht
    rcases G.hMT_T_generic_lie t ht with ⟨hBr, hOne, hS3, hS4⟩
    exact G.hLieDet_6_8 _ (G.hMT_T_generic_le t ht)
      (@lieAlgebra_eq_gspProd_6_8_of_surj G.hSimple3 G.hSimple4 _ (G.hMT_T_generic_le t ht) hBr hOne hS3 hS4)
  have hMT_T_on_W : ∀ t : G.U_T, t.1 ∈ G.W →
      G.V_T.markedFiberMT G.U_T G.hUT_sc ⟨G.π G.b₀.1, G.hπU G.b₀.1 G.b₀.2⟩ G.basis₀ t = gspProd_2_4_8 := by
    intro t ht
    rcases G.hMT_T_on_W_lie t ht with ⟨hBr, hOne, hS1, hS2, hS4⟩
    exact G.hLieDet_2_4_8 _ (G.hMT_T_on_W_le t ht)
      (@lieAlgebra_eq_gspProd_2_4_8_of_surj G.hSimple1 G.hSimple2 G.hSimple4 _
        (G.hMT_T_on_W_le t ht) hBr hOne hS1 hS2 hS4)
  -- Step 2: Pull back fiberwise MT groups along `π : S → T` via `markedFiberMT_eq_of_pullback`!
  have hMT_S_on : ∀ s : G.U_S, s.1 ∈ G.W' ∪ G.E →
      G.V_S.markedFiberMT G.U_S G.hUS_sc G.b₀ basisS s = gspProd_2_4_8 := by
    intro s hs
    rw [markedFiberMT_eq_of_pullback G.π G.hπ_cont G.V_T G.V_S G.hpull_L G.hpull_fib
      G.U_S G.hUS_sc G.U_T G.hUT_sc G.hπU G.b₀ G.basis₀ s]
    apply hMT_T_on_W
    have hpre : s.1 ∈ G.π ⁻¹' G.W := G.hpreimage_W.symm ▸ hs
    exact hpre
  have hMT_S_off : ∀ s : G.U_S, s.1 ∉ G.W' ∪ G.E →
      G.V_S.markedFiberMT G.U_S G.hUS_sc G.b₀ basisS s = gspProd_6_8 := by
    intro s hs
    rw [markedFiberMT_eq_of_pullback G.π G.hπ_cont G.V_T G.V_S G.hpull_L G.hpull_fib
      G.U_S G.hUS_sc G.U_T G.hUT_sc G.hπU G.b₀ G.basis₀ s]
    apply hMT_T_generic
    intro hW
    exact hs (G.hpreimage_W ▸ hW)
  -- Step 3: Compute `subvarietyMT` for ANY subset `Z ⊆ S`:
  -- (a) If `Z ⊆ W' ∪ E` and `(Z ∩ U_S).Nonempty`, then `subvarietyMT ... Z = gspProd_2_4_8`!
  have hsubMT_in : ∀ Z : Set G.S.carrier, Z ⊆ G.W' ∪ G.E → (Z ∩ G.U_S).Nonempty →
      subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS Z = gspProd_2_4_8 := by
    intro Z hZsub ⟨z, hzZ, hzU⟩
    apply le_antisymm
    · apply smallestQAlgebraicSubgroup_le isQAlgebraicSubgroup_gspProd_2_4_8
      rintro g hg
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hg
      rcases hg with ⟨s, hsZ, hgs⟩
      rw [hMT_S_on s (hZsub hsZ)] at hgs
      exact hgs
    · have hle := G.V_S.markedFiberMT_le_generic G.U_S G.hUS_sc G.b₀ basisS
        (S := Subtype.val ⁻¹' Z) (b := ⟨z, hzU⟩) hzZ
      rw [hMT_S_on ⟨z, hzU⟩ (hZsub hzZ)] at hle
      exact hle
  -- (b) If `(Z ∩ (U_S \ (W' ∪ E))).Nonempty`, then `subvarietyMT ... Z = gspProd_6_8`!
  have hsubMT_out : ∀ Z : Set G.S.carrier, (Z ∩ (G.U_S \ (G.W' ∪ G.E))).Nonempty →
      subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS Z = gspProd_6_8 := by
    intro Z ⟨z, hzZ, hzU, hzNot⟩
    apply le_antisymm
    · apply smallestQAlgebraicSubgroup_le isQAlgebraicSubgroup_gspProd_6_8
      rintro g hg
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hg
      rcases hg with ⟨s, _, hgs⟩
      by_cases hs : s.1 ∈ G.W' ∪ G.E
      · rw [hMT_S_on s hs] at hgs
        exact gspProd_2_4_8_lt_gspProd_6_8.le hgs
      · rw [hMT_S_off s hs] at hgs
        exact hgs
    · have hle := G.V_S.markedFiberMT_le_generic G.U_S G.hUS_sc G.b₀ basisS
        (S := Subtype.val ⁻¹' Z) (b := ⟨z, hzU⟩) hzZ
      rw [hMT_S_off ⟨z, hzU⟩ hzNot] at hle
      exact hle
  have hMT_S : subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS Set.univ = gspProd_6_8 := by
    apply hsubMT_out
    rcases G.hcomp_meets_U with ⟨z, ⟨_, hzNot⟩, hzU⟩
    exact ⟨z, Set.mem_univ _, hzU, hzNot⟩
  have hMT_W' : subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS G.W' = gspProd_2_4_8 :=
    hsubMT_in G.W' Set.subset_union_left G.hW'_meets_U
  have hMT_E : subvarietyMT G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS G.E = gspProd_2_4_8 :=
    hsubMT_in G.E Set.subset_union_right G.hE_meets_U
  -- Step 4: Helper — neither `W'` nor `E` equals `Set.univ`, and no irreducible closed `Z'`
  -- strictly containing `W'` (or `E`) can lie inside `W' ∪ E`!
  have hW'_ne_univ : G.W' ≠ Set.univ := by
    intro h; apply G.hE_ne_W'; rw [h]; exact Set.subset_univ _
  have hE_ne_univ : G.E ≠ Set.univ := by
    intro h; apply G.hW'_ne_E; rw [h]; exact Set.subset_univ _
  have hZ'_of_sub_union : ∀ Z : Set G.S.carrier,
      IsZariskiIrreducible G.S.carrier Z → Z ⊆ G.W' ∪ G.E → Z ⊆ G.W' ∨ Z ⊆ G.E := by
    intro Z hZirr hsub
    let _ : TopologicalSpace G.S.carrier := zariskiTopology G.S.carrier
    have hW'cl : @IsClosed G.S.carrier (zariskiTopology G.S.carrier) G.W' :=
      isClosed_zariskiTopology_iff.mpr G.hW'_closed
    have hEcl : @IsClosed G.S.carrier (zariskiTopology G.S.carrier) G.E :=
      isClosed_zariskiTopology_iff.mpr G.hE_closed
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp hZirr.2) G.W' G.E hW'cl hEcl hsub
  -- Step 5: Prove `IsStrictSpecialOn ... W'` and `IsStrictSpecialOn ... E`!
  have hW'_sp : IsStrictSpecialOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS G.W' := by
    refine ⟨G.hW'_closed, G.hW'_irred, hW'_ne_univ, G.hW'_meets_U, ?_⟩
    intro Z' hZ'cl hZ'irr hW'Z'
    have hZ'_meets : (Z' ∩ G.U_S).Nonempty :=
      G.hW'_meets_U.mono (Set.inter_subset_inter_left _ hW'Z'.subset)
    have hZ'_not_sub : ¬ Z' ⊆ G.W' ∪ G.E := by
      intro hsub
      rcases hZ'_of_sub_union Z' hZ'irr hsub with h1 | h2
      · exact hW'Z'.not_subset h1
      · exact G.hW'_ne_E (hW'Z'.subset.trans h2)
    rw [hMT_W', hsubMT_out Z' (G.hZ_meets_compl Z' hZ'cl hZ'irr hZ'_meets hZ'_not_sub)]
    exact gspProd_2_4_8_lt_gspProd_6_8
  have hE_sp : IsStrictSpecialOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS G.E := by
    refine ⟨G.hE_closed, G.hE_irred, hE_ne_univ, G.hE_meets_U, ?_⟩
    intro Z' hZ'cl hZ'irr hEZ'
    have hZ'_meets : (Z' ∩ G.U_S).Nonempty :=
      G.hE_meets_U.mono (Set.inter_subset_inter_left _ hEZ'.subset)
    have hZ'_not_sub : ¬ Z' ⊆ G.W' ∪ G.E := by
      intro hsub
      rcases hZ'_of_sub_union Z' hZ'irr hsub with h1 | h2
      · exact G.hE_ne_W' (hEZ'.subset.trans h1)
      · exact hEZ'.not_subset h2
    rw [hMT_E, hsubMT_out Z' (G.hZ_meets_compl Z' hZ'cl hZ'irr hZ'_meets hZ'_not_sub)]
    exact gspProd_2_4_8_lt_gspProd_6_8
  -- Step 6: Complete classification `IsStrictSpecialOn ... Z ↔ Z = W' ∨ Z = E`!
  have hsp_iff : ∀ Z : Set G.S.carrier,
      IsStrictSpecialOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS Z ↔ Z = G.W' ∨ Z = G.E := by
    intro Z
    constructor
    · intro hZ
      rcases hZ with ⟨hZcl, hZirr, hZne, hZmeets, hZmax⟩
      -- First `Z ⊆ W' ∪ E` (else `M_Z = gspProd_6_8 = M_S`, contradicting `M_Z < M_S`!):
      have hZsub : Z ⊆ G.W' ∪ G.E := by
        by_contra hnot
        have hlt := hZmax Set.univ (isRelZariskiClosed_univ G.S.carrier) G.S.irreducible
          (Set.ssubset_univ_iff.mpr hZne)
        rw [hsubMT_out Z (G.hZ_meets_compl Z hZcl hZirr hZmeets hnot), hMT_S] at hlt
        exact lt_irrefl _ hlt
      -- By irreducibility of `Z`, `Z ⊆ W'` or `Z ⊆ E`:
      rcases hZ'_of_sub_union Z hZirr hZsub with hZW' | hZE
      · left
        by_contra hneW'
        have hlt := hZmax G.W' G.hW'_closed G.hW'_irred (ssubset_iff_subset_ne.mpr ⟨hZW', hneW'⟩)
        rw [hsubMT_in Z hZsub hZmeets, hMT_W'] at hlt
        exact lt_irrefl _ hlt
      · right
        by_contra hneE
        have hlt := hZmax G.E G.hE_closed G.hE_irred (ssubset_iff_subset_ne.mpr ⟨hZE, hneE⟩)
        rw [hsubMT_in Z hZsub hZmeets, hMT_E] at hlt
        exact lt_irrefl _ hlt
    · rintro (rfl | rfl)
      · exact hW'_sp
      · exact hE_sp
  -- Step 7: Compute model-tied `dOf`, `rOf`, `dimOf`, typicality of `E`, atypicality of `W'`, and exact Hodge loci!
  have hdS : dOf Set.univ = 16 := by simp only [dOf, hMT_S, flagOrbitDim_gspProd_6_8]
  have hdW' : dOf G.W' = 14 := by simp only [dOf, hMT_W', flagOrbitDim_gspProd_2_4_8]
  have hdE : dOf G.E = 14 := by simp only [dOf, hMT_E, flagOrbitDim_gspProd_2_4_8]
  have hrS : rOf Set.univ = 2 := by simp only [rOf, G.hS_img_dim]; rfl
  have hrW' : rOf G.W' = 1 := by simp only [rOf, G.hW'_img_dim]; rfl
  have hrE : rOf G.E = 0 := by
    rcases G.hE_contr with ⟨p₀, hp₀⟩
    simp only [rOf, hp₀, zariskiDim_singleton]; rfl
  have hdimS : dimOf Set.univ = 2 := by simp only [dimOf, G.hS_dim]; rfl
  have hdimW' : dimOf G.W' = 1 := by simp only [dimOf, G.hW'_dim]; rfl
  have hdimE : dimOf G.E = 1 := by simp only [dimOf, G.hE_dim]; rfl
  have hW'_atyp : IsAtypicalSpecial (dOf G.W') (rOf G.W') (dOf Set.univ) (rOf Set.univ) (inPeriodSing G.W') := by
    left
    simp only [periodDefect, hdS, hdW', hrS, hrW']
    norm_num
  have hE_typ : IsTypicalSpecial (dOf G.E) (rOf G.E) (dOf Set.univ) (rOf Set.univ) (inPeriodSing G.E) := by
    intro h
    rcases h with hlt | hsing
    · simp only [periodDefect, hdS, hdE, hrS, hrE] at hlt
      omega
    · exact hsing
  have htyp_eq : typicalHodgeLocusOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS
      (dOf Set.univ) (rOf Set.univ) dOf rOf inPeriodSing = G.E := by
    ext s
    simp only [typicalHodgeLocusOn, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Z, ⟨hZsp, hZtyp⟩, hsZ⟩
      rcases (hsp_iff Z).mp hZsp with rfl | rfl
      · exact absurd hW'_atyp hZtyp
      · exact hsZ
    · intro hsE
      exact ⟨G.E, ⟨hE_sp, hE_typ⟩, hsE⟩
  have hfull_eq : fullHodgeLocusOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS = G.W' ∪ G.E := by
    ext s
    simp only [fullHodgeLocusOn, Set.mem_iUnion, exists_prop, Set.mem_union]
    constructor
    · rintro ⟨Z, hZsp, hsZ⟩
      rcases (hsp_iff Z).mp hZsp with rfl | rfl
      · exact Or.inl hsZ
      · exact Or.inr hsZ
    · rintro (hsW' | hsE)
      · exact ⟨G.W', hW'_sp, hsW'⟩
      · exact ⟨G.E, hE_sp, hsE⟩
  have hnot_dense : ¬ IsZariskiDense G.S.carrier
      (fullHodgeLocusOn G.S G.V_S G.U_S G.hUS_open G.hUS_sc G.b₀ basisS) := by
    rw [hfull_eq, isZariskiDense_iff]
    push Not
    have hWE_closed : IsRelZariskiClosed G.S.carrier (G.W' ∪ G.E) := by
      let _ : TopologicalSpace G.S.carrier := zariskiTopology G.S.carrier
      exact isClosed_zariskiTopology_iff.mp
        ((isClosed_zariskiTopology_iff.mpr G.hW'_closed).union
          (isClosed_zariskiTopology_iff.mpr G.hE_closed))
    have hWE_ne : G.W' ∪ G.E ≠ Set.univ := by
      intro h
      rcases G.hcomp_meets_U with ⟨z, ⟨_, hzNot⟩, _⟩
      exact hzNot (h ▸ Set.mem_univ z)
    exact ⟨G.W' ∪ G.E, hWE_closed, hWE_ne, fun x hx ↦ hx⟩
  refine ⟨?_, ⟨hMT_S, hMT_W', hMT_E⟩, hsp_iff, ⟨hW'_atyp, hE_typ⟩,
    ⟨htyp_eq, htyp_eq.symm ▸ G.hE_irred.1⟩, ⟨hfull_eq, hnot_dense⟩, ?_⟩
  · refine ⟨hdS, hdW', hdE, hrS, hrW', hrE, hdimS, hdimW', hdimE, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [periodDefect, baseDefect, hdS, hdW', hdE, hrS, hrW', hrE, hdimS, hdimW', hdimE]
  · simp [baseDefect, hdS, hdE, hdimS, hdimE]

end MainTheorem4Blowup

end MixedHodgeZP
