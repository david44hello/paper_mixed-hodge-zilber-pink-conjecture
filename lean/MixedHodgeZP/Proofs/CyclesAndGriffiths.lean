-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import MixedHodgeZP.Defs.CycleDefs

/-!
# Proofs for Section 8: Ceresa Cycles, Abelian Threefolds, and Symmetric-Fifth Griffiths Groups

Proves:
- `sec_8_2_prim_cube_binomial_identity_proof`: `C(g, 3) + (g - 2) a(g) = b(g)` and
  `2 b(g) = C(2g, 3) - 2g` for all `g ≥ 3`.
- `sec_8_2_trace_rank_lower_bound_proof`: eigenvalue trace-rank bound.
- `lemma_8_2_cycle_level_proof`: `b - l ≥ C(g, 3) + (g - 2) t` and `b - l ≥ t + 1`.
- `sec_8_sym5_projector_idempotent_proof`: algebraic idempotence of `Π_E = (1 / 5!) ∑ sgn(σ) (σ ∘ π)`.
- `sec_8_1_cycle_exception_proof`: Equation `(8.1)` from finiteness of `e`-optima.
- `theorem_8_1_ceresa_independence_proof`: Theorem 8.1(1) using only path-geometric finiteness.
- `theorem_8_1_abelian_threefold_griffiths_proof`: Theorem 8.1(2).
- `theorem_8_1_elliptic_sym5_griffiths_proof`: Theorem 8.1(3) via Rudd's family and the
  CM / non-CM elliptic dichotomy.
-/

@[expose] public section

namespace MixedHodgeZP

open Finset

/-! ## Section 8.2: Primitive-Cube Binomial Identity and Lemma 8.2 -/

private lemma two_mul_siegelDim (g : ℕ) : 2 * siegelDim g = g * (g + 1) := by
  unfold siegelDim
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self g).two_dvd

private lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n + 3)
        have hfac : (n + 3).factorial = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
          simp [Nat.factorial_succ]
          ring
        have hfac3 : Nat.factorial 3 = 6 := by decide
        rw [Nat.add_sub_cancel_right] at h
        have h' : (6 * Nat.choose (n + 3) 3) * n.factorial =
            ((n + 3) * (n + 2) * (n + 1)) * n.factorial := by
          calc
            (6 * Nat.choose (n + 3) 3) * n.factorial
                = Nat.choose (n + 3) 3 * Nat.factorial 3 * n.factorial := by
                  rw [hfac3]; ring
            _ = (n + 3).factorial := h
            _ = ((n + 3) * (n + 2) * (n + 1)) * n.factorial := hfac
        have hpos : 0 < n.factorial := Nat.factorial_pos n
        have hcancel := Nat.eq_of_mul_eq_mul_right hpos h'
        simpa [Nat.add_sub_cancel] using hcancel

/-- Proof of Section 8.2 (primitive-cube binomial identity). -/
theorem sec_8_2_prim_cube_binomial_identity_proof (g : ℕ) (hg : 3 ≤ g) :
    Nat.choose g 3 + (g - 2) * siegelDim g = primCubeHalfDim g ∧
    2 * primCubeHalfDim g = Nat.choose (2 * g) 3 - 2 * g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ g)
  have h1 : 6 * Nat.choose (2 + k) 3 = (2 + k) * (1 + k) * k := by
    simpa [Nat.add_sub_cancel_left] using six_mul_choose_three (2 + k)
  have h2 : 2 * siegelDim (2 + k) = (2 + k) * (3 + k) := by
    rw [two_mul_siegelDim]; ring
  have h3 : 6 * Nat.choose (2 * (2 + k)) 3 = (4 + 2 * k) * (3 + 2 * k) * (2 + 2 * k) := by
    have := six_mul_choose_three (2 * (2 + k))
    have hsub1 : 2 * (2 + k) - 1 = 3 + 2 * k := by omega
    have hsub2 : 2 * (2 + k) - 2 = 2 + 2 * k := by omega
    rw [hsub1, hsub2] at this
    simpa [mul_add] using this
  have hle : 2 * (2 + k) ≤ Nat.choose (2 * (2 + k)) 3 := by
    have : 6 * (2 * (2 + k)) ≤ 6 * Nat.choose (2 * (2 + k)) 3 := by
      rw [h3]; nlinarith
    omega
  have h6 : 6 * (Nat.choose (2 + k) 3 + k * siegelDim (2 + k)) =
      3 * (Nat.choose (2 * (2 + k)) 3 - 2 * (2 + k)) := by
    zify [hle]
    have h1z : (6 : ℤ) * Nat.choose (2 + k) 3 = (2 + k) * (1 + k) * k := by exact_mod_cast h1
    have h2z : (2 : ℤ) * siegelDim (2 + k) = (2 + k) * (3 + k) := by exact_mod_cast h2
    have h3z : (6 : ℤ) * Nat.choose (2 * (2 + k)) 3 = (4 + 2 * k) * (3 + 2 * k) * (2 + 2 * k) := by
      exact_mod_cast h3
    nlinarith
  have hdiv : 2 * (Nat.choose (2 + k) 3 + k * siegelDim (2 + k)) =
      Nat.choose (2 * (2 + k)) 3 - 2 * (2 + k) := by omega
  unfold primCubeHalfDim
  rw [Nat.add_sub_cancel_left]
  omega

/-- Proof of Section 8.2 (operator trace-rank lower bound). -/
theorem sec_8_2_trace_rank_lower_bound_proof {n : ℕ} (μ : Fin n → ℝ) (c : ℝ) (k : ℕ)
    (hc : 0 < c) (h0 : ∀ i, 0 ≤ μ i) (h1 : ∀ i, μ i ≤ c)
    (hsum : ∑ i : Fin n, μ i = c * (k : ℝ)) :
    k ≤ (Finset.univ.filter fun i : Fin n => 0 < μ i).card := by
  have hsub : ∑ i : Fin n, μ i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < μ i), μ i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (h0 i)
  have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < μ i), μ i ≤
      ((Finset.univ.filter fun i : Fin n => 0 < μ i).card : ℝ) * c := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < μ i), μ i
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => 0 < μ i), c :=
            Finset.sum_le_sum fun i _ => h1 i
      _ = ((Finset.univ.filter fun i : Fin n => 0 < μ i).card : ℝ) * c := by simp
  rw [hsum] at hsub
  have hk_real : (k : ℝ) ≤ ((Finset.univ.filter fun i : Fin n => 0 < μ i).card : ℝ) := by
    nlinarith
  exact_mod_cast hk_real

/-- Proof of Lemma 8.2 (`b - l ≥ C(g, 3) + (g - 2) t` and `b - l ≥ t + 1`). -/
theorem lemma_8_2_cycle_level_proof {g : ℕ} (D : CycleLevelData g) :
    Nat.choose g 3 + (g - 2) * D.t ≤ primCubeHalfDim g - D.l ∧
    D.t + 1 ≤ primCubeHalfDim g - D.l := by
  have hsum : ∑ i : Fin (primKDim g), D.eig i = D.c * (((g - 2) * D.t : ℕ) : ℝ) := by
    rw [D.eig_sum]
    push_cast
    ring
  have hcard := sec_8_2_trace_rank_lower_bound_proof D.eig D.c ((g - 2) * D.t)
    D.hc D.eig_nonneg D.eig_le_c hsum
  have h1 : Nat.choose g 3 + (g - 2) * D.t ≤ primCubeHalfDim g - D.l := by
    have := D.complement_dim_ge
    omega
  have hc_pos : 1 ≤ Nat.choose g 3 := by
    have := Nat.choose_pos D.hg
    omega
  have hm : D.t ≤ (g - 2) * D.t := by
    have : 1 ≤ g - 2 := by have := D.hg; omega
    nlinarith
  exact ⟨h1, by omega⟩

/-! ## Section 8: Idempotence of the Signed Permutation Projector `Π_E` -/

/-- Proof of Section 8 (symmetric-fifth projector idempotence). -/
theorem sec_8_sym5_projector_idempotent_proof {W : Type*} [AddCommGroup W] [Module ℚ W]
    (act : Equiv.Perm (Fin 5) → (W →ₗ[ℚ] W))
    (pi5 : W →ₗ[ℚ] W)
    (_hact_one : act 1 = LinearMap.id)
    (hact_mul : ∀ σ τ, act (σ * τ) = (act σ).comp (act τ))
    (hpi_idem : pi5.comp pi5 = pi5)
    (hcomm : ∀ σ, (act σ).comp pi5 = pi5.comp (act σ)) :
    (sym5Projector act pi5).comp (sym5Projector act pi5) = sym5Projector act pi5 := by
  -- Work inside the `ℚ`-algebra `Module.End ℚ W` where `*` is `LinearMap.comp`
  change (sym5Projector act pi5) * (sym5Projector act pi5) = sym5Projector act pi5
  unfold sym5Projector
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [Finset.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin 5),
      (((Equiv.Perm.sign σ : ℤ) : ℚ) • ((act σ).comp pi5)) *
        (∑ τ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign τ : ℤ) : ℚ) • ((act τ).comp pi5)) =
      ∑ ρ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign ρ : ℤ) : ℚ) • ((act ρ).comp pi5) := by
    intro σ
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => ?_)
    change (((Equiv.Perm.sign σ : ℤ) : ℚ) • ((act σ).comp pi5)) *
        (((Equiv.Perm.sign τ : ℤ) : ℚ) • ((act τ).comp pi5)) =
      ((Equiv.Perm.sign (σ * τ) : ℤ) : ℚ) • ((act (σ * τ)).comp pi5)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hmul : ((act σ).comp pi5) * ((act τ).comp pi5) = (act (σ * τ)).comp pi5 := by
      change ((act σ).comp pi5).comp ((act τ).comp pi5) = (act (σ * τ)).comp pi5
      calc
        ((act σ).comp pi5).comp ((act τ).comp pi5)
            = (act σ).comp ((pi5.comp (act τ)).comp pi5) := by
              simp [LinearMap.comp_assoc]
        _ = (act σ).comp (((act τ).comp pi5).comp pi5) := by
              rw [← hcomm τ]
        _ = ((act σ).comp (act τ)).comp (pi5.comp pi5) := by
              simp [LinearMap.comp_assoc]
        _ = (act (σ * τ)).comp pi5 := by
              rw [hpi_idem, ← hact_mul]
    have hsign : (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) =
        ((Equiv.Perm.sign (σ * τ) : ℤ) : ℚ) := by
      rw [map_mul]
      push_cast
      rfl
    rw [hmul, hsign]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  norm_num [Nat.factorial]

/-! ## Section 8.1: Point-Defect Exception Set `(8.1)` -/

/-- Local helper: maximal-dimension enlargement for any predicate `Q` on `B.Subvar`. -/
private lemma exists_max_enlargement_cycle (B : SubvarietySpace)
    (Q : B.Subvar → Prop) (Z₀ : B.Subvar) (hZ₀ : Q Z₀) :
    ∃ W, B.le Z₀ W ∧ Q W ∧ ∀ U, B.strictLt W U → ¬ Q U := by
  have hstep : ∀ k : ℕ, ∀ Z : B.Subvar, B.ambientDim - B.dim Z ≤ k → Q Z →
      ∃ W, B.le Z W ∧ Q W ∧ ∀ U, B.strictLt W U → ¬ Q U := by
    intro k
    induction k with
    | zero =>
      intro Z hk hQZ
      refine ⟨Z, B.le_refl Z, hQZ, ?_⟩
      intro U hZU _
      have hlt := B.dim_lt_of_strict hZU.1 hZU.2
      have hle := B.dim_le_ambient U
      omega
    | succ k ih =>
      intro Z hk hQZ
      by_cases hex : ∃ U, B.strictLt Z U ∧ Q U
      · obtain ⟨U, hZU, hQU⟩ := hex
        have hlt := B.dim_lt_of_strict hZU.1 hZU.2
        have hle := B.dim_le_ambient U
        obtain ⟨W, hUW, hQW, hmax⟩ := ih U (by omega) hQU
        exact ⟨W, B.le_trans hZU.1 hUW, hQW, hmax⟩
      · push Not at hex
        exact ⟨Z, B.le_refl Z, hQZ, hex⟩
  exact hstep (B.ambientDim - B.dim Z₀) Z₀ le_rfl hZ₀

/-- Proof of Section 8.1 (Equation (8.1)): `{x | d(x) < e(S)}` lies in a proper closed subset. -/
theorem sec_8_1_cycle_exception_proof {B : SubvarietySpace} {V : DefectSystem B}
    (pts : PointDefectSpace B V) (hfin : (V.EOptima B.topInput).Finite) :
    ∃ A : pts.ProperClosed, ∀ x : pts.Point,
      (V.d (pts.ptSubvar x) : ℤ) < V.e B.topSubvar → pts.memClosed x A := by
  classical
  let F := hfin.toFinset.filter (fun W => W ≠ B.topSubvar)
  have hFprop : ∀ W ∈ F, W ≠ B.topSubvar := fun W hW => (Finset.mem_filter.mp hW).2
  obtain ⟨A, hA⟩ := pts.finite_proper_in_closed F hFprop
  refine ⟨A, ?_⟩
  intro x hdx
  have he_pt : V.e (pts.ptSubvar x) = (V.d (pts.ptSubvar x) : ℤ) := by
    unfold DefectSystem.e
    rw [pts.dim_pt x]
    simp
  obtain ⟨W, hxW, hWle, hWmax⟩ :=
    exists_max_enlargement_cycle B (fun U => V.e U ≤ V.e (pts.ptSubvar x)) (pts.ptSubvar x) le_rfl
  have hWne : W ≠ B.topSubvar := by
    intro htop
    rw [htop] at hWle
    linarith
  have hWopt : V.IsEOptimum B.topInput W := by
    refine ⟨B.inInput_top W, ?_⟩
    intro U _ hWU
    by_contra hnot
    push Not at hnot
    exact hWmax U hWU (le_trans hnot hWle)
  have hWF : W ∈ F := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hWopt, hWne⟩
  exact hA W hWF x (pts.memSubvar_of_le hxW)

/-! ## Section 8.3–8.5: Theorem 8.1(1, 2, 3) -/

private lemma siegelDim_ge_moduliDim (g : ℕ) (hg : 3 ≤ g) :
    3 * g - 3 ≤ siegelDim g := by
  have h := two_mul_siegelDim g
  have hsub : 2 * (3 * g - 3) = 6 * g - 6 := by omega
  have hge : 6 * g ≤ g * (g + 1) + 6 := by nlinarith
  omega

/-- Proof of Theorem 8.1(1): independence of transported Ceresa cycles outside a proper closed
subset `B_{g,m} ⊊ M_g^m`. -/
theorem theorem_8_1_ceresa_independence_proof {g m : ℕ} (I : CeresaIndependenceInputs g m) :
    ∃ B_gm : I.ModuliProperClosed,
      ∀ (C : I.ModuliTuple), ¬ I.memModuliClosed C B_gm →
        ∀ (tgt : I.IsogenyChoice C), LinearIndependent ℚ (I.transportedClasses C tgt) := by
  obtain ⟨A, hA⟩ := sec_8_1_cycle_exception_proof I.pts I.eOptima_finite
  refine ⟨I.pushProperClosed A, ?_⟩
  intro C hCnot tgt
  by_contra hdep
  obtain ⟨x, hxNotA, hLift⟩ := I.liftOutside A C hCnot
  obtain ⟨lvl, hdx⟩ := I.dependence_defect_drop x C tgt hLift hdep
  have hbl : lvl.t + 1 ≤ primCubeHalfDim g - lvl.l :=
    (lemma_8_2_cycle_level_proof lvl).2
  have ha : 3 * g - 3 ≤ siegelDim g := siegelDim_ge_moduliDim g I.hg
  have hdx_lt : (I.V.d (I.pts.ptSubvar x) : ℤ) < I.V.e I.B.topSubvar := by
    unfold DefectSystem.e
    rw [I.d_Sm, I.dim_Sm]
    have h1 : I.V.d (I.pts.ptSubvar x) + 1 ≤ m * primCubeHalfDim g := by
      have hbm : primCubeHalfDim g ≤ m * primCubeHalfDim g :=
        Nat.le_mul_of_pos_left _ I.hm
      have := lvl.l_le_b
      omega
    have h2 : m * (3 * g - 3) + m * primCubeHalfDim g ≤
        m * (siegelDim g + primCubeHalfDim g) := by
      have : (3 * g - 3) + primCubeHalfDim g ≤ siegelDim g + primCubeHalfDim g := by omega
      have hmul := Nat.mul_le_mul_left m this
      simpa [Nat.mul_add] using hmul
    omega
  exact hxNotA (hA x hdx_lt)

/-- Helper: a `ℚ`-vector space containing `m` linearly independent vectors for every `m ≥ 1`
cannot be finite-dimensional over `ℚ`. -/
private lemma not_module_finite_of_forall_linIndep {V : Type*} [AddCommGroup V] [Module ℚ V]
    (h : ∀ m : ℕ, 1 ≤ m → ∃ v : Fin m → V, LinearIndependent ℚ v) :
    ¬ Module.Finite ℚ V := by
  intro hfin
  let m := Module.finrank ℚ V + 1
  obtain ⟨v, hv⟩ := h m (by omega)
  have hle := LinearIndependent.fintype_card_le_finrank hv
  simp only [Fintype.card_fin] at hle
  omega

/-- Proof of Theorem 8.1(2): infinite `ℚ`-dimension of `Griff^2(A)_ℚ` for every abelian
threefold `A` over an algebraically closed field of characteristic zero, using only finite-family
relation transport (Section 8.6). -/
theorem theorem_8_1_abelian_threefold_griffiths_proof (I : AbelianThreefoldGriffithsInputs)
    (A : I.Threefold) :
    (∀ m : ℕ, 1 ≤ m → ∃ v : Fin m → I.Griff2 A, LinearIndependent ℚ v) ∧
    ¬ Module.Finite ℚ (I.Griff2 A) := by
  have hall : ∀ m : ℕ, 1 ≤ m → ∃ v : Fin m → I.Griff2 A, LinearIndependent ℚ v := by
    intro m hm
    obtain ⟨B3m, hB3m⟩ := theorem_8_1_ceresa_independence_proof (I.ceresa3 m hm)
    obtain ⟨C, tgt, w, hCnot, hrefl⟩ := I.produce_classes A m hm B3m
    have hli := hB3m C hCnot tgt
    refine ⟨w, ?_⟩
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    exact hli c (hrefl c hc)
  exact ⟨hall, not_module_finite_of_forall_linIndep hall⟩

/-- Proof of Theorem 8.1(3): projector idempotence and infinite `ℚ`-dimension of the explicit
range `Π_E Griff^3(E^5)_ℚ = LinearMap.range (sym5Projector (I.act E) (I.pi5 E))` for every
elliptic curve `E` over an algebraically closed field of characteristic zero (both non-CM and CM). -/
theorem theorem_8_1_elliptic_sym5_griffiths_proof (I : EllipticSym5GriffithsInputs)
    (E : I.EllipticCurve) :
    (sym5Projector (I.act E) (I.pi5 E)).comp (sym5Projector (I.act E) (I.pi5 E)) =
      sym5Projector (I.act E) (I.pi5 E) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ v : Fin m → LinearMap.range (sym5Projector (I.act E) (I.pi5 E)),
        LinearIndependent ℚ v) ∧
    ¬ Module.Finite ℚ (LinearMap.range (sym5Projector (I.act E) (I.pi5 E))) := by
  have hidem := sec_8_sym5_projector_idempotent_proof
    (I.act E) (I.pi5 E) (I.act_one E) (I.act_mul E) (I.pi5_idem E) (I.act_comm_pi5 E)
  have hall : ∀ m : ℕ, 1 ≤ m →
      ∃ v : Fin m → LinearMap.range (sym5Projector (I.act E) (I.pi5 E)),
        LinearIndependent ℚ v := by
    intro m hm
    obtain ⟨A, hA⟩ := sec_8_1_cycle_exception_proof (I.pts m hm) (I.eOptima_finite m hm)
    obtain ⟨x, v, hxNotA, hdep⟩ := I.produce_sym5_classes E m hm A
    refine ⟨v, ?_⟩
    by_contra hnot
    have hdrop := hdep hnot
    have he_top : (I.V m hm).e (I.B m hm).topSubvar = (3 * m : ℤ) := by
      unfold DefectSystem.e
      rw [I.d_Um m hm I.ruddFamilyNonvanishing_holds, I.dim_Um m hm]
      push_cast
      ring
    have hdx_lt : ((I.V m hm).d ((I.pts m hm).ptSubvar x) : ℤ) <
        (I.V m hm).e (I.B m hm).topSubvar := by
      rw [he_top]
      cases hmt : I.mtType E with
      | nonCM =>
        rw [hmt] at hdrop
        dsimp only at hdrop
        omega
      | CM =>
        rw [hmt] at hdrop
        dsimp only at hdrop
        omega
    exact hxNotA (hA x hdx_lt)
  exact ⟨hidem, hall, not_module_finite_of_forall_linIndep hall⟩

end MixedHodgeZP
