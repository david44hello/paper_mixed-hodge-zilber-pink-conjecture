-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MixedHodgeZP.Defs.HodgeCore

/-!
# Proofs for Sections 2 and 5.1: Increment Monotonicity, Fiber-Power Induction,
Path-Geometric Listing, and Adjoining Constants
-/

@[expose] public section

namespace MixedHodgeZP.Proofs

/-! ## Helper: Dimension Maximization Subject to Upper Bound on Defect -/

/-- Any subvariety `Z` in an input `X` enlarges to an `e`-optimum `U` of `X` with `e(U) ≤ e(Z)`. -/
theorem exists_eOptimum_extending {B : SubvarietySpace} (V : DefectSystem B)
    (X : B.Input) (Z : B.Subvar) (hZX : B.inInput X Z) :
    ∃ U, V.IsEOptimum X U ∧ B.le Z U ∧ V.e U ≤ V.e Z := by
  suffices h : ∀ k : ℕ, ∀ W, B.inInput X W → B.ambientDim - B.dim W ≤ k →
      ∃ U, V.IsEOptimum X U ∧ B.le W U ∧ V.e U ≤ V.e W by
    exact h (B.ambientDim - B.dim Z) Z hZX le_rfl
  intro k
  induction k with
  | zero =>
    intro W hWX hk
    have hdimW : B.dim W = B.ambientDim := by
      have hle := B.dim_le_ambient W
      omega
    refine ⟨W, ⟨hWX, fun U _ hlt => ?_⟩, B.le_refl W, le_rfl⟩
    have hdimlt := B.dim_lt_of_strict hlt.1 hlt.2
    have hle := B.dim_le_ambient U
    omega
  | succ k ih =>
    intro W hWX hk
    by_cases hopt : V.IsEOptimum X W
    · exact ⟨W, hopt, B.le_refl W, le_rfl⟩
    · have hnot : ¬ ∀ U, B.inInput X U → B.strictLt W U → V.e W < V.e U := by
        intro hall
        exact hopt ⟨hWX, hall⟩
      push Not at hnot
      rcases hnot with ⟨W', hW'X, hlt, he⟩
      have hdimlt := B.dim_lt_of_strict hlt.1 hlt.2
      have hle' := B.dim_le_ambient W'
      rcases ih W' hW'X (by omega) with ⟨U, hUopt, hW'U, heU⟩
      exact ⟨U, hUopt, B.le_trans hlt.1 hW'U, le_trans heU he⟩

/-! ## Lemma 2.1 -/

theorem lemma_2_1_increment_proof (I : IncrementData) :
    (∀ Z, 0 ≤ I.V.d Z ∧ I.V.d Z ≤ I.VU.d Z) ∧
    (∀ Z (z : I.MarkedPoint Z), I.pointOrbitDim Z z = I.V.d Z) ∧
    (∀ Z', I.V'.d Z' = I.V.d (I.domImage Z') ∧
      I.VU'.d Z' - I.V'.d Z' = I.VU.d (I.domImage Z') - I.V.d (I.domImage Z')) ∧
    (∀ Z₁ Z₂, I.B.le Z₁ Z₂ →
      I.V.d Z₁ ≤ I.V.d Z₂ ∧
      I.VU.d Z₁ - I.V.d Z₁ ≤ I.VU.d Z₂ - I.V.d Z₂) ∧
    ((∀ Z, I.VU.d Z = I.U.d Z) →
      ∀ X Z, I.V.IsEOptimum X Z → I.U.IsEOptimum X Z) := by
  refine ⟨?_, I.branch_constancy, ?_, ?_, ?_⟩
  · intro Z
    refine ⟨Nat.zero_le _, ?_⟩
    rw [I.d_VU_eq Z]
    exact Nat.le_add_right _ _
  · intro Z'
    refine ⟨I.d_V_pullback Z', ?_⟩
    rw [I.d_VU_pullback Z', I.d_V_pullback Z']
  · intro Z₁ Z₂ hle
    refine ⟨I.V.d_mono hle, ?_⟩
    rw [I.d_VU_eq Z₁, I.d_VU_eq Z₂, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact I.kerOrbitDim_mono hle
  · intro hVUeq X Z hVopt
    refine ⟨hVopt.1, fun W hWX hlt => ?_⟩
    have hVlt : I.V.e Z < I.V.e W := hVopt.2 W hWX hlt
    have hker : I.kerOrbitDim Z ≤ I.kerOrbitDim W := I.kerOrbitDim_mono hlt.1
    have hZ : I.U.d Z = I.V.d Z + I.kerOrbitDim Z := by
      rw [← hVUeq Z, I.d_VU_eq Z]
    have hW : I.U.d W = I.V.d W + I.kerOrbitDim W := by
      rw [← hVUeq W, I.d_VU_eq W]
    dsimp [DefectSystem.e] at hVlt ⊢
    omega

/-! ## Section 2.3: Telescoping Sum & Fiber-Power Common-Section Induction -/

private lemma fin_telescope (m : ℕ) (f : Fin (m + 1) → ℤ) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f ⟨m, Nat.lt_succ_self m⟩ - f 0 := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun j => f j.castSucc)
    simp only [Fin.succ_castSucc] at ih' ⊢
    have h1 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc =
        (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)) := rfl
    have h2 : (Fin.last k).castSucc = (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)) := rfl
    have h3 : (Fin.last k).succ = (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) := rfl
    have h4 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [ih', h1, h2, h3, h4]
    ring

/-- Core combinatorial step: assuming no prefix captures all of `L`, recursively build a
sequence `Z : Fin m → SubV` of uncaptured elements of `L`. -/
private lemma exists_uncaptured_seq (F : FiberPowerCoreData) (L : Finset F.SubV)
    (hNoCapture : ∀ (i : Fin F.m) (pref : Fin i.val → F.SubV),
      ∃ Z ∈ L, ∀ T ∈ F.optList, ¬ F.captured i pref T Z) :
    ∀ k : ℕ, (hk : k ≤ F.m) →
      ∃ Z : Fin k → F.SubV,
        (∀ j : Fin k, Z j ∈ L) ∧
        (∀ (j : Fin k) (T : F.OptM), T ∈ F.optList →
          ¬ F.captured ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
            (fun r => Z ⟨r.val, Nat.lt_trans r.isLt j.isLt⟩) T (Z j)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨Zprev, hprevMem, hprevUncap⟩
    let ik : Fin F.m := ⟨k, hk⟩
    rcases hNoCapture ik Zprev with ⟨Zk, hZkMem, hZkUncap⟩
    let Z : Fin (k + 1) → F.SubV := Fin.snoc (α := fun _ => F.SubV) Zprev Zk
    refine ⟨Z, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [Z] using hZkMem
      · intro j'
        simpa [Z] using hprevMem j'
    · intro j T hT
      refine Fin.lastCases ?_ ?_ j
      · have hpref : (fun r : Fin k => Z ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩) = Zprev := by
          funext r
          exact Fin.snoc_castSucc (α := fun _ => F.SubV) Zk Zprev r
        simpa [Z, ik, hpref] using hZkUncap T hT
      · intro j'
        have hpref : (fun r : Fin j'.val => Z ⟨r.val, Nat.lt_trans r.isLt j'.castSucc.isLt⟩) =
            (fun r : Fin j'.val => Zprev ⟨r.val, Nat.lt_trans r.isLt j'.isLt⟩) := by
          funext r
          exact Fin.snoc_castSucc (α := fun _ => F.SubV) Zk Zprev ⟨r.val, Nat.lt_trans r.isLt j'.isLt⟩
        have hj'val : Z j'.castSucc = Zprev j' :=
          Fin.snoc_castSucc (α := fun _ => F.SubV) Zk Zprev j'
        simpa [hpref, hj'val] using hprevUncap j' T hT

theorem sec_2_3_fiber_power_common_section_proof (F : FiberPowerCoreData) :
    (∀ L : Finset F.SubV, (∀ Z ∈ L, F.isTarget Z) →
      (∃ (i : Fin F.m) (pref : Fin i.val → F.SubV),
        ∀ Z ∈ L, ∃ T ∈ F.optList, F.captured i pref T Z) ∧
      ∑ Z ∈ L, F.degV Z ≤ ∑ T ∈ F.optList, F.degM T) ∧
    (∃ hfin : { Z : F.SubV | F.isTarget Z }.Finite,
      ∑ Z ∈ hfin.toFinset, F.degV Z ≤ ∑ T ∈ F.optList, F.degM T) := by
  have hMain : ∀ L : Finset F.SubV, (∀ Z ∈ L, F.isTarget Z) →
      (∃ (i : Fin F.m) (pref : Fin i.val → F.SubV),
        ∀ Z ∈ L, ∃ T ∈ F.optList, F.captured i pref T Z) ∧
      ∑ Z ∈ L, F.degV Z ≤ ∑ T ∈ F.optList, F.degM T := by
    intro L hL
    have hCap : ∃ (i : Fin F.m) (pref : Fin i.val → F.SubV),
        ∀ Z ∈ L, ∃ T ∈ F.optList, F.captured i pref T Z := by
      by_contra hNone
      push Not at hNone
      rcases exists_uncaptured_seq F L hNone F.m le_rfl with ⟨Z, hZMem, hZUncap⟩
      rcases F.enlarge_of_uncaptured L Z hL hZMem hZUncap with
        ⟨T, hT, dimT, dT, dP, hdim0, hd0, hEnd, hStep⟩
      have hSum :
          ∑ i : Fin F.m, ((dT i.succ - dT i.castSucc) - (dP i.succ - dP i.castSucc)) ≥
            ∑ i : Fin F.m, (1 + (dimT i.succ - dimT i.castSucc) - (F.dimV (Z i) : ℤ)) :=
        Finset.sum_le_sum fun i _ => hStep i
      have hLHS :
          ∑ i : Fin F.m, ((dT i.succ - dT i.castSucc) - (dP i.succ - dP i.castSucc)) =
            (dT ⟨F.m, Nat.lt_succ_self F.m⟩ - dT 0) - (dP ⟨F.m, Nat.lt_succ_self F.m⟩ - dP 0) := by
        rw [Finset.sum_sub_distrib, fin_telescope F.m dT, fin_telescope F.m dP]
      have hRHS :
          ∑ i : Fin F.m, (1 + (dimT i.succ - dimT i.castSucc) - (F.dimV (Z i) : ℤ)) =
            (F.m : ℤ) + (dimT ⟨F.m, Nat.lt_succ_self F.m⟩ - dimT 0) -
              ∑ i : Fin F.m, (F.dimV (Z i) : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, fin_telescope F.m dimT]
        simp
      rw [hLHS, hRHS, hdim0] at hSum
      have hdim0_le : (F.dim0 T : ℤ) ≤ (F.t : ℤ) := Int.ofNat_le.mpr (F.dim0_le_t T hT)
      have hm_gt : (F.t : ℤ) + (F.slack : ℤ) < (F.m : ℤ) := by
        exact_mod_cast F.hm
      linarith
    refine ⟨hCap, ?_⟩
    rcases hCap with ⟨i, pref, hCov⟩
    classical
    have hCov' : ∀ Z ∈ L, ∃ T ∈ F.optList, F.captured i pref T Z := hCov
    have hle1 : ∑ Z ∈ L, F.degV Z ≤
        ∑ T ∈ F.optList, ∑ Z ∈ L.filter (fun Z => F.captured i pref T Z), F.degV Z := by
      calc ∑ Z ∈ L, F.degV Z
          ≤ ∑ Z ∈ L, ∑ T ∈ F.optList, if F.captured i pref T Z then F.degV Z else 0 := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            rcases hCov' Z hZ with ⟨T₀, hT₀, hcap⟩
            have hleT : (if F.captured i pref T₀ Z then F.degV Z else 0) ≤
                ∑ T ∈ F.optList, if F.captured i pref T Z then F.degV Z else 0 :=
              Finset.single_le_sum (f := fun T => if F.captured i pref T Z then F.degV Z else 0)
                (fun T _ => Nat.zero_le _) hT₀
            simpa [hcap] using hleT
        _ = ∑ T ∈ F.optList, ∑ Z ∈ L, if F.captured i pref T Z then F.degV Z else 0 :=
            Finset.sum_comm
        _ = ∑ T ∈ F.optList, ∑ Z ∈ L.filter (fun Z => F.captured i pref T Z), F.degV Z := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.sum_filter]
    refine le_trans hle1 (Finset.sum_le_sum fun T hT => ?_)
    exact F.capture_deg_bound i pref T hT (L.filter fun Z => F.captured i pref T Z)
      fun Z hZ => (Finset.mem_filter.mp hZ).2
  refine ⟨hMain, ?_⟩
  let Bnd := ∑ T ∈ F.optList, F.degM T
  have hCardBound : ∀ L : Finset F.SubV, (∀ Z ∈ L, F.isTarget Z) → L.card ≤ Bnd := by
    intro L hL
    have h1 : L.card ≤ ∑ Z ∈ L, F.degV Z := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun Z _ => F.one_le_degV Z
    exact le_trans h1 (hMain L hL).2
  have hfin : { Z : F.SubV | F.isTarget Z }.Finite := by
    by_contra hinf
    have hInf : Set.Infinite { Z : F.SubV | F.isTarget Z } := hinf
    rcases hInf.exists_subset_card_eq (Bnd + 1) with ⟨L, hLsub, hLcard⟩
    have hle := hCardBound L fun Z hZ => hLsub hZ
    omega
  refine ⟨hfin, (hMain hfin.toFinset fun Z hZ => hfin.mem_toFinset.mp hZ).2⟩

/-! ## Theorem 2.2(a): Descent of Complex Optima to `k = Q̄` -/

theorem theorem_2_2_pg_descent_proof (PG : PathGeometricSystem)
    (X : PG.B.Input) (hX : PG.descent.isDefinedOverKInput X)
    (Z : PG.B.Subvar) (hZ : PG.V.IsEOptimum X Z) :
    PG.descent.kClosure X Z = Z ∧ PG.descent.isDefinedOverK Z := by
  let L := PG.descent.kClosure X Z
  have hLZ : PG.B.le Z L ∧ PG.B.inInput X L := PG.descent.le_kClosure X Z hX hZ.1
  rcases PG.descent.diff_rank_bounds X Z hX hZ.1 with ⟨rankPi, dimPiN, h1, h2, h3⟩
  have heL : PG.V.e L ≤ PG.V.e Z := by
    dsimp [DefectSystem.e, L]
    omega
  have hEq : L = Z := by
    by_contra hne
    have hlt : PG.B.strictLt Z L := ⟨hLZ.1, fun h => hne h.symm⟩
    have hgt : PG.V.e Z < PG.V.e L := hZ.2 L hLZ.2 hlt
    linarith
  refine ⟨hEq, ?_⟩
  rw [← hEq]
  exact PG.descent.kClosure_definedOverK X Z hX hZ.1

/-! ## Theorem 2.2(b): Computable Listing of Optima and Defects -/

/-- General `Computable` list foldl built via `Computable.nat_rec` and `List.getElem?`. -/
private lemma computable_list_foldl {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {step : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hstep : Computable₂ step) :
    Computable (fun a => (f a).foldl (fun acc b => step a (acc, b)) (g a)) := by
  let recStep : α → ℕ × σ → σ := fun a p =>
    Option.casesOn ((f a)[p.1]?) p.2 (fun b => step a (p.2, b))
  have hRecStep : Computable₂ recStep := by
    refine Computable₂.mk ?_
    have hOpt : Computable (fun r : α × (ℕ × σ) => (f r.1)[r.2.1]?) :=
      Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have hNone : Computable (fun r : α × (ℕ × σ) => r.2.2) :=
      Computable.snd.comp Computable.snd
    have hSome : Computable₂ (fun (r : α × (ℕ × σ)) (b : β) => step r.1 (r.2.2, b)) :=
      Computable₂.mk <| hstep.comp (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)
    exact Computable.option_casesOn hOpt hNone hSome
  have hrec : Computable (fun a =>
      Nat.rec (motive := fun _ => σ) (g a) (fun n acc => recStep a (n, acc)) (f a).length) :=
    Computable.nat_rec (Computable.list_length.comp hf) hg hRecStep
  refine hrec.of_eq fun a => ?_
  have hAux : ∀ (l : List β) (k : ℕ) (acc₀ : σ), k ≤ l.length →
      Nat.rec (motive := fun _ => σ) acc₀
        (fun n acc => Option.casesOn (l[n]?) acc (fun b => step a (acc, b))) k =
      (l.take k).foldl (fun acc b => step a (acc, b)) acc₀ := by
    intro l k acc₀ hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < l.length := hk
      have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
      simp only [hget, ih (Nat.le_of_succ_le hk), List.take_succ_eq_append_getElem hlt,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
  simpa [recStep] using hAux (f a) (f a).length (g a) le_rfl

/-- Pure computable enlargement-filter predicate on candidate lists. -/
private def hasBadEnlargement (PG : PathGeometricSystem)
    (p : List PG.SubvarCode × PG.SubvarCode) : Bool :=
  p.1.any fun c' =>
    PG.strictLtCode p.2 c' && decide (PG.evalDefectCode c' ≤ PG.evalDefectCode p.2)

private lemma hasBadEnlargement_computable (PG : PathGeometricSystem) :
    Computable (hasBadEnlargement PG) := by
  have hPred : Computable₂ (fun (q : List PG.SubvarCode × PG.SubvarCode) (c' : PG.SubvarCode) =>
      PG.strictLtCode q.2 c' && decide (PG.evalDefectCode c' ≤ PG.evalDefectCode q.2)) := by
    refine Computable₂.mk ?_
    have h1 : Computable (fun r : (List PG.SubvarCode × PG.SubvarCode) × PG.SubvarCode =>
        PG.strictLtCode r.1.2 r.2) :=
      PG.strictLtCode_computable.comp (Computable.snd.comp Computable.fst) Computable.snd
    have h2 : Computable (fun r : (List PG.SubvarCode × PG.SubvarCode) × PG.SubvarCode =>
        decide (PG.evalDefectCode r.2 ≤ PG.evalDefectCode r.1.2)) := by
      have hle : Computable (fun ab : ℤ × ℤ => decide (ab.1 ≤ ab.2)) := by
        have hEnc1 : Computable (fun ab : ℤ × ℤ => Encodable.encode ab.1) :=
          Primrec.encode.to_comp.comp Computable.fst
        have hEnc2 : Computable (fun ab : ℤ × ℤ => Encodable.encode ab.2) :=
          Primrec.encode.to_comp.comp Computable.snd
        have hb1 : Computable (fun ab : ℤ × ℤ => Nat.bodd (Encodable.encode ab.1)) :=
          Computable.nat_bodd.comp hEnc1
        have hb2 : Computable (fun ab : ℤ × ℤ => Nat.bodd (Encodable.encode ab.2)) :=
          Computable.nat_bodd.comp hEnc2
        have hd1 : Computable (fun ab : ℤ × ℤ => Nat.div2 (Encodable.encode ab.1)) :=
          Computable.nat_div2.comp hEnc1
        have hd2 : Computable (fun ab : ℤ × ℤ => Nat.div2 (Encodable.encode ab.2)) :=
          Computable.nat_div2.comp hEnc2
        have hNatLe : Computable (fun xy : ℕ × ℕ => decide (xy.1 ≤ xy.2)) :=
          Primrec.to_comp (PrimrecRel.decide (R := fun x y : ℕ => x ≤ y) Primrec.nat_le)
        have hNegNeg : Computable (fun ab : ℤ × ℤ =>
            decide (Nat.div2 (Encodable.encode ab.2) ≤ Nat.div2 (Encodable.encode ab.1))) :=
          hNatLe.comp (hd2.pair hd1)
        have hPosPos : Computable (fun ab : ℤ × ℤ =>
            decide (Nat.div2 (Encodable.encode ab.1) ≤ Nat.div2 (Encodable.encode ab.2))) :=
          hNatLe.comp (hd1.pair hd2)
        have hCond : Computable (fun ab : ℤ × ℤ =>
            cond (Nat.bodd (Encodable.encode ab.1))
              (cond (Nat.bodd (Encodable.encode ab.2))
                (decide (Nat.div2 (Encodable.encode ab.2) ≤ Nat.div2 (Encodable.encode ab.1)))
                true)
              (cond (Nat.bodd (Encodable.encode ab.2))
                false
                (decide (Nat.div2 (Encodable.encode ab.1) ≤ Nat.div2 (Encodable.encode ab.2))))) :=
          Computable.cond hb1
            (Computable.cond hb2 hNegNeg (Computable.const true))
            (Computable.cond hb2 (Computable.const false) hPosPos)
        refine hCond.of_eq fun ab => ?_
        rcases ab with ⟨a, b⟩
        have hEncOfNat : ∀ k : ℕ, Encodable.encode (Int.ofNat k) = 2 * k := fun _ => rfl
        have hEncNegSucc : ∀ k : ℕ, Encodable.encode (Int.negSucc k) = 2 * k + 1 := fun _ => rfl
        have hBoddEven : ∀ k : ℕ, (2 * k).bodd = false := fun k => by simp [Nat.bodd_mul]
        have hBoddOdd : ∀ k : ℕ, (2 * k + 1).bodd = true := fun k => by simp [Nat.bodd_mul]
        have hDiv2Even : ∀ k : ℕ, (2 * k).div2 = k := fun k => by rw [Nat.div2_val]; omega
        have hDiv2Odd : ∀ k : ℕ, (2 * k + 1).div2 = k := fun k => by rw [Nat.div2_val]; omega
        cases a with
        | ofNat m =>
          cases b with
          | ofNat n =>
            simp only [hEncOfNat, hBoddEven, hDiv2Even, Bool.cond_false]
            exact decide_eq_decide.mpr Int.ofNat_le.symm
          | negSucc n =>
            simp only [hEncOfNat, hEncNegSucc, hBoddEven, hBoddOdd, Bool.cond_false, Bool.cond_true]
            exact (decide_eq_false (by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)).symm
        | negSucc m =>
          cases b with
          | ofNat n =>
            simp only [hEncOfNat, hEncNegSucc, hBoddEven, hBoddOdd, Bool.cond_false, Bool.cond_true]
            exact (decide_eq_true (by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)).symm
          | negSucc n =>
            simp only [hEncNegSucc, hBoddOdd, hDiv2Odd, Bool.cond_true]
            exact decide_eq_decide.mpr (by omega)
      have hpair : Computable (fun r : (List PG.SubvarCode × PG.SubvarCode) × PG.SubvarCode =>
          (PG.evalDefectCode r.2, PG.evalDefectCode r.1.2)) :=
        (PG.evalDefectCode_computable.comp Computable.snd).pair
          (PG.evalDefectCode_computable.comp (Computable.snd.comp Computable.fst))
      exact hle.comp hpair
    exact (Computable.cond h1 h2 (Computable.const false)).of_eq fun r => by
      cases PG.strictLtCode r.1.2 r.2 <;> rfl
  let stepOr : (List PG.SubvarCode × PG.SubvarCode) → Bool × PG.SubvarCode → Bool :=
    fun q p => p.1 || (PG.strictLtCode q.2 p.2 && decide (PG.evalDefectCode p.2 ≤ PG.evalDefectCode q.2))
  have hStepOr : Computable₂ stepOr := by
    refine Computable₂.mk ?_
    have hAcc : Computable (fun r : (List PG.SubvarCode × PG.SubvarCode) × (Bool × PG.SubvarCode) => r.2.1) :=
      Computable.fst.comp Computable.snd
    have hItem : Computable (fun r : (List PG.SubvarCode × PG.SubvarCode) × (Bool × PG.SubvarCode) =>
        PG.strictLtCode r.1.2 r.2.2 && decide (PG.evalDefectCode r.2.2 ≤ PG.evalDefectCode r.1.2)) :=
      hPred.comp Computable.fst (Computable.snd.comp Computable.snd)
    exact (Computable.cond hAcc (Computable.const true) hItem).of_eq fun r => by
      dsimp [stepOr]
      cases r.2.1 <;> rfl
  have hFold := computable_list_foldl
    (f := fun q : List PG.SubvarCode × PG.SubvarCode => q.1)
    (g := fun _ : List PG.SubvarCode × PG.SubvarCode => false)
    (step := stepOr) Computable.fst (Computable.const false) hStepOr
  refine hFold.of_eq fun q => ?_
  unfold hasBadEnlargement
  have hAny : ∀ (l : List PG.SubvarCode) (b : Bool) (pred : PG.SubvarCode → Bool),
      l.foldl (fun acc x => acc || pred x) b = (b || l.any pred) := by
    intro l
    induction l with
    | nil => intro b pred; simp
    | cons x xs ih =>
      intro b pred
      simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simpa [stepOr] using hAny q.1 false
    (fun c' => PG.strictLtCode q.2 c' && decide (PG.evalDefectCode c' ≤ PG.evalDefectCode q.2))

private def filterOptList (PG : PathGeometricSystem) (L : List PG.SubvarCode) :
    List (PG.SubvarCode × ℤ) :=
  (L.filter fun c => !hasBadEnlargement PG (L, c)).map fun c => (c, PG.evalDefectCode c)

private lemma filterOptList_computable (PG : PathGeometricSystem) :
    Computable (filterOptList PG) := by
  let stepFilt : List PG.SubvarCode → List (PG.SubvarCode × ℤ) × PG.SubvarCode →
      List (PG.SubvarCode × ℤ) := fun L p =>
    if !hasBadEnlargement PG (L, p.2) then p.1 ++ [(p.2, PG.evalDefectCode p.2)] else p.1
  have hStep : Computable₂ stepFilt := by
    refine Computable₂.mk ?_
    have hBad : Computable (fun r : List PG.SubvarCode × (List (PG.SubvarCode × ℤ) × PG.SubvarCode) =>
        hasBadEnlargement PG (r.1, r.2.2)) :=
      (hasBadEnlargement_computable PG).comp (Computable.fst.pair (Computable.snd.comp Computable.snd))
    have hKeep : Computable (fun r : List PG.SubvarCode × (List (PG.SubvarCode × ℤ) × PG.SubvarCode) =>
        r.2.1 ++ [(r.2.2, PG.evalDefectCode r.2.2)]) :=
      Computable.list_concat.comp (Computable.fst.comp Computable.snd)
        ((Computable.snd.comp Computable.snd).pair
          (PG.evalDefectCode_computable.comp (Computable.snd.comp Computable.snd)))
    exact (Computable.cond hBad (Computable.fst.comp Computable.snd) hKeep).of_eq fun r => by
      dsimp [stepFilt]
      cases hasBadEnlargement PG (r.1, r.2.2) <;> rfl
  have hFold := computable_list_foldl
    (f := fun L : List PG.SubvarCode => L)
    (g := fun _ : List PG.SubvarCode => ([] : List (PG.SubvarCode × ℤ)))
    (step := stepFilt) Computable.id (Computable.const []) hStep
  refine hFold.of_eq fun L => ?_
  unfold filterOptList
  have hAux : ∀ (xs : List PG.SubvarCode) (acc : List (PG.SubvarCode × ℤ))
      (pred : PG.SubvarCode → Bool) (f : PG.SubvarCode → PG.SubvarCode × ℤ),
      xs.foldl (fun a x => if pred x then a ++ [f x] else a) acc =
        acc ++ (xs.filter pred).map f := by
    intro xs
    induction xs with
    | nil => intro acc pred f; simp
    | cons x xs ih =>
      intro acc pred f
      simp only [List.foldl_cons, List.filter_cons]
      cases hp : pred x <;> simp [ih, List.append_assoc]
  simpa [stepFilt] using hAux L [] (fun c => !hasBadEnlargement PG (L, c)) (fun c => (c, PG.evalDefectCode c))

theorem theorem_2_2_pg_computable_listing_proof (PG : PathGeometricSystem) :
    ∃ listOpt : PG.InputCode → List (PG.SubvarCode × ℤ),
      Computable listOpt ∧
      (∀ X : PG.B.Input, PG.descent.isDefinedOverKInput X → ∃ p : PG.InputCode, PG.evalInput p = X) ∧
      ∀ p : PG.InputCode,
        (listOpt p).Nodup ∧
        (∀ entry ∈ listOpt p,
          PG.V.IsEOptimum (PG.evalInput p) (PG.evalSubvar entry.1) ∧
          entry.2 = PG.V.e (PG.evalSubvar entry.1)) ∧
        (∀ Z : PG.B.Subvar, PG.V.IsEOptimum (PG.evalInput p) Z →
          ∃! entry, entry ∈ listOpt p ∧ PG.evalSubvar entry.1 = Z) := by
  let listOpt : PG.InputCode → List (PG.SubvarCode × ℤ) :=
    fun p => filterOptList PG (PG.candList p)
  refine ⟨listOpt, (filterOptList_computable PG).comp PG.candList_computable,
    PG.inputCode_surj, fun p => ?_⟩
  have hFiltMem : ∀ c, c ∈ (PG.candList p).filter (fun c => !hasBadEnlargement PG (PG.candList p, c)) ↔
      c ∈ PG.candList p ∧ PG.V.IsEOptimum (PG.evalInput p) (PG.evalSubvar c) := by
    intro c
    simp only [List.mem_filter, Bool.not_eq_true', hasBadEnlargement, List.any_eq_false,
      Bool.and_eq_true, decide_eq_true_eq, not_and, PG.strictLtCode_spec, PG.evalDefectCode_spec]
    constructor
    · rintro ⟨hc, hNoBad⟩
      refine ⟨hc, ?_⟩
      by_contra hNotOpt
      have hIn : PG.B.inInput (PG.evalInput p) (PG.evalSubvar c) := PG.candList_inInput p c hc
      have hNotAll : ¬ ∀ U, PG.B.inInput (PG.evalInput p) U →
          PG.B.strictLt (PG.evalSubvar c) U → PG.V.e (PG.evalSubvar c) < PG.V.e U := by
        intro hall
        exact hNotOpt ⟨hIn, hall⟩
      push Not at hNotAll
      rcases hNotAll with ⟨U, hUin, hlt, heU⟩
      rcases exists_eOptimum_extending PG.V (PG.evalInput p) U hUin with ⟨Uopt, hUopt, hUUopt, heUopt⟩
      have hOverK : PG.descent.isDefinedOverK Uopt :=
        (theorem_2_2_pg_descent_proof PG (PG.evalInput p) (PG.evalInput_overK p) Uopt hUopt).2
      rcases PG.candList_complete p Uopt hUopt hOverK with ⟨c', hc', hc'Eq⟩
      have hlt' : PG.B.strictLt (PG.evalSubvar c) (PG.evalSubvar c') := by
        rw [hc'Eq]
        refine ⟨PG.B.le_trans hlt.1 hUUopt, fun heq => ?_⟩
        have hEqU : PG.evalSubvar c = U := PG.B.le_antisymm hlt.1 (heq ▸ hUUopt)
        exact hlt.2 hEqU
      have he' : PG.V.e (PG.evalSubvar c') ≤ PG.V.e (PG.evalSubvar c) := by
        rw [hc'Eq]
        exact le_trans heUopt heU
      exact hNoBad c' hc' hlt' he'
    · rintro ⟨hc, hOpt⟩
      refine ⟨hc, fun c' hc' hlt hle => ?_⟩
      have hgt := hOpt.2 (PG.evalSubvar c') (PG.candList_inInput p c' hc') hlt
      linarith
  refine ⟨?_, ?_, ?_⟩
  · have hnd : ((PG.candList p).filter fun c => !hasBadEnlargement PG (PG.candList p, c)).Nodup :=
      (PG.candList_nodup p).filter _
    exact hnd.map fun c₁ c₂ h => (Prod.mk.inj h).1
  · intro entry hentry
    simp only [listOpt, filterOptList, List.mem_map] at hentry
    rcases hentry with ⟨c, hc, rfl⟩
    refine ⟨(hFiltMem c).mp hc |>.2, PG.evalDefectCode_spec c⟩
  · intro Z hZ
    have hOverK : PG.descent.isDefinedOverK Z :=
      (theorem_2_2_pg_descent_proof PG (PG.evalInput p) (PG.evalInput_overK p) Z hZ).2
    rcases PG.candList_complete p Z hZ hOverK with ⟨c, hc, hcEq⟩
    have hcFilt : c ∈ (PG.candList p).filter (fun c => !hasBadEnlargement PG (PG.candList p, c)) :=
      (hFiltMem c).mpr ⟨hc, hcEq ▸ hZ⟩
    refine ⟨(c, PG.evalDefectCode c), ⟨?_, hcEq⟩, ?_⟩
    · simp only [listOpt, filterOptList, List.mem_map]
      exact ⟨c, hcFilt, rfl⟩
    · rintro ⟨c', d'⟩ ⟨hmem', hc'Eq⟩
      simp only [listOpt, filterOptList, List.mem_map] at hmem'
      rcases hmem' with ⟨c₀, hc₀, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hc₀Cand : c₀ ∈ PG.candList p := ((hFiltMem c₀).mp hc₀).1
      have hcc : c₀ = c := PG.candList_inj p c₀ c hc₀Cand hc (hc'Eq.trans hcEq.symm)
      subst hcc
      rfl

/-! ## Theorem 2.2(c): Finiteness and Recursive Uniform Degree Bound -/

theorem theorem_2_2_pg_recursive_degree_bound_proof (PG : PathGeometricSystem) :
    ∃ F : ℕ → ℕ, Computable F ∧
      ∀ (D : ℕ) (X : PG.B.Input), PG.inputDeg X ≤ D →
        ∃ hfin : (PG.V.EOptima X).Finite,
          ∑ Z ∈ hfin.toFinset, PG.B.deg Z ≤ F D := by
  refine ⟨PG.degreeBoundFn, PG.degreeBoundFn_computable, fun D X hD => ?_⟩
  let fp := PG.universalFiberPower D X hD
  let emb := PG.universalFiberPower_embed D X hD
  rcases (sec_2_3_fiber_power_common_section_proof fp).2 with ⟨hfinT, hdegT⟩
  have himgSub : emb '' (PG.V.EOptima X) ⊆ { W : fp.SubV | fp.isTarget W } := by
    rintro W ⟨Z, hZ, rfl⟩
    exact PG.universalFiberPower_target D X hD Z hZ
  have hfinImg : (emb '' (PG.V.EOptima X)).Finite := hfinT.subset himgSub
  have hfin : (PG.V.EOptima X).Finite := hfinImg.of_finite_image emb.injective.injOn
  refine ⟨hfin, ?_⟩
  have hSumEq : ∑ Z ∈ hfin.toFinset, PG.B.deg Z =
      ∑ W ∈ hfin.toFinset.map emb, fp.degV W := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun Z _ => (PG.universalFiberPower_deg D X hD Z).symm
  have hSubFin : hfin.toFinset.map emb ⊆ hfinT.toFinset := by
    intro W hW
    rcases Finset.mem_map.mp hW with ⟨Z, hZ, rfl⟩
    exact hfinT.mem_toFinset.mpr (PG.universalFiberPower_target D X hD Z (hfin.mem_toFinset.mp hZ))
  calc ∑ Z ∈ hfin.toFinset, PG.B.deg Z
      = ∑ W ∈ hfin.toFinset.map emb, fp.degV W := hSumEq
    _ ≤ ∑ W ∈ hfinT.toFinset, fp.degV W :=
        Finset.sum_le_sum_of_subset hSubFin
    _ ≤ ∑ T ∈ fp.optList, fp.degM T := hdegT
    _ ≤ PG.degreeBoundFn D := PG.degreeBoundFn_spec D X hD

/-! ## Lemma 5.1: Finiteness After Adjoining an Arbitrary Constant MHS -/

theorem lemma_5_1_constant_finiteness_proof (D : AdjoinConstantData) :
    ∃ hfin : (D.VC.EOptima D.X).Finite,
      ∑ Z ∈ hfin.toFinset, D.B.deg Z ≤ ∑ T ∈ D.optVList, D.degM T := by
  let fp : FiberPowerCoreData :=
    { SubV := D.B.Subvar
      OptM := D.OptV
      optList := D.optVList
      m := D.dC + 1
      t := 0
      slack := D.dC
      hm := by omega
      dimV := D.B.dim
      degV := D.B.deg
      one_le_degV := D.B.one_le_deg
      degM := D.degM
      dim0 := fun _ => 0
      dim0_le_t := fun _ _ => le_rfl
      captured := D.captured
      capture_deg_bound := D.capture_deg_bound
      isTarget := fun Z => D.VC.IsEOptimum D.X Z
      enlarge_of_uncaptured := fun L Z hL hZMem hZUncap => by
        rcases D.enlarge_to_V_opt L Z hL hZMem hZUncap with
          ⟨T, hT, dimT, dT_VC, dP_VC, dT_V, dP_V, hdim0, hd0, heV,
            hdTV1, hdTV2, hdPV1, hdPV2, hStep⟩
        refine ⟨T, hT, dimT, dT_VC, dP_VC, hdim0, hd0, ?_, hStep⟩
        linarith }
  exact (sec_2_3_fiber_power_common_section_proof fp).2

end MixedHodgeZP.Proofs
