import ComparisonProof.AffineChartPivot
import ComparisonProof.PeriodsRational

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem integralScale_of_rationalOrthant {D : ℕ} (x : Fin D → ℚ) (hx : ∀ i, 0 ≤ x i) :
    ∃ (n : ℕ) (p : Quadrant D), 0 < n ∧ realSite p = (n : ℝ) • castRatVector x := by
  obtain ⟨n, hn, z, hz⟩ := exists_clearRationalSite x
  refine ⟨n, fun i => (z i).toNat, hn, ?_⟩
  funext i
  have eq := congrFun hz i
  change (n : ℚ) * x i = (z i : ℚ) at eq
  have hp : (0 : ℤ) ≤ z i := by
    have h : (0 : ℚ) ≤ (z i : ℚ) := by
      rw [← eq]
      exact mul_nonneg (Nat.cast_nonneg _) (hx i)
    exact_mod_cast h
  have e : (n : ℝ) * (x i : ℝ) = (z i : ℝ) := by
    exact_mod_cast eq
  have eNat : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hp
  change ((z i).toNat : ℝ) = (n : ℝ) * (x i : ℝ)
  rw [e]
  exact_mod_cast eNat

theorem integralChart_of_columns {D r : ℕ} (b : Fin r → Fin D → ℚ)
    (hNonneg : ∀ j i, 0 ≤ b j i) :
    ∃ (W : Matrix (Fin D) (Fin r) ℕ) (N : Fin r → ℕ),
      (∀ j, 0 < N j) ∧ (∀ j i, (W i j : ℝ) = (N j : ℝ) * (b j i : ℝ)) ∧
      ∀ c : Fin r → ℝ, realChart W c =
        rationalConeBlend (fun j => castRatVector (b j)) (fun j => (N j : ℝ) * c j) := by
  choose N q hN hq using fun j => integralScale_of_rationalOrthant (b j) (hNonneg j)
  let W : Matrix (Fin D) (Fin r) ℕ := fun i j => q j i
  have hW (j : Fin r) (i : Fin D) : (W i j : ℝ) = (N j : ℝ) * (b j i : ℝ) :=
    congrFun (hq j) i
  refine ⟨W, N, hN, hW, ?_⟩
  intro c
  funext i
  rw [realChart_apply_sum]
  simp only [rationalConeBlend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castRatVector]
  apply Finset.sum_congr rfl
  intro j _
  rw [hW]
  ring

theorem integralChart_of_basisCone {D r : ℕ} (b : Fin r → Fin D → ℚ) (j₀ : Fin r)
    (hPos : ∀ i, 0 < b j₀ i) (hB : ∀ j i, 0 ≤ b j i)
    (hInd : LinearIndependent ℝ (fun j => castRatVector (b j))) :
    ∃ W : Matrix (Fin D) (Fin r) ℕ,
      Function.Injective (realChart W) ∧
      Set.range (realChart W) = (Submodule.span ℝ (Set.range (fun j => castRatVector (b j))) :
        Set (Fin D → ℝ)) ∧
      (∀ i, ∃ j, 0 < W i j) ∧
      (∀ c : Fin r → ℝ, (∀ j, 0 ≤ c j) → ∃ c' : Fin r → ℝ, (∀ j, 0 ≤ c' j) ∧
        realChart W c' = rationalConeBlend (fun j => castRatVector (b j)) c) ∧
      ∃ c : Fin r → ℝ, (∀ j, 0 < c j) ∧ realChart W c = castRatVector (b j₀) := by
  obtain ⟨w, hwNonneg, hwPos, hwInd, hwRange, hwCover, c₀, hc₀, hc₀repr⟩ :=
    exists_positive_pivotCone b j₀ hPos hB hInd
  obtain ⟨W, N, hN, hW, hre⟩ := integralChart_of_columns w hwNonneg
  have hNReal (j : Fin r) : 0 < (N j : ℝ) := by exact_mod_cast hN j
  have hFunc : Function.Injective (rationalConeBlend (fun j => castRatVector (w j))) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hwInd
  have divide (v : Fin r → ℝ) :
      realChart W (fun j => v j / (N j : ℝ)) =
        rationalConeBlend (fun j => castRatVector (w j)) v := by
    rw [hre]
    congr 1
    funext j
    have ne := (hNReal j).ne'
    field_simp
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rw [hre, hre] at h
    have he := hFunc h
    funext j
    exact (mul_right_inj' (hNReal j).ne').mp (congrFun he j)
  · rw [← rationalConeBlend_range, ← hwRange]
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨fun j => (N j : ℝ) * c j, (hre c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun j => c j / (N j : ℝ), divide c⟩
  · intro i
    refine ⟨j₀, ?_⟩
    have h : (0 : ℝ) < (W i j₀ : ℝ) := by
      rw [hW]
      exact mul_pos (hNReal _) (by exact_mod_cast hwPos i)
    exact_mod_cast h
  · intro c hc
    obtain ⟨v, hv, hvrepr⟩ := hwCover c hc
    exact ⟨fun j => v j / (N j : ℝ), fun j => div_nonneg (hv j) (hNReal j).le,
      (divide v).trans hvrepr⟩
  · exact ⟨fun j => c₀ j / (N j : ℝ), fun j => div_pos (hc₀ j) (hNReal j),
      (divide c₀).trans hc₀repr⟩

end HypersmoothCounterexamples.Comparisons
