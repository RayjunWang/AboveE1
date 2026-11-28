import ComparisonProof.AffineChartBasis

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem rationalConeBlend_range {D r : ℕ} (v : Fin r → Fin D → ℝ) :
    Set.range (rationalConeBlend v) = (Submodule.span ℝ (Set.range v) : Set (Fin D → ℝ)) := by
  ext x
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).symm

noncomputable def pivotConeColumn {D r : ℕ} (b : Fin r → Fin D → ℚ)
    (j₀ : Fin r) (N : ℕ) (j : Fin r) : Fin D → ℚ :=
  if j = j₀ then (N : ℚ) • b j₀ - ∑ k ∈ Finset.univ.erase j₀, b k else b j

def pivotConeCoordinates {r : ℕ} (j₀ : Fin r) (N : ℕ) (x : Fin r → ℝ) (j : Fin r) : ℝ :=
  if j = j₀ then (N : ℝ) * x j₀ else x j - x j₀

noncomputable def pivotConeInverse {r : ℕ} (j₀ : Fin r) (N : ℕ) (x : Fin r → ℝ) (j : Fin r) : ℝ :=
  if j = j₀ then x j₀ / N else x j + x j₀ / N

theorem pivotConeCoordinates_inverse {r : ℕ} (j₀ : Fin r) (N : ℕ) (hN : 0 < N) (x : Fin r → ℝ) :
    pivotConeCoordinates j₀ N (pivotConeInverse j₀ N x) = x := by
  funext j
  by_cases hj : j = j₀
  · subst j
    simp only [pivotConeCoordinates, pivotConeInverse, if_true]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  · simp [pivotConeCoordinates, pivotConeInverse, hj]

theorem pivotConeCoordinates_injective {r : ℕ} (j₀ : Fin r) (N : ℕ) (hN : 0 < N) :
    Function.Injective (pivotConeCoordinates j₀ N) := by
  intro x y h
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have eq₀ : x j₀ = y j₀ := by
    have he := congrFun h j₀
    simp only [pivotConeCoordinates, if_true] at he
    exact (mul_right_inj' hn).mp he
  funext j
  by_cases hj : j = j₀
  · simpa [hj] using eq₀
  · have he := congrFun h j
    simp only [pivotConeCoordinates, if_neg hj, eq₀] at he
    exact sub_left_inj.mp he

theorem pivotCone_blend {D r : ℕ} (b : Fin r → Fin D → ℚ) (j₀ : Fin r) (N : ℕ)
    (c : Fin r → ℝ) :
    rationalConeBlend (fun j => castRatVector (pivotConeColumn b j₀ N j)) c =
      rationalConeBlend (fun j => castRatVector (b j)) (pivotConeCoordinates j₀ N c) := by
  classical
  funext i
  let value (j : Fin r) : ℝ := (b j i : ℝ)
  let other := Finset.univ.erase j₀
  have hpivot : castRatVector (pivotConeColumn b j₀ N j₀) i =
      (N : ℝ) * value j₀ - ∑ j ∈ other, value j := by
    simp [pivotConeColumn, castRatVector, Finset.sum_apply, Rat.cast_sum, value, other]
  have hOld : (∑ j ∈ other, c j * castRatVector (pivotConeColumn b j₀ N j) i) =
      ∑ j ∈ other, c j * value j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [pivotConeColumn, (Finset.mem_erase.mp hj).1, castRatVector, value]
  have hNew : (∑ j ∈ other, pivotConeCoordinates j₀ N c j * value j) =
      (∑ j ∈ other, c j * value j) - c j₀ * ∑ j ∈ other, value j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [pivotConeCoordinates, (Finset.mem_erase.mp hj).1, sub_mul]
  simp only [rationalConeBlend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
  change (∑ j ∈ other, c j * castRatVector (pivotConeColumn b j₀ N j) i) +
    c j₀ * castRatVector (pivotConeColumn b j₀ N j₀) i =
    (∑ j ∈ other, pivotConeCoordinates j₀ N c j * value j) + pivotConeCoordinates j₀ N c j₀ * value j₀
  rw [hOld, hNew, hpivot]
  simp only [pivotConeCoordinates, if_true]
  ring

theorem rationalConeBlend_single {D r : ℕ} (b : Fin r → Fin D → ℝ) (j : Fin r) :
    rationalConeBlend b (Pi.single j 1) = b j := by
  classical
  unfold rationalConeBlend
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Move the pivot within the orthant so the old pivot has strictly positive chart coordinates. -/
theorem exists_positive_pivotCone {D r : ℕ} (b : Fin r → Fin D → ℚ) (j₀ : Fin r)
    (hPos : ∀ i, 0 < b j₀ i) (hB : ∀ j i, 0 ≤ b j i)
    (hInd : LinearIndependent ℝ (fun j => castRatVector (b j))) :
    ∃ w : Fin r → Fin D → ℚ,
      (∀ j i, 0 ≤ w j i) ∧ (∀ i, 0 < w j₀ i) ∧
      LinearIndependent ℝ (fun j => castRatVector (w j)) ∧
      Set.range (rationalConeBlend (fun j => castRatVector (w j))) =
        Set.range (rationalConeBlend (fun j => castRatVector (b j))) ∧
      (∀ c : Fin r → ℝ, (∀ j, 0 ≤ c j) → ∃ c' : Fin r → ℝ, (∀ j, 0 ≤ c' j) ∧
        rationalConeBlend (fun j => castRatVector (w j)) c' =
        rationalConeBlend (fun j => castRatVector (b j)) c) ∧
      ∃ c : Fin r → ℝ, (∀ j, 0 < c j) ∧
        rationalConeBlend (fun j => castRatVector (w j)) c = castRatVector (b j₀) := by
  classical
  let rest (i : Fin D) : ℚ := ∑ j ∈ Finset.univ.erase j₀, b j i
  have large (i : Fin D) : ∃ M : ℕ, rest i + 1 ≤ (M : ℚ) * b j₀ i := by
    obtain ⟨M, hM⟩ := exists_nat_ge ((rest i + 1) / b j₀ i)
    exact ⟨M, (div_le_iff₀ (hPos i)).mp hM⟩
  choose M hM using large
  let N := Finset.univ.sup M + 1
  have hN : 0 < N := Nat.zero_lt_succ _
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  let w := pivotConeColumn b j₀ N
  have hPivot (i : Fin D) : 0 < w j₀ i := by
    have hi : M i ≤ N := (Finset.le_sup (f := M) (Finset.mem_univ i)).trans (Nat.le_succ _)
    have hcast : (M i : ℚ) ≤ (N : ℚ) := by exact_mod_cast hi
    have hp := (hM i).trans (mul_le_mul_of_nonneg_right hcast (hPos i).le)
    change 0 < pivotConeColumn b j₀ N j₀ i
    simp only [pivotConeColumn, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    change 0 < (N : ℚ) * b j₀ i - rest i
    linarith
  refine ⟨w, ?_, hPivot, ?_, ?_, ?_, ?_⟩
  · intro j i
    by_cases h : j = j₀
    · exact (h ▸ hPivot i).le
    · simpa [w, pivotConeColumn, h] using hB j i
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hdep : rationalConeBlend (fun j => castRatVector (b j)) (pivotConeCoordinates j₀ N c) = 0 := by
      rw [← pivotCone_blend]
      exact hc
    have hzero : pivotConeCoordinates j₀ N c = pivotConeCoordinates j₀ N 0 := by
      funext t
      rw [Fintype.linearIndependent_iff.mp hInd _ hdep t]
      by_cases ht : t = j₀ <;> simp [pivotConeCoordinates, ht]
    have e := congrFun (pivotConeCoordinates_injective j₀ N hN hzero) j
    exact e
  · ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨pivotConeCoordinates j₀ N c, (pivotCone_blend b j₀ N c).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨pivotConeInverse j₀ N c, ?_⟩
      rw [show w = pivotConeColumn b j₀ N from rfl, pivotCone_blend, pivotConeCoordinates_inverse j₀ N hN]
  · intro c hc
    refine ⟨pivotConeInverse j₀ N c, ?_, ?_⟩
    · intro j
      by_cases hj : j = j₀
      · simpa [pivotConeInverse, hj] using div_nonneg (hc j₀) hNreal.le
      · simpa [pivotConeInverse, hj] using add_nonneg (hc j) (div_nonneg (hc j₀) hNreal.le)
    · rw [show w = pivotConeColumn b j₀ N from rfl, pivotCone_blend, pivotConeCoordinates_inverse j₀ N hN]
  · let c : Fin r → ℝ := Pi.single j₀ 1
    refine ⟨pivotConeInverse j₀ N c, ?_, ?_⟩
    · intro j
      by_cases hj : j = j₀
      · simp [pivotConeInverse, c, hj, hNreal]
      · simp [pivotConeInverse, c, hj, hNreal]
    · rw [show w = pivotConeColumn b j₀ N from rfl, pivotCone_blend,
        pivotConeCoordinates_inverse j₀ N hN, rationalConeBlend_single]

end HypersmoothCounterexamples.Comparisons
