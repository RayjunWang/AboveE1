import ComparisonProof.SlidesRationalDensity
import ComparisonProof.SlidesRank
import ComparisonProof.PeriodsRational

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

def rationalRows {D k : ℕ} (T : SlideMatrix D k) : Fin D → Fin k → ℚ :=
  fun i j => T i j

theorem slideMatReal_dot {D k : ℕ} (T : SlideMatrix D k) (x : Fin k → ℝ) (i : Fin D) :
    slideMatReal T x i = dotFinite (castRatVector (rationalRows T i)) x := by
  simp [slideMatReal,dotFinite,castRatVector,rationalRows]

theorem slideMatInt_cast_of_scale {D k : ℕ} (T : SlideMatrix D k) (x : Fin k → ℚ)
    (m : ℕ) (c : IntSite k) (hc : (m : ℚ) • x = rationalSite c) (i : Fin D) :
    (slideMatInt T c i : ℚ) = (m : ℚ) * dotFinite (rationalRows T i) x := by
  have hcz (j : Fin k) : (c j : ℚ) = m * x j := (congrFun hc j).symm
  simp only [slideMatInt,Int.cast_sum,Int.cast_mul,hcz,dotFinite,rationalRows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem exists_real_nonnegativeCoefficients {D k : ℕ} {T : SlideMatrix D k}
    (h : badSlideMatrix T) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatReal T c i := by
  rcases h with h | ⟨u,⟨c,rfl⟩,hu,hc⟩
  · have hKer : LinearMap.ker (slideLinearMap T) ≠ ⊥ :=
      fun hn => h (LinearMap.ker_eq_bot.mp hn)
    obtain ⟨c,hc,hne⟩ := (Submodule.ne_bot_iff _).mp hKer
    refine ⟨c,hne,fun i => ?_⟩
    have hzero : slideMatReal T c = 0 := LinearMap.mem_ker.mp hc
    simp [hzero]
  · refine ⟨c,fun h0 => hu ?_,hc⟩
    rw [h0]
    exact (slideLinearMap T).map_zero

theorem exists_integer_nonnegativeCoefficients {D k : ℕ} {T : SlideMatrix D k}
    (h : badSlideMatrix T) :
    ∃ c : IntSite k, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T c i := by
  classical
  obtain ⟨x,hx,hxT⟩ := exists_real_nonnegativeCoefficients h
  let zeros : Finset (Fin D) := Finset.univ.filter (fun i => slideMatReal T x i = 0)
  let pos : Finset (Fin D) := Finset.univ.filter (fun i => 0 < slideMatReal T x i)
  let U : Set (Fin k → ℝ) :=
    {0}ᶜ ∩ ⋂ i ∈ pos, {y | 0 < dotFinite (castRatVector (rationalRows T i)) y}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.inter <|
    isOpen_biInter_finset (fun i _ => isOpen_lt continuous_const (continuous_dotFinite _))
  have hxU : x ∈ U := by
    refine ⟨hx, mem_iInter₂.mpr fun i hi => ?_⟩
    simpa only [mem_setOf_eq, ← slideMatReal_dot] using (Finset.mem_filter.mp hi).2
  have hxKer (i : Fin D) (hi : i ∈ zeros) :
      dotFinite (castRatVector (rationalRows T i)) x = 0 := by
    rw [← slideMatReal_dot]
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨y,hyKer,hyU⟩ := exists_rationalSolution_in_open (rationalRows T) zeros hU hxKer hxU
  obtain ⟨m,hm,c,hc⟩ := exists_clearRationalSite y
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  refine ⟨c,fun hc0 => hyU.1 ?_,fun i => ?_⟩
  · have hy0 : y = 0 := by
      rw [hc0,rationalSite_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_left hmQ.ne'
    rw [hy0,mem_singleton_iff]
    funext j
    simp [castRatVector]
  · suffices hj : 0 ≤ dotFinite (rationalRows T i) y by
      have hiQ : 0 ≤ (slideMatInt T c i : ℚ) := by
        rw [slideMatInt_cast_of_scale T y m c hc]
        exact mul_nonneg hmQ.le hj
      exact_mod_cast hiQ
    by_cases hi : i ∈ zeros
    · simp [hyKer i hi]
    · have hpos : i ∈ pos := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,lt_of_le_of_ne (hxT i) ?_⟩
        exact fun hz => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.symm⟩)
      have hReal : 0 < dotFinite (castRatVector (rationalRows T i)) (castRatVector y) :=
        mem_iInter₂.mp hyU.2 i hpos
      rw [← cast_dotFinite] at hReal
      exact le_of_lt (by exact_mod_cast hReal)

end HypersmoothCounterexamples.Comparisons
