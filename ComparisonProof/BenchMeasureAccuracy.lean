import ComparisonProof.BenchMeasureTV

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace HypersmoothCounterexamples.Comparisons

/-- Finite absolute continuity gives a uniform modulus on measurable sets. -/
theorem bench_ac_uniform {μ ν : Measure Cantor} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Set Cantor, MeasurableSet A → ν.real A ≤ δ → μ.real A ≤ ε := by
  let w (x : Cantor) := (μ.rnDeriv ν x).toReal
  have hw : Measurable w := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let S (n : ℕ) : Set Cantor := {x | (n : ℝ) < w x}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const hw
  have hMono : Antitone S := fun n m hnm _ hx => (by exact_mod_cast hnm : (n : ℝ) ≤ m).trans_lt hx
  have hEmpty : (⋂ n, S n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    obtain ⟨n : ℕ,hn⟩ := exists_nat_ge (w x)
    exact (not_lt_of_ge hn) (mem_iInter.mp hx n)
  have ht : Tendsto (fun n => μ (S n)) atTop (𝓝 0) := by
    simpa only [hEmpty, measure_empty] using tendsto_measure_iInter_atTop
      (μ := μ) (fun n => (hS n).nullMeasurableSet) hMono ⟨0,measure_ne_top _ _⟩
  have he : (0 : ℝ≥0∞) < ENNReal.ofReal (ε/2) := by simpa using (half_pos hε)
  obtain ⟨M,hM⟩ := ((tendsto_order.mp ht).2 _ he).exists
  have hTail : μ.real (S M) ≤ ε/2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hM.le
  let δ := ε / (2 * ((M : ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,fun A hA hsmall => ?_⟩
  have hT : MeasurableSet (A \ S M) := hA.diff (hS M)
  have hI : μ.real (A \ S M) = ∫ x in A \ S M, w x ∂ν := by
    rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hT,
      Measure.withDensity_rnDeriv_eq _ _ h]
  have hMain : μ.real (A \ S M) ≤ (M : ℝ) * ν.real A := by
    rw [hI]
    have hInt : IntegrableOn w (A \ S M) ν :=
      Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ _)
    calc
      _ ≤ ∫ _ in A \ S M, (M : ℝ) ∂ν := setIntegral_mono_on hInt
        (integrable_const _).integrableOn hT (fun x hx => le_of_not_gt hx.2)
      _ = ν.real (A \ S M) * (M : ℝ) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ν.real A * (M : ℝ) :=
        mul_le_mul_of_nonneg_right (measureReal_mono (μ := ν) diff_subset) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ν.real A := mul_comm _ _
  have hScaled : (M : ℝ) * δ ≤ ε/2 := by
    have heq : ((M : ℝ)+1) * δ = ε/2 := by dsimp [δ]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  have hs : A ⊆ (A \ S M) ∪ S M := by
    intro x hx
    by_cases h : x ∈ S M
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (by
    have hA' := hMain.trans ((mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)).trans hScaled)
    linarith))

end HypersmoothCounterexamples.Comparisons
