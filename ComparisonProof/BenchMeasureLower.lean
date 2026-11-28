import ComparisonProof.BenchOtherArrows
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Set Function MeasureTheory
open scoped ENNReal

namespace HypersmoothCounterexamples.Comparisons

private noncomputable def atomWeight (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-1 - (n : ℤ))

private theorem atomWeight_pos (n : ℕ) : 0 < atomWeight n := by
  unfold atomWeight
  exact ENNReal.zpow_pos (by norm_num) (by norm_num) _

private noncomputable def atomLaw (x : ℕ → Cantor) : Measure Cantor :=
  Measure.sum fun n : ℕ => atomWeight n • Measure.dirac (x n)

private theorem atomLaw_probability (x : ℕ → Cantor) : IsProbabilityMeasure (atomLaw x) := by
  refine ⟨?_⟩
  rw [atomLaw, Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one] using
    ENNReal.tsum_two_zpow_neg_add_one

private theorem atomLaw_measurable : Measurable atomLaw := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [atomLaw, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
  exact Measurable.tsum (fun n => measurable_const.mul
    ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_pi_apply n))))

private theorem atomLaw_null_iff (x : ℕ → Cantor) {A : Set Cantor} (hA : MeasurableSet A) :
    atomLaw x A = 0 ↔ ∀ n : ℕ, x n ∉ A := by
  classical
  rw [atomLaw, Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  constructor
  · intro h n hn
    have hz := h n
    simp [hn, (atomWeight_pos n).ne'] at hz
  · intro h n
    simp [h n]

theorem bench_equalCountableSets_to_equivalentCantorMeasures :
    BorelReducible EqualCountableSets EquivalentCantorMeasures := by
  let code (x : ℕ → Cantor) : ProbabilityMeasure Cantor := ⟨atomLaw x, atomLaw_probability x⟩
  refine ⟨code, atomLaw_measurable.subtype_mk, fun x y => ?_⟩
  constructor
  · intro h
    have mono {q r : ℕ → Cantor} (h₀ : range q ⊆ range r) :
        (atomLaw q).AbsolutelyContinuous (atomLaw r) := by
      apply Measure.AbsolutelyContinuous.mk
      intro A hA hz
      rw [atomLaw_null_iff q hA]
      intro n hn
      obtain ⟨m,hm⟩ := h₀ (mem_range_self n)
      exact (atomLaw_null_iff r hA).mp hz m (hm ▸ hn)
    exact ⟨mono h.le, mono h.ge⟩
  · rintro ⟨hxy, hyx⟩
    have mono {q r : ℕ → Cantor} (h₀ : (atomLaw q).AbsolutelyContinuous (atomLaw r)) :
        range q ⊆ range r := by
      rintro _ ⟨n,rfl⟩
      by_contra hz
      have hR : atomLaw r {q n} = 0 := (atomLaw_null_iff r (measurableSet_singleton _)).mpr
        (fun m hm => hz ⟨m,hm⟩)
      exact ((atomLaw_null_iff q (measurableSet_singleton _)).mp (h₀ hR) n) (mem_singleton _)
    exact (mono hxy).antisymm (mono hyx)

theorem bench_equivalentCantorMeasures_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible EquivalentCantorMeasures (ShiftRel d Cantor) :=
  fun h => bench_e3_not_borelReducible_shift d
    (bench_E3_to_equalCountableSets.trans (bench_equalCountableSets_to_equivalentCantorMeasures.trans h))

end HypersmoothCounterexamples.Comparisons
