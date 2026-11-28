import ComparisonProof.BenchHarmonicBlocks
import ComparisonProof.BenchWeightedReverse

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)

private theorem clamp_lipschitz : LipschitzWith 1 clamp := by
  have hmin : LipschitzWith 1 (fun x : ℝ => min x 1) := by
    simpa only [one_mul, Function.comp_apply] using
      lipschitzWith_min.comp (LipschitzWith.prodMk_right (α := ℝ) (1 : ℝ))
  have hmax : LipschitzWith 1 (fun x : ℝ => max 0 x) := by
    simpa only [one_mul, Function.comp_apply] using
      lipschitzWith_max.comp (LipschitzWith.prodMk_left (β := ℝ) (0 : ℝ))
  simpa only [clamp, one_mul, Function.comp_apply] using hmax.comp hmin

private noncomputable def weight (i : ℕ) : ℝ := ((1 : ℝ)/2)^i

private noncomputable def clamped (x : RealSeq) (i : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨clamp (weight i * x i), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clamped_continuous : Continuous clamped := continuous_pi fun i =>
  (clamp_lipschitz.continuous.comp (continuous_const.mul (continuous_apply i))).subtype_mk _

private theorem clamped_small {x y : RealSeq} (h : BoundedDifference x y) :
    UnitL1 (clamped x) (clamped y) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _
    (bench_geometricScaling_modL1 h)
  intro i
  simpa only [clamped, Real.dist_eq, weight, NNReal.coe_one, one_mul] using
    (clamp_lipschitz.dist_le_mul (weight i * x i) (weight i * y i))

private theorem residual_clamped_large (K : Finset ℕ) (x : RealSeq) :
    ∀ᶠ y in residual RealSeq, ¬ UnitL1 (clamped x) (clamped (spliceTail K x y)) := by
  classical
  let far (y : RealSeq) (i : ℕ) : Prop :=
    1 / 4 < |(clamped x i).val - (clamped (spliceTail K x y) i).val|
  have hOne (N : ℕ) : ∀ᶠ y in residual RealSeq, ∃ i, N ≤ i ∧ far y i := by
    let W : Set RealSeq := {y | ∃ i, N ≤ i ∧ far y i}
    change W ∈ residual RealSeq
    apply residual_of_dense_open
    · have heq : W = ⋃ i : ℕ, ⋃ _ : N ≤ i, {y | far y i} := by ext y; simp [W]
      rw [heq]
      refine isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_lt continuous_const ?_
      exact (continuous_const.sub (continuous_subtype_val.comp
        ((continuous_apply i).comp (clamped_continuous.comp
          ((continuous_spliceTail K).comp (continuous_const.prodMk continuous_id)))))).abs
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hy⟩ := hVn
      let v : RealSeq := fun i =>
        if (clamped x i).val ≤ 1/2 then (weight i)⁻¹ else 0
      obtain ⟨J, hJ⟩ := exists_finset_piecewise_mem_of_mem_nhds (hVo.mem_nhds hy) v
      let i := (K ∪ J).sup id + N + 1
      have hi : i ∉ K ∪ J := fun h => by
        have hle : i ≤ (K ∪ J).sup id := Finset.le_sup (f := id) h
        omega
      have hK : i ∉ K := fun h => hi (Finset.mem_union_left J h)
      have hJ' : i ∉ J := fun h => hi (Finset.mem_union_right K h)
      refine ⟨J.piecewise y v, hJ, i, by dsimp [i]; omega, ?_⟩
      have hv : (spliceTail K x (J.piecewise y v)) i = v i := by
        simp [spliceTail, hK, hJ']
      change 1/4 < |(clamped x i).val - clamp (weight i * (spliceTail K x (J.piecewise y v)) i)|
      rw [hv]
      have hW : weight i ≠ 0 := by unfold weight; positivity
      have hx : (clamped x i).val ∈ Set.Icc (0:ℝ) 1 := (clamped x i).property
      by_cases h : (clamped x i).val ≤ 1/2
      · simp only [v, if_pos h, mul_inv_cancel₀ hW, clamp, min_self, max_eq_right zero_le_one]
        have hnon : (clamped x i).val - 1 ≤ 0 := sub_nonpos.mpr hx.2
        rw [abs_of_nonpos hnon]
        linarith
      · simp only [v, if_neg h, mul_zero, clamp, min_eq_left zero_le_one, max_self, sub_zero,
          abs_of_nonneg hx.1]
        linarith
  filter_upwards [eventually_countable_forall.mpr hOne] with y hy
  intro h
  have hLim := Metric.tendsto_nhds.mp h.tendsto_atTop_zero (1/4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLim
  obtain ⟨i, hi, hf⟩ := hy N
  have hval := hN i hi
  rw [Real.dist_eq, sub_zero, abs_abs] at hval
  exact (not_lt_of_ge hval.le) hf

theorem bench_unitL1_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible UnitL1 (ShiftRel d Cantor) := by
  rintro ⟨f, hf, hred⟩
  refine bench_boundedHom_tail_obstruction d (f ∘ clamped)
    (hf.comp clamped_continuous.measurable) ?_ ?_
  · intro x y h
    exact (hred _ _).mp (clamped_small h)
  · intro I x
    filter_upwards [residual_clamped_large I x] with y hy
    exact fun h => hy ((hred _ _).mpr h)

theorem bench_E2_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible SummableSymmetricDifference (ShiftRel d Cantor) :=
  fun h => bench_unitL1_not_borelReducible_shift d (bench_unitL1_borelReducible_E2.trans h)

end HypersmoothCounterexamples.Comparisons
