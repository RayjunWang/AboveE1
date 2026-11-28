import ComparisonProof.BenchTailPerturb
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private def SmallTail (I : Finset ℕ) (s : ℕ →₀ ℚ) : Prop :=
  VanishesOn I s ∧ ∀ i, |rationalVector s i| ≤ 1

private theorem overlap_open {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i)
    {s : ℕ →₀ ℚ} (hs : SmallTail I s) :
    ∃ V : Set UnitCube, IsOpen V ∧ V.Nonempty ∧
      ∀ h ∈ V, ∃ h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          cubeVector h = rationalVector s + cubeVector h' := by
  classical
  let V : Set UnitCube := Set.pi (↑I) W ∩
    ⋂ i ∈ s.support, {h | (h i).val - rationalVector s i ∈ Set.Ioo (-1 : ℝ) 1}
  have hVo : IsOpen V := (isOpen_set_pi I.finite_toSet (fun i _ => hW i)).inter
    (isOpen_biInter_finset fun i _ =>
      isOpen_Ioo.preimage (((continuous_apply i).comp continuous_cubeVector).sub continuous_const))
  have hS (i : ℕ) : -1 ≤ rationalVector s i ∧ rationalVector s i ≤ 1 :=
    abs_le.mp (hs.2 i)
  let h : UnitCube := fun i =>
    if i ∈ I then h₀ i else ⟨rationalVector s i / 2, by
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩⟩
  have hMem : h ∈ V := by
    constructor
    · intro i hi
      have hI := Finset.mem_coe.mp hi
      simpa [h, hI] using hh₀ i
    · simp only [mem_iInter, mem_setOf_eq]
      intro i hi
      have hI : i ∉ I := fun hm => (Finsupp.mem_support_iff.mp hi) (hs.1 i hm)
      rw [show (h i).val = rationalVector s i / 2 by simp [h, hI]]
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩
  refine ⟨V, hVo, ⟨h, hMem⟩, ?_⟩
  intro g hg
  have hgI (i : ℕ) : (g i).val - rationalVector s i ∈ Set.Icc (-1 : ℝ) 1 := by
    by_cases hi : i ∈ s.support
    · have hop := mem_iInter.mp (mem_iInter.mp hg.2 i) hi
      exact ⟨hop.1.le, hop.2.le⟩
    · simp [rationalVector, Finsupp.notMem_support_iff.mp hi, (g i).property]
  let g' : UnitCube := fun i => ⟨(g i).val - rationalVector s i, hgI i⟩
  refine ⟨g', hg.1, ?_, ?_⟩
  · intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : g' i = g i := Subtype.ext (by simp [g', rationalVector, hs.1 i hi'])
    exact heq ▸ hg.1 i hi
  · funext i
    change (g i).val = rationalVector s i + ((g i).val - rationalVector s i)
    ring

private theorem generic_overlap {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i) {D : Set RealSeq} (hD : D ∈ residual RealSeq) :
    ∀ᶠ x in residual RealSeq, ∀ s : ℕ →₀ ℚ, SmallTail I s →
      ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          x + cubeVector h ∈ D ∧ cubeVector h = rationalVector s + cubeVector h' := by
  letI : BaireSpace UnitCube := bench_unitCube_baire
  apply eventually_countable_forall.mpr
  intro s
  by_cases hs : SmallTail I s
  · obtain ⟨V, hVo, hVn, hV⟩ := overlap_open hW hh₀ hs
    have hSec : ∀ᶠ x in residual RealSeq,
        ∀ᶠ h in residual UnitCube, x + cubeVector h ∈ D :=
      bench_residual_sections
        (bench_preimage_residual continuous_cubeEndpoint isOpenMap_cubeEndpoint hD)
    filter_upwards [hSec] with x hx _
    obtain ⟨h, hhV, hhD⟩ := (dense_of_mem_residual hx).inter_open_nonempty V hVo hVn
    obtain ⟨h', hW₁, hW₂, heq⟩ := hV h hhV
    exact ⟨h, h', hW₁, hW₂, hhD, heq⟩
  · exact Filter.Eventually.of_forall (fun _ h => (hs h).elim)

/-- If a Borel map sends bounded perturbations to common futures, it cannot
keep an entire residual family in every finite-coordinate fiber unrelated. -/
theorem bench_boundedHom_tail_obstruction (d : ℕ)
    (f : RealSeq → Quadrant d → Cantor)
    (hf : Measurable f)
    (hHom : ∀ x y, BoundedDifference x y → ShiftRel d Cantor (f x) (f y))
    (hFar : ∀ K x, ∀ᶠ y in residual RealSeq,
      ¬ ShiftRel d Cantor (f x) (f (spliceTail K x y))) : False := by
  classical
  obtain ⟨D, hDG, hDd, hDf⟩ := bench_measurable_continuousOn_denseGdelta f hf
  have hD : D ∈ residual RealSeq := residual_of_dense_Gδ hDG hDd
  obtain ⟨U, V, x₀, h₀, a, b, hUo, hU₀, hVo, hV₀, hRect⟩ :=
    bench_cube_crop_rectangle f hHom hDG hDd hDf
  obtain ⟨I, W, hWo, hW₀, hWV⟩ := bench_open_cylinder hVo hV₀
  obtain ⟨J, Q, hQo, hQ₀, hQU⟩ := bench_open_cylinder hUo hU₀
  let K := I ∪ J
  have hGO := generic_overlap (I := I) hWo hW₀ hD
  have translated : ∀ᶠ x in residual RealSeq, ∀ t : ℕ →₀ ℚ,
      (x + rationalVector t ∈ D) ∧
      (∀ s : ℕ →₀ ℚ, SmallTail I s → ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          (x + rationalVector t) + cubeVector h ∈ D ∧
            cubeVector h = rationalVector s + cubeVector h') := by
    apply eventually_countable_forall.mpr
    intro t
    let e := Homeomorph.addRight (rationalVector t)
    exact bench_preimage_residual e.continuous e.isOpenMap (Filter.Eventually.and hD hGO)
  have hSplice : ∀ᶠ x in residual RealSeq,
      ∀ᶠ y in residual RealSeq, spliceTail K x y ∈ D :=
    bench_residual_sections (bench_preimage_residual
      (continuous_spliceTail K) (isOpenMap_spliceTail K) hD)
  let U' := Set.pi (↑J) Q
  have hU'o : IsOpen U' := isOpen_set_pi J.finite_toSet (fun i _ => hQo i)
  have hU'n : U'.Nonempty := ⟨x₀, fun i _ => hQ₀ i⟩
  obtain ⟨x, hxU, hxT, hxS⟩ :=
    (dense_of_mem_residual (translated.and hSplice)).inter_open_nonempty U' hU'o hU'n
  have hxD : x ∈ D := by simpa [rationalVector_zero] using (hxT 0).1
  have stay {t : ℕ →₀ ℚ} (ht : VanishesOn K t) : x + rationalVector t ∈ U := by
    apply hQU
    intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : (x + rationalVector t) i = x i := by
      simp [rationalVector, ht i (Finset.mem_union_right I hi')]
    rw [heq]
    exact hxU i hi
  have oneStep (t s : ℕ →₀ ℚ) (ht : VanishesOn K t) (hs : SmallTail K s) :
      forward a (f (x + rationalVector t)) =
        forward a (f (x + rationalVector (t + s))) := by
    have hsI : SmallTail I s :=
      ⟨fun i hi => hs.1 i (Finset.mem_union_left J hi), hs.2⟩
    obtain ⟨h, h', hhV, hh'V, hhD, heq⟩ := (hxT t).2 s hsI
    have hts : VanishesOn K (t + s) := by
      intro i hi
      simp [ht i hi, hs.1 i hi]
    have hEq : (x + rationalVector t) + cubeVector h =
        (x + rationalVector (t + s)) + cubeVector h' := by
      rw [heq, rationalVector_add]
      ac_rfl
    have hh'D : (x + rationalVector (t + s)) + cubeVector h' ∈ D := hEq ▸ hhD
    rw [hRect _ (stay ht) _ (hWV hhV) (hxT t).1 hhD,
      hRect _ (stay hts) _ (hWV hh'V) (hxT (t + s)).1 hh'D, hEq]
  have tailEqual (q : ℕ →₀ ℚ) (hq : VanishesOn K q) :
      forward a (f x) = forward a (f (x + rationalVector q)) := by
    obtain ⟨s, n, hs, hSmall, rfl⟩ := bench_rational_small_steps hq
    clear hq
    induction n with
    | zero => simp [rationalVector_zero]
    | succ n ih =>
      rw [succ_nsmul]
      exact ih.trans (oneStep _ _ (vanishesOn_nsmul hs n) ⟨hs, hSmall⟩)
  obtain ⟨y, hyD, hyFar⟩ := (dense_of_mem_residual
    (hxS.and (hFar K x))).nonempty
  let z := spliceTail K x y
  have hzD : z ∈ D := hyD
  have hClose : z ∈ closure {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} :=
    bench_rational_tail_closure K x z (fun i hi => by simp [z, spliceTail, hi])
  have hfClosed : IsClosed {z' : D | forward a (f z'.val) = forward a (f x)} :=
    isClosed_eq ((forward_continuous a).comp
      (continuousOn_iff_continuous_restrict.mp hDf)) continuous_const
  obtain ⟨B, hB, hBEq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hfClosed
  have hSub : {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} ⊆ B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Set.ext_iff.mp hBEq (⟨x + rationalVector q, (hxT q).1⟩ : D)).mpr
      (tailEqual q hq).symm
  have hzB := (closure_minimal hSub hB) hClose
  exact hyFar ⟨a, a, ((Set.ext_iff.mp hBEq (⟨z, hzD⟩ : D)).mp hzB).symm⟩

private noncomputable def radius (i : ℕ) : ℝ := ((1 : ℝ) / 2) ^ i

private theorem radius_pos (i : ℕ) : 0 < radius i := by unfold radius; positivity

private noncomputable def scaled (x : RealSeq) : RealSeq := fun i => radius i * x i

private noncomputable def scaling : RealSeq ≃ₜ RealSeq where
  toFun := scaled
  invFun x i := x i / radius i
  left_inv x := funext (fun i => by simp [scaled, (radius_pos i).ne'])
  right_inv x := funext (fun i => by
    change radius i * (x i / radius i) = x i
    field_simp [(radius_pos i).ne'])
  continuous_toFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (continuous_apply i).div_const _

private theorem scaled_splice (I : Finset ℕ) (x y : RealSeq) :
    scaled (spliceTail I x y) = spliceTail I (scaled x) (scaled y) := by
  funext i
  by_cases hi : i ∈ I <;> simp [scaled, spliceTail, Finset.piecewise, hi]

private theorem scaled_abs_diff (x y : RealSeq) (i : ℕ) :
    |scaled x i - scaled y i| = radius i * |x i - y i| := by
  rw [scaled, scaled, ← mul_sub, abs_mul, abs_of_pos (radius_pos i)]

private theorem bounded_of_null (x : RealSeq) (hx : Tendsto x atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ i, |x i| ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx 1 zero_lt_one)
  let s : ℝ := ∑ j ∈ Finset.range N, |x j|
  refine ⟨s + 1, fun i => ?_⟩
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hi : i < N
  · have hh : |x i| ≤ s := Finset.single_le_sum (f := fun j => |x j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hi)
    linarith
  · have hh : |x i| < 1 := by simpa [Real.dist_eq] using hN i (le_of_not_gt hi)
    linarith

theorem bench_modC0_implies_boundedDifference {x y : RealSeq} (h : ModC0 x y) :
    BoundedDifference x y := bounded_of_null (fun i => x i - y i) h

theorem bench_modLp_implies_boundedDifference {p : ℝ} (hp : 1 ≤ p)
    {x y : RealSeq} (h : ModLp p x y) : BoundedDifference x y := by
  obtain ⟨M, hM⟩ := bounded_of_null (fun i => |x i - y i| ^ p) h.tendsto_atTop_zero
  refine ⟨max M 1, fun i => ?_⟩
  by_cases hi : |x i - y i| ≤ 1
  · exact hi.trans (le_max_right _ _)
  · have hpow : |x i - y i| ≤ |x i - y i| ^ p := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hi) hp)
    have hMp : |x i - y i| ^ p ≤ M := (le_abs_self _).trans (hM i)
    exact hpow.trans (hMp.trans (le_max_left _ _))

private theorem scaled_modC0 {x y : RealSeq} (h : BoundedDifference x y) :
    ModC0 (scaled x) (scaled y) := by
  obtain ⟨M, hM⟩ := h
  have hR : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hRM : Tendsto (fun i => radius i * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hR.mul_const M
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ hRM
  intro i
  rw [Real.norm_eq_abs, scaled_abs_diff]
  exact mul_le_mul_of_nonneg_left (hM i) (radius_pos i).le

private theorem scaled_modLp {p : ℝ} (hp : 1 ≤ p)
    {x y : RealSeq} (h : BoundedDifference x y) : ModLp p (scaled x) (scaled y) := by
  obtain ⟨M, hM⟩ := h
  have hs : Summable (fun i => radius i * M ^ p) := summable_geometric_two.mul_right _
  apply Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (abs_nonneg _) _) _ hs
  intro i
  rw [scaled_abs_diff, Real.mul_rpow (radius_pos i).le (abs_nonneg _)]
  have hr₁ : radius i ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hrp : radius i ^ p ≤ radius i := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (radius_pos i) hr₁ hp
  exact mul_le_mul hrp (Real.rpow_le_rpow (abs_nonneg _) (hM i) (by linarith))
    (Real.rpow_nonneg (abs_nonneg _) _) (radius_pos i).le

theorem bench_geometricScaling_modL1 {x y : RealSeq} (h : BoundedDifference x y) :
    Summable (fun i => |((1 : ℝ) / 2) ^ i * x i - ((1 : ℝ) / 2) ^ i * y i|) := by
  simpa only [ModLp, scaled, radius, Real.rpow_one] using scaled_modLp le_rfl h

private theorem not_reduce_scaled {d : ℕ} {R : RealSeq → RealSeq → Prop}
    (hSmall : ∀ x y, BoundedDifference x y → R (scaled x) (scaled y))
    (hLarge : ∀ x y, R x y → BoundedDifference x y) :
    ¬ BorelReducible R (ShiftRel d Cantor) := by
  rintro ⟨f, hf, hr⟩
  apply bench_boundedHom_tail_obstruction d (f ∘ scaled) (hf.comp scaling.continuous.measurable)
  · intro x y h
    exact (hr _ _).mp (hSmall x y h)
  · intro I x
    have hGeneric := bench_preimage_residual scaling.continuous scaling.isOpenMap
      (bench_tail_generically_unbounded I (scaled x))
    filter_upwards [hGeneric] with y hy
    intro hed
    apply hy
    change BoundedDifference (scaled x) (spliceTail I (scaled x) (scaled y))
    rw [← scaled_splice]
    exact hLarge _ _ ((hr _ _).mpr hed)

theorem bench_modC0_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible ModC0 (ShiftRel d Cantor) :=
  not_reduce_scaled (fun _ _ => scaled_modC0) (fun _ _ => bench_modC0_implies_boundedDifference)

theorem bench_modLp_not_borelReducible_shift (d : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    ¬ BorelReducible (ModLp p) (ShiftRel d Cantor) :=
  not_reduce_scaled (fun _ _ => scaled_modLp hp) (fun _ _ => bench_modLp_implies_boundedDifference hp)

end HypersmoothCounterexamples.Comparisons

