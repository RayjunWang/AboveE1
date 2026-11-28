import ComparisonProof.BenchCountableFiber
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Separation.Profinite

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal symmDiff

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchMeasureTVProba := ProbabilityMeasure Cantor
private abbrev BenchMeasureTVRows := ℕ → Cantor

theorem bench_cantor_clopens_countable : Countable (Clopens Cantor) := by
  classical
  have h (s : Clopens Cantor) : ∃ t : Finset (countableBasis Cantor),
      s.1 = (Subtype.val '' (t : Set (countableBasis Cantor))).sUnion :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
      (isBasis_countableBasis Cantor) s.1 s.2.1.isCompact s.2.2
  let code (s : Clopens Cantor) := (h s).choose
  have hInj : Injective code := by
    intro s t (he : (h s).choose = (h t).choose)
    ext1
    change s.carrier = t.carrier
    rw [(h s).choose_spec, (h t).choose_spec, he]
  exact hInj.countable

def TVClose (ε : ℝ) (μ ν : BenchMeasureTVProba) : Prop :=
  ∀ C : Clopens Cantor, |μ.toMeasure.real C - ν.toMeasure.real C| ≤ ε

theorem tvClose_measurable {X : Type*} [MeasurableSpace X] {f g : X → BenchMeasureTVProba}
    (hf : Measurable f) (hg : Measurable g) (ε : ℝ) :
    MeasurableSet {x | TVClose ε (f x) (g x)} := by
  letI : Countable (Clopens Cantor) := bench_cantor_clopens_countable
  simp only [TVClose, setOf_forall]
  refine MeasurableSet.iInter fun C => measurableSet_le ?_ measurable_const
  have h (k : X → BenchMeasureTVProba) (hk : Measurable k) :
    Measurable (fun x => (k x).toMeasure.real C) :=
    ((Measure.measurable_coe C.isClopen.isOpen.measurableSet).comp
      (measurable_subtype_coe.comp hk)).ennreal_toReal
  exact continuous_abs.measurable.comp ((h f hf).sub (h g hg))

theorem tvClose_symm {ε : ℝ} {μ ν : BenchMeasureTVProba} (h : TVClose ε μ ν) : TVClose ε ν μ :=
  fun C => by rw [abs_sub_comm (ν.toMeasure.real C) (μ.toMeasure.real C)]; exact h C

theorem tvClose_triangle {ε δ : ℝ} {μ ν υ : BenchMeasureTVProba}
    (h : TVClose ε μ ν) (h' : TVClose δ ν υ) : TVClose (ε+δ) μ υ :=
  fun C => (abs_sub_le _ _ _).trans (add_le_add (h C) (h' C))

private theorem cantor_clopen_approx (μ : Measure Cantor) [IsFiniteMeasure μ]
    {S : Set Cantor} (hS : MeasurableSet S) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Clopens Cantor, μ (S ∆ C) < ε := by
  have hhalf : ε/2 ≠ 0 := by simp [hε]
  obtain ⟨A,hAS,hAc,hAm⟩ := hS.exists_isCompact_diff_lt (measure_ne_top μ S) hhalf
  obtain ⟨B,hSB,hBo,_,hBm⟩ := hS.exists_isOpen_diff_lt (measure_ne_top μ S) hhalf
  obtain ⟨C,hCc,hAC,hCB⟩ := exists_clopen_of_closed_subset_open hAc.isClosed hBo
    (hAS.trans hSB)
  refine ⟨⟨C,hCc⟩, ?_⟩
  have hh : S ∆ C ⊆ (S \ A) ∪ (B \ S) := by
    rintro x (⟨hxS,hxC⟩ | ⟨hxC,hxS⟩)
    · exact Or.inl ⟨hxS, fun hxA => hxC (hAC hxA)⟩
    · exact Or.inr ⟨hCB hxC,hxS⟩
  apply (measure_mono hh).trans_lt ((measure_union_le _ _).trans_lt ?_)
  exact (ENNReal.add_lt_add hAm hBm).trans_le (by rw [ENNReal.add_halves])

theorem tvClose_apply_measurable {ε : ℝ} {μ ν : BenchMeasureTVProba} (h : TVClose ε μ ν)
    {A : Set Cantor} (hA : MeasurableSet A) :
    |μ.toMeasure.real A - ν.toMeasure.real A| ≤ ε := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let η := μ.toMeasure + ν.toMeasure
  have hd : ENNReal.ofReal (δ/2) ≠ 0 := by simp [show 0 < δ/2 by positivity]
  obtain ⟨C,hC⟩ := cantor_clopen_approx η hA hd
  have hCmeas : MeasurableSet (C : Set Cantor) := C.isClopen.isOpen.measurableSet
  have hc₀ : μ.toMeasure.real (A ∆ C) ≤ δ/2 := by
    rw [measureReal_def]
    have hl : μ.toMeasure (A ∆ C) ≤ η (A ∆ C) := by
      simp only [η, Measure.add_apply, le_self_add]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hl.trans hC.le))
  have hc₁ : ν.toMeasure.real (A ∆ C) ≤ δ/2 := by
    rw [measureReal_def]
    have hl : ν.toMeasure (A ∆ C) ≤ η (A ∆ C) := by
      simp only [η, Measure.add_apply, le_add_self]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hl.trans hC.le))
  have hu := (abs_measureReal_sub_le_measureReal_symmDiff (μ := μ.toMeasure)
    hA.nullMeasurableSet hCmeas.nullMeasurableSet).trans hc₀
  have hv := (abs_measureReal_sub_le_measureReal_symmDiff (μ := ν.toMeasure)
    hA.nullMeasurableSet hCmeas.nullMeasurableSet).trans hc₁
  have ht := (abs_sub_le (μ.toMeasure.real A) (μ.toMeasure.real C) (ν.toMeasure.real A)).trans
    (add_le_add_right (abs_sub_le (μ.toMeasure.real C) (ν.toMeasure.real C)
      (ν.toMeasure.real A)) _)
  rw [abs_sub_comm (ν.toMeasure.real C) (ν.toMeasure.real A)] at ht
  linarith [h C]

private noncomputable def rnLp (ν μ : BenchMeasureTVProba) : Lp ℝ 1 ν.toMeasure :=
  (memLp_one_iff_integrable.mpr (integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (ν := ν.toMeasure) (measure_ne_top μ.toMeasure univ)))).toLp
      (fun x => (μ.toMeasure.rnDeriv ν.toMeasure x).toReal)

private theorem integral_rnLp (ν μ : BenchMeasureTVProba) (h : μ.toMeasure ≪ ν.toMeasure)
    {A : Set Cantor} (hA : MeasurableSet A) :
    ∫ x in A, rnLp ν μ x ∂ν.toMeasure = μ.toMeasure.real A := by
  unfold rnLp
  rw [setIntegral_congr_ae hA ((MemLp.coeFn_toLp _).mono fun _ hx _ => hx)]
  rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hA,
    Measure.withDensity_rnDeriv_eq _ _ h]

private theorem tvClose_of_rnDist (ν μ ξ : BenchMeasureTVProba)
    (hμ : μ.toMeasure ≪ ν.toMeasure) (hξ : ξ.toMeasure ≪ ν.toMeasure) :
    TVClose (dist (rnLp ν μ) (rnLp ν ξ)) μ ξ := by
  intro A
  have hA : MeasurableSet (A : Set Cantor) := A.isClopen.isOpen.measurableSet
  rw [← integral_rnLp ν μ hμ hA, ← integral_rnLp ν ξ hξ hA, dist_eq_norm,
    L1.norm_eq_integral_norm]
  have hSum : ∫ x in A, (rnLp ν μ - rnLp ν ξ) x ∂ν.toMeasure =
      (∫ x in A, rnLp ν μ x ∂ν.toMeasure) - ∫ x in A, rnLp ν ξ x ∂ν.toMeasure := by
    have hEq := Lp.coeFn_sub (rnLp ν μ) (rnLp ν ξ)
    rw [setIntegral_congr_ae hA (hEq.mono fun _ hx _ => hx)]
    change (∫ x in (A : Set Cantor), rnLp ν μ x - rnLp ν ξ x ∂ν.toMeasure) = _
    exact integral_sub (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn
  rw [← hSum, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (L1.integrable_coeFn _).norm (Eventually.of_forall (fun _ => norm_nonneg _)))

/-- Measurable images in one absolute-continuity class admit countable
measurable covers by sets of arbitrarily small total variation diameter. -/
theorem tvClose_countable_cover {X : Type*} [MeasurableSpace X] [Nonempty X]
    (f : X → BenchMeasureTVProba) (hf : Measurable f) (ν : BenchMeasureTVProba)
    (hν : ∀ x, (f x).toMeasure ≪ ν.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set X, (∀ i, MeasurableSet (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      ∀ i x y, x ∈ V i → y ∈ V i → TVClose ε (f x) (f y) := by
  classical
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let k := rnLp ν ∘ f
  letI : Nonempty (range k) := ⟨⟨k (Classical.choice ‹Nonempty X›),mem_range_self _⟩⟩
  obtain ⟨q, hq⟩ := exists_dense_seq (range k)
  have hName (i : ℕ) : ∃ x, k x = (q i).val := (q i).property
  choose c hc using hName
  let V (i : ℕ) : Set X := {x | TVClose (ε/2) (f x) (f (c i))}
  refine ⟨V, fun _ => tvClose_measurable hf measurable_const _, ?_, ?_⟩
  · intro x
    let s : range k := ⟨k x,mem_range_self x⟩
    obtain ⟨u, hu, ⟨i,rfl⟩⟩ := hq.inter_open_nonempty (Metric.ball s (ε/2))
      Metric.isOpen_ball ⟨s,Metric.mem_ball_self (by positivity)⟩
    have hd : dist (k x) (k (c i)) ≤ ε/2 := by
      rw [hc i]
      rw [dist_comm]
      exact (show dist (q i) s < ε/2 from hu).le
    exact ⟨i, fun A => (tvClose_of_rnDist ν _ _ (hν x) (hν (c i)) A).trans hd⟩
  · intro i x y hx hy
    have h := tvClose_triangle hx (tvClose_symm hy)
    convert h using 1
    ring

end HypersmoothCounterexamples.Comparisons
