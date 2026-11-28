import ComparisonProof.CountableSelection
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HypersmoothCounterexamples.Comparisons

theorem cropImage_measurable {I X Y : Type*} [Countable I] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] (F : I → X → Y) (hF : ∀ i, Measurable (F i)) :
    MeasurableSet {p : Y × X | ∃ i, F i p.2 = p.1} := by
  have e : {p : Y × X | ∃ i, F i p.2 = p.1} = ⋃ i, {p : Y × X | F i p.2 = p.1} := by
    ext p
    simp
  rw [e]
  exact MeasurableSet.iUnion fun i => measurableSet_eq_fun ((hF i).comp measurable_snd) measurable_fst

/-- Combine countably many crop maps into one joint law. The conditional
kernel is supported on their common family of fibers almost everywhere,
simultaneously for the pullback along each crop. -/
theorem exists_conditional_cropKernel {I X Y : Type*} [Countable I] [Nonempty I]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : I → X → Y) (hF : ∀ i, Measurable (F i)) :
    ∃ κ : Kernel Y X, IsMarkovKernel κ ∧
      ∀ᵐ x ∂μ, ∀ i, ∀ᵐ z ∂κ (F i x), ∃ j, F j z = F i x := by
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let γ : Measure ℕ := Measure.sum fun n => ((2 : ℝ≥0∞)⁻¹)^n • Measure.dirac n
  letI : IsFiniteMeasure γ := ⟨by
    change Measure.sum (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹)^n • Measure.dirac n) Set.univ < ∞
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp⟩
  let toY (p : ℕ × X) := F (e p.1) p.2
  let pair (p : ℕ × X) := (toY p, p.2)
  have hToY : Measurable toY := by
    change Measurable (fun p : ℕ × X => (fun n => F (e n) p.2) p.1)
    apply measurable_countable_eval (f := fun p : ℕ × X => fun n => F (e n) p.2)
    · exact measurable_pi_lambda _ fun n => (hF (e n)).comp measurable_snd
    · exact measurable_fst
  have hPair : Measurable pair := hToY.prodMk measurable_snd
  let ν := γ.prod μ
  let ρ := ν.map pair
  letI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let κ := ρ.condKernel
  have hk : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel ρ.condKernel)
  let J : Set (Y × X) := {p | ∃ i, F i p.2 = p.1}
  have hJ : MeasurableSet J := cropImage_measurable F hF
  have hJae : ∀ᵐ p ∂ρ, p ∈ J :=
    (ae_map_iff hPair.aemeasurable hJ).mpr (Filter.Eventually.of_forall fun p => ⟨e p.1, rfl⟩)
  have ha : ∀ᵐ y ∂ρ.fst, ∀ᵐ x ∂κ y, (y, x) ∈ J := by
    apply Measure.ae_ae_of_ae_compProd
    change ∀ᵐ p ∂ρ.fst ⊗ₘ ρ.condKernel, p ∈ J
    rw [ρ.disintegrate ρ.condKernel]
    exact hJae
  let U : Set Y := {y | ∀ᵐ x ∂κ y, (y, x) ∈ J}
  have hUm : MeasurableSet U := by
    have hu : U = {y | κ y (Prod.mk y ⁻¹' Jᶜ) = 0} := by
      ext y
      simp [U, measure_eq_zero_iff_ae_notMem]
    rw [hu]
    exact (measurableSet_singleton 0).preimage (Kernel.measurable_kernel_prodMk_left hJ.compl)
  have hUzero : ρ.fst Uᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr (ha.mono fun _ h => by simpa [U] using h)
  have mapY : ρ.fst = ν.map toY := by
    change (ν.map pair).map Prod.fst = ν.map toY
    rw [Measure.map_map measurable_fst hPair]
    rfl
  refine ⟨κ, hk, ae_all_iff.mpr fun i => ?_⟩
  obtain ⟨n, hn⟩ := he i
  let bad : Set X := (F i) ⁻¹' Uᶜ
  have sub : ({n} : Set ℕ) ×ˢ bad ⊆ toY ⁻¹' Uᶜ := by
    rintro ⟨m, x⟩ ⟨hm, hx⟩
    have eq : m = n := hm
    simpa [eq, toY, hn] using hx
  have ne : γ {n} ≠ 0 := by
    change Measure.sum (fun i : ℕ => ((2 : ℝ≥0∞)⁻¹)^i • Measure.dirac i) {n} ≠ 0
    rw [Measure.sum_smul_dirac_singleton]
    exact pow_ne_zero _ (by simp)
  have heq : γ {n} * μ bad = 0 := by
    rw [mapY, Measure.map_apply hToY hUm.compl] at hUzero
    exact le_antisymm (calc
      _ = ν (({n} : Set ℕ) ×ˢ bad) := (Measure.prod_prod _ _).symm
      _ ≤ ν (toY ⁻¹' Uᶜ) := measure_mono sub
      _ = 0 := hUzero) bot_le
  have hnz : μ bad = 0 := (mul_eq_zero.mp heq).resolve_left ne
  exact (measure_eq_zero_iff_ae_notMem.mp hnz).mono fun x hx => by
    have hx' : F i x ∈ U := by simpa [bad] using hx
    exact hx'

end HypersmoothCounterexamples.Comparisons
