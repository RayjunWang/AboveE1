import ComparisonProof.AffineChartSubsequence
import ComparisonProof.SlidesRationalDensity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem castRatVector_add {d : ℕ} (x y : Fin d → ℚ) :
    castRatVector (x + y) = castRatVector x + castRatVector y := by
  funext i
  exact Rat.cast_add (x i) (y i)

theorem castRatVector_smul {d : ℕ} (c : ℚ) (x : Fin d → ℚ) :
    castRatVector (c • x) = (c : ℝ) • castRatVector x := by
  funext i
  exact Rat.cast_mul c (x i)

theorem castRatVector_sum {ι : Type*} [Fintype ι] {d : ℕ} (x : ι → Fin d → ℚ) :
    castRatVector (∑ j, x j) = ∑ j, castRatVector (x j) := by
  funext i
  simp [castRatVector, Finset.sum_apply, Rat.cast_sum]

theorem realSpan_eq_span_rationalGenerators {D : ℕ} {ι : Type*} [Fintype ι]
    {H : Submodule ℚ (Fin D → ℚ)} (v : ι → Fin D → ℚ)
    (hv : Submodule.span ℚ (Set.range v) = H) :
    realSpan H = Submodule.span ℝ (Set.range (fun j => castRatVector (v j))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    change q ∈ H at hq
    rw [← hv] at hq
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hq
    change castRatVector q ∈ Submodule.span ℝ (Set.range fun j => castRatVector (v j))
    rw [← hc, castRatVector_sum]
    apply Submodule.sum_mem
    intro j _
    rw [castRatVector_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    refine ⟨v j, ?_, rfl⟩
    rw [← hv]
    exact Submodule.subset_span ⟨j, rfl⟩

theorem rationalGenerators_cast_independent {D : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin D → ℚ) (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun j => castRatVector (v j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hcj
  let rows (i : Fin D) (t : ι) := v t i
  have he (i : Fin D) (_ : i ∈ Finset.univ) : dotFinite (castRatVector (rows i)) c = 0 := by
    simpa [dotFinite, rows, castRatVector, Finset.sum_apply, mul_comm] using congrFun hc i
  let U : Set (ι → ℝ) := {a | a j ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_apply j) continuous_const
  obtain ⟨b, hb, hbj⟩ := exists_rationalSolution_in_open rows Finset.univ hU he hcj
  have dep : ∑ t, b t • v t = 0 := by
    funext i
    simpa [rows, dotFinite, Finset.sum_apply, mul_comm] using hb i (Finset.mem_univ i)
  have hj := Fintype.linearIndependent_iff.mp hv b dep j
  exact hbj (by simp [castRatVector, hj])

theorem rationalSubmodule_generators {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) :
    ∃ v : Fin (Module.finrank ℚ H) → Fin D → ℚ,
      LinearIndependent ℚ v ∧ Submodule.span ℚ (Set.range v) = H := by
  let b := Module.finBasis ℚ H
  refine ⟨fun j => (b j).val, ?_, ?_⟩
  · exact b.linearIndependent.map' H.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · change Submodule.span ℚ (Set.range (H.subtype ∘ b)) = H
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem realSpan_finrank {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) :
    Module.finrank ℝ (realSpan H) = Module.finrank ℚ H := by
  obtain ⟨v, hv, hs⟩ := rationalSubmodule_generators H
  rw [realSpan_eq_span_rationalGenerators v hs,
    finrank_span_eq_card (rationalGenerators_cast_independent v hv), Fintype.card_fin]

/-- Real coordinate faces in a rational subspace have rational points with the same support. -/
theorem rationalPoint_same_support {D : ℕ} (H : Submodule ℚ (Fin D → ℚ))
    (s : Finset (Fin D)) (x : Fin D → ℝ) (hx : x ∈ realSpan H)
    (hPos : ∀ i ∈ s, 0 < x i) (hZero : ∀ i ∉ s, x i = 0) :
    ∃ q ∈ H, (∀ i ∈ s, 0 < q i) ∧ ∀ i ∉ s, q i = 0 := by
  classical
  obtain ⟨v, _, hvSpan⟩ := rationalSubmodule_generators H
  rw [realSpan_eq_span_rationalGenerators v hvSpan] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let rows (i : Fin D) (j : Fin (Module.finrank ℚ H)) := v j i
  have rowsValue (i : Fin D) : dotFinite (castRatVector (rows i)) c = x i := by
    simpa [dotFinite, rows, castRatVector, Finset.sum_apply, mul_comm] using congrFun hc i
  let eqs := Finset.univ.filter (fun i => i ∉ s)
  have rowsZero (i : Fin D) (hi : i ∈ eqs) : dotFinite (castRatVector (rows i)) c = 0 :=
    (rowsValue i).trans (hZero i (Finset.mem_filter.mp hi).2)
  let U : Set (Fin (Module.finrank ℚ H) → ℝ) :=
    ⋂ i ∈ s, {w | 0 < dotFinite (castRatVector (rows i)) w}
  have openU : IsOpen U := isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const (continuous_dotFinite _)
  have cinU : c ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq, rowsValue]
    exact hPos
  obtain ⟨a, ha, hU⟩ := exists_rationalSolution_in_open rows eqs openU rowsZero cinU
  let q := ∑ j, a j • v j
  have hq : q ∈ H := by
    rw [← hvSpan]
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨a, rfl⟩
  have qValue (i : Fin D) : dotFinite (rows i) a = q i := by
    simp [dotFinite, rows, q, Finset.sum_apply, mul_comm]
  refine ⟨q, hq, ?_, ?_⟩
  · intro i hi
    have hh := (Set.mem_iInter.mp (Set.mem_iInter.mp hU i) hi :
      0 < dotFinite (castRatVector (rows i)) (castRatVector a))
    change 0 < dotFinite (castRatVector (rows i)) (castRatVector a) at hh
    rw [← cast_dotFinite, qValue] at hh
    exact_mod_cast hh
  · intro i hi
    exact (qValue i).symm.trans (ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

end HypersmoothCounterexamples.Comparisons
