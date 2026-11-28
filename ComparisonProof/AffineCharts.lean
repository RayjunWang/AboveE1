import ComparisonProof.AffineChartIntegralBasis
import ComparisonProof.AffineChartInteger

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter

namespace HypersmoothCounterexamples.Comparisons

theorem affineHyperplaneCharts_proof
    (D r : ℕ) (hr : 1 ≤ r) (H : Submodule ℚ (Fin D → ℚ))
    (hRank : Module.finrank ℚ H = r)
    (hPositive : ∃ p : Fin D → ℚ, p ∈ H ∧ ∀ i, 0 < p i) :
    ∃ charts : Finset (Matrix (Fin D) (Fin r) ℕ),
      (∀ W ∈ charts, Function.Injective (realChart W) ∧
        Set.range (realChart W) = (realSpan H : Set (Fin D → ℝ)) ∧
        ∀ i, ∃ j, 0 < W i j) ∧
      (∀ x ∈ realSpan H, (∀ i, 0 ≤ x i) →
        ∃ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 ≤ v j) ∧ realChart W v = x) ∧
      (∃ p : Quadrant D, (∀ i, 0 < p i) ∧
        ∀ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 < v j) ∧
          realChart W v = fun i => (p i : ℝ)) ∧
      (∀ z : ℕ → Quadrant D,
        (∃ a : Fin D → ℝ, ∀ n, ((fun i => (z n i : ℝ)) - a) ∈ realSpan H) →
        (∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) →
        ∃ W ∈ charts, ∃ (o : Quadrant D) (subseq : ℕ → ℕ) (u : ℕ → Quadrant r),
          StrictMono subseq ∧ (∀ n, z (subseq n) = o + natChart W (u n)) ∧
          (∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, m ≤ u n j)) := by
  classical
  have hDim := Submodule.finrank_le H
  rw [hRank, Module.finrank_fin_fun] at hDim
  letI : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let R := makeRationalSupportRays H
  have hP (i : Fin D) : 0 < R.ray Finset.univ i := by
    obtain ⟨q, hq, hPos⟩ := hPositive
    have hx : castRatVector q ∈ realSpan H := Submodule.subset_span ⟨q, hq, rfl⟩
    refine R.positive_of_feasible _ ⟨castRatVector q, hx, ?_, by simp⟩ i (Finset.mem_univ i)
    intro j _
    change (0 : ℝ) < (q j : ℝ)
    exact_mod_cast hPos j
  have hPReal (i : Fin D) : 0 < R.realRay Finset.univ i := by
    change (0 : ℝ) < (R.ray Finset.univ i : ℝ)
    exact_mod_cast hP i
  obtain ⟨Np, p, hNp, hp⟩ := integralScale_of_rationalOrthant _ (fun i => (hP i).le)
  have hpPos (i : Fin D) : 0 < p i := by
    have h := congrFun hp i
    change (p i : ℝ) = (Np : ℝ) * R.realRay Finset.univ i at h
    have hNp' : 0 < (Np : ℝ) := by exact_mod_cast hNp
    have hPos : (0 : ℝ) < (p i : ℝ) := by rw [h]; exact mul_pos hNp' (hPReal i)
    exact_mod_cast hPos
  let keys : Set ((Fin r → Finset (Fin D)) × Fin r) := {s |
    s.1 s.2 = Finset.univ ∧ LinearIndependent ℝ (R.realRay ∘ s.1) ∧
    Submodule.span ℝ (Set.range (R.realRay ∘ s.1)) = realSpan H}
  letI : Fintype keys := Fintype.ofFinite _
  have family (s : keys) :
      ∃ W : Matrix (Fin D) (Fin r) ℕ,
        Function.Injective (realChart W) ∧ Set.range (realChart W) = (realSpan H : Set (Fin D → ℝ)) ∧
        (∀ i, ∃ j, 0 < W i j) ∧
        (∀ c : Fin r → ℝ, (∀ j, 0 ≤ c j) → ∃ c' : Fin r → ℝ, (∀ j, 0 ≤ c' j) ∧
          realChart W c' = rationalConeBlend (R.realRay ∘ s.val.1) c) ∧
        ∃ c : Fin r → ℝ, (∀ j, 0 < c j) ∧ realChart W c = realSite p := by
    obtain ⟨hPivot, hInd, hSpan⟩ := s.property
    obtain ⟨W, hWInj, hRange, hRow, hCov, v, hv, hvEq⟩ :=
      integralChart_of_basisCone (R.ray ∘ s.val.1) s.val.2
        (fun i => by simpa only [Function.comp_apply, hPivot] using hP i)
        (fun j i => R.nonnegative _ i) hInd
    change Set.range (realChart W) = (Submodule.span ℝ (Set.range (R.realRay ∘ s.val.1)) :
      Set (Fin D → ℝ)) at hRange
    rw [hSpan] at hRange
    refine ⟨W, hWInj, hRange, hRow, hCov, (Np : ℝ) • v, ?_, ?_⟩
    · intro j
      change 0 < (Np : ℝ) * v j
      exact mul_pos (by exact_mod_cast hNp) (hv j)
    · rw [realChart_smul, hvEq, hp]
      change (Np : ℝ) • R.realRay (s.val.1 s.val.2) = _
      rw [hPivot]
  choose W hWInj hWRange hWRow hWCover hWP using family
  let charts := Finset.univ.image W
  have hCharts (V : Matrix (Fin D) (Fin r) ℕ) (hV : V ∈ charts) :
      Function.Injective (realChart V) ∧
      Set.range (realChart V) = (realSpan H : Set (Fin D → ℝ)) ∧
      ∀ i, ∃ j, 0 < V i j := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨hWInj s, hWRange s, hWRow s⟩
  have hCover (x : Fin D → ℝ) (hx : x ∈ realSpan H) (hxPos : ∀ i, 0 ≤ x i) :
      ∃ V ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 ≤ v j) ∧ realChart V v = x := by
    obtain ⟨f, j, hPiv, hInd, hSpan, c, hc, hrepr⟩ :=
      R.basisCone ((realSpan_finrank H).trans hRank) hPReal x hx hxPos
    let s : keys := ⟨(f, j), hPiv, hInd, hSpan⟩
    obtain ⟨v, hv, hveq⟩ := hWCover s c hc
    exact ⟨W s, Finset.mem_image_of_mem W (Finset.mem_univ s), v, hv, hveq.trans hrepr⟩
  have hPChart (V : Matrix (Fin D) (Fin r) ℕ) (hV : V ∈ charts) :
      ∃ v : Fin r → ℝ, (∀ j, 0 < v j) ∧ realChart V v = realSite p := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    exact hWP s
  exact ⟨charts, hCharts, hCover, ⟨p, hpPos, hPChart⟩,
    affineChartSubsequence H charts p (fun V hV => (hCharts V hV).2.1) hCover hPChart⟩

end HypersmoothCounterexamples.Comparisons
