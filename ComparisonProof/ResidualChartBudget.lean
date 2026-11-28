import ComparisonProof.AffineCharts
import ComparisonProof.ResidualChartPlane

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

def chartIntMatrix {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) : SlideMatrix D r :=
  fun i j => W i j

theorem realChart_eq_slideReal {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) :
    realChart W = slideMatReal (chartIntMatrix W) := by
  funext c i
  simp [realChart_apply_sum, slideMatReal, chartIntMatrix]

def slideChartSpec {k : ℕ} (T : SlideMatrix (k + 2) k)
    (C : Finset (Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ)) : Prop :=
  (∀ W ∈ C, Function.Injective (realChart W) ∧
    Set.range (realChart W) = (realSpan (slidePlane T) : Set (Fin (k + 2) → ℝ)) ∧
    ∀ i, ∃ j, 0 < W i j) ∧
  (∀ z : ℕ → Quadrant (k + 2),
    (∃ a : Fin (k + 2) → ℝ, ∀ n, realSite (z n) - a ∈ realSpan (slidePlane T)) →
    (∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) →
    ∃ W ∈ C, ∃ (o : Quadrant (k + 2)) (subseq : ℕ → ℕ) (u : ℕ → Quadrant (k + 1)),
      StrictMono subseq ∧ (∀ n, z (subseq n) = o + natChart W (u n)) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, m ≤ u n j))

theorem exists_slideChartSpec {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    ∃ C, slideChartSpec T C := by
  obtain ⟨C, h1, _, _, h2⟩ := affineHyperplaneCharts_proof (k + 2) (k + 1) (Nat.succ_pos _)
    (slidePlane T) (slidePlane_finrank T hT) (slidePlane_hasPositive T)
  exact ⟨C, h1, h2⟩

noncomputable def residualSlideCharts {k : ℕ} (T : SlideMatrix (k + 2) k) :
    Finset (Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) := by
  classical
  exact if h : goodSlideMatrix T then (exists_slideChartSpec T h).choose else ∅

theorem residualSlideCharts_spec {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    slideChartSpec T (residualSlideCharts T) := by
  classical
  simpa [residualSlideCharts, hT] using (exists_slideChartSpec T hT).choose_spec

theorem residualChart_signed {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hT : goodSlideMatrix T) (hW : W ∈ residualSlideCharts T)
    (i : Fin (k + 1)) :
    ∃ (c : IntSite k) (w : IntSite (k + 1)), slideMatInt T c = slideMatInt (chartIntMatrix W) w ∧
      c ⟨0, hk⟩ ≠ 0 ∧ w i < 0 ∧ ∀ j, j ≠ i → 0 < w j := by
  obtain ⟨hi, hr, _⟩ := (residualSlideCharts_spec T hT).1 W hW
  rw [realChart_eq_slideReal] at hi hr
  apply exists_integer_signedChart hk T hT.1 hT.2 (chartIntMatrix W) hi
    (fun i j => Int.natCast_nonneg _) _ i ⟨0, hk⟩
  rw [hr]
  exact slidePlane_contains_image T

noncomputable def residualSignedChoice {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (i : Fin (k + 1)) :
    IntSite k × IntSite (k + 1) := by
  classical
  exact if h : goodSlideMatrix T ∧ W ∈ residualSlideCharts T then
    let e := residualChart_signed hk T W h.1 h.2 i
    (e.choose, e.choose_spec.choose)
    else (0, 0)

theorem residualSignedChoice_spec {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hT : goodSlideMatrix T) (hW : W ∈ residualSlideCharts T)
    (i : Fin (k + 1)) :
    let (c, w) := residualSignedChoice hk T W i
    slideMatInt T c = slideMatInt (chartIntMatrix W) w ∧
      c ⟨0,hk⟩ ≠ 0 ∧ w i < 0 ∧ ∀ j, j ≠ i → 0 < w j := by
  classical
  simpa [residualSignedChoice, hT, hW] using
    (residualChart_signed hk T W hT hW i).choose_spec.choose_spec

noncomputable def residualNonnegativeChoice {k : ℕ} (T : SlideMatrix (k + 2) k) : IntSite k := by
  classical
  exact if h : badSlideMatrix T then (exists_integer_nonnegativeCoefficients h).choose else 0

def chartRowBound {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) : ℕ :=
  Finset.univ.sup (fun i => ∑ j, W i j)

theorem row_sum_le_chartRowBound {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (i : Fin D) :
    (∑ j, W i j) ≤ chartRowBound W :=
  Finset.le_sup (f := fun i => ∑ j, W i j) (Finset.mem_univ i)

noncomputable def residualChartCost {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (n : ℕ) (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (i : Fin (k + 1)) : ℕ :=
  let cw := residualSignedChoice hk T W i
  slideWitnessCost T n cw.1 + (∑ j, (cw.2 j).natAbs) + chartRowBound W

noncomputable def residualStageCost {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k) (n : ℕ) : ℕ :=
  max (slideWitnessCost T n (residualNonnegativeChoice T))
    ((residualSlideCharts T).sup fun W => Finset.univ.sup (residualChartCost hk T n W))

noncomputable def residualStageBudget {k : ℕ} (hk : 0 < k) (n : ℕ) : ℕ := by
  letI := Fintype.ofFinite (BoundedSlideMatrices (k + 2) k (cropBound n))
  exact Finset.univ.sup
    (fun T : BoundedSlideMatrices (k + 2) k (cropBound n) => residualStageCost hk T.val n)

theorem residualStageCost_le_budget {k : ℕ} (hk : 0 < k) (n : ℕ) (T : SlideMatrix (k + 2) k)
    (hT : ∀ i j, (T i j).natAbs ≤ cropBound n) :
    residualStageCost hk T n ≤ residualStageBudget hk n := by
  let M := BoundedSlideMatrices (k + 2) k (cropBound n)
  letI : Fintype M := Fintype.ofFinite _
  let score (t : M) := residualStageCost hk t.val n
  let t : M := ⟨T, hT⟩
  change score t ≤ (Finset.univ : Finset M).sup score
  exact Finset.le_sup (f := score) (Finset.mem_univ t)

theorem residualChartCost_le_stageCost {k : ℕ} (hk : 0 < k) (n : ℕ) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hW : W ∈ residualSlideCharts T) (i : Fin (k + 1)) :
    residualChartCost hk T n W i ≤ residualStageCost hk T n := by
  exact (Finset.le_sup (f := residualChartCost hk T n W) (Finset.mem_univ i)).trans
    ((Finset.le_sup (f := fun V => Finset.univ.sup (residualChartCost hk T n V)) hW).trans (le_max_right _ _))

def residualSignedChoicesFit {k : ℕ} (hk : 0 < k) (K : ℕ → ℕ) : Prop :=
  ∀ n ≥ 1, ∀ T : SlideMatrix (k + 2) k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
    goodSlideMatrix T → ∀ W ∈ residualSlideCharts T, ∀ i : Fin (k + 1),
      ∃ (c : IntSite k) (w : IntSite (k + 1)), slideMatInt T c = slideMatInt (chartIntMatrix W) w ∧
        c ⟨0,hk⟩ ≠ 0 ∧ w i < 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ coefficientWithin T n (K n) c ∧
        (∀ j, (w j).natAbs ≤ K n) ∧ chartRowBound W ≤ K n

theorem exists_residualSlideBudget {k : ℕ} (hk : 0 < k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      nonnegativeChoicesFit (k + 2) k K ∧ residualSignedChoicesFit hk K := by
  classical
  let K : ℕ → ℕ := Nat.rec 1 fun n val =>
    max val (max (cropBound (n + 1)) (residualStageBudget hk (n + 1)))
  let r (n : ℕ) := slidePeak (n + 1) + (n + 1) + 2
  let b (n : ℕ) := 20 * r n * (K n + 1) + 10 * (slideLength n + 1)
  have hMon : Monotone K := monotone_nat_of_le_succ fun n =>
    show K n ≤ max (K n) _ from le_max_left _ _
  have hBound (n : ℕ) (hn : 1 ≤ n) : cropBound n ≤ K n ∧ residualStageBudget hk n ≤ K n := by
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨b, K, ⟨hMon,rfl,fun n hn => ⟨hMon (Nat.zero_le _),(hBound n hn).1⟩,fun _ => le_rfl⟩, ?_, ?_, ?_⟩
  · intro n
    change r n ≤ 2 * b n + 1
    calc
      r n ≤ 20 * r n := by omega
      _ ≤ 20 * r n * (K n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ b n := Nat.le_add_right _ _
      _ ≤ 2 * b n + 1 := by omega
  · intro n hn T hT hbad
    let c := residualNonnegativeChoice T
    have h := (exists_integer_nonnegativeCoefficients hbad).choose_spec
    have hSpec : c ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T c i := by
      simpa [c, residualNonnegativeChoice, hbad] using h
    have hCost : slideWitnessCost T n c ≤ K n := by
      exact (le_max_left _ _).trans ((residualStageCost_le_budget hk n T hT).trans (hBound n hn).2)
    exact ⟨c, hSpec.1, hSpec.2, coefficientWithin_of_cost T n _ c hCost⟩
  · intro n hn T hT hGood W hW i
    let cw := residualSignedChoice hk T W i
    have h := residualSignedChoice_spec hk T W hGood hW i
    have hcost := (residualChartCost_le_stageCost hk n T W hW i).trans
      ((residualStageCost_le_budget hk n T hT).trans (hBound n hn).2)
    change slideWitnessCost T n cw.1 + (∑ j,(cw.2 j).natAbs) + chartRowBound W ≤ K n at hcost
    refine ⟨cw.1, cw.2, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_, ?_, by omega⟩
    · exact coefficientWithin_of_cost T n _ cw.1 (by omega)
    · intro j
      have h : (cw.2 j).natAbs ≤ ∑ l, (cw.2 l).natAbs := Finset.single_le_sum
        (f := fun l => (cw.2 l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hSum : (∑ l, (cw.2 l).natAbs) ≤ K n := by omega
      exact h.trans hSum

end HypersmoothCounterexamples.Comparisons
