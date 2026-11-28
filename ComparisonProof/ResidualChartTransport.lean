import ComparisonProof.ResidualChartBudget

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open HypersmoothCounterexamples.OverlapProof

namespace HypersmoothCounterexamples.Comparisons

def intChartSite {D : ℕ} (v : Quadrant D) : IntSite D := fun i => (v i : ℤ)

theorem intChartSite_natChart {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (u : Quadrant r) : intChartSite (natChart W u) = slideMatInt (chartIntMatrix W) (intChartSite u) := by
  funext i
  change ((∑ j, W i j * u j : ℕ) : ℤ) = ∑ j, (W i j : ℤ) * (u j : ℤ)
  push_cast
  rfl

theorem chart_translate_siteShiftBy {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (o : Quadrant D) (u : Quadrant r) (w : IntSite r) (z : ℤ) :
    siteShiftBy (intChartSite (o + natChart W u)) (slideMatInt (chartIntMatrix W) w) z =
      intChartSite o + slideMatInt (chartIntMatrix W) (siteShiftBy (intChartSite u) w z) := by
  have ho : intChartSite (o + natChart W u) = intChartSite o + intChartSite (natChart W u) := by
    funext i
    exact Nat.cast_add (o i) (natChart W u i)
  rw [ho, intChartSite_natChart]
  funext i
  simp only [siteShiftBy, Pi.add_apply, slideMatInt, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have hz : (∑ j, z * (chartIntMatrix W i j * w j)) =
      ∑ j, chartIntMatrix W i j * (z * w j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hz, add_assoc]

theorem chartInt_lower {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (hRow : ∀ i, ∃ j, 0 < W i j) (u : IntSite r) (n : ℕ) (hu : ∀ j, (n : ℤ) ≤ u j) (i : Fin D) :
    (n : ℤ) ≤ slideMatInt (chartIntMatrix W) u i := by
  obtain ⟨j, hj⟩ := hRow i
  have hW : (1 : ℤ) ≤ (W i j : ℤ) := by exact_mod_cast hj
  have hnon (j : Fin r) : 0 ≤ u j := (Int.natCast_nonneg n).trans (hu j)
  have hp : u j ≤ (W i j : ℤ) * u j := by
    conv_lhs => rw [← one_mul (u j)]
    exact mul_le_mul_of_nonneg_right hW (hnon j)
  have hs : (W i j : ℤ) * u j ≤ ∑ j, (W i j : ℤ) * u j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hnon j)) (Finset.mem_univ j)
  exact (hu j).trans (hp.trans hs)

theorem chartInt_upper {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (u : IntSite r) (n M : ℕ) (hu : ∀ j, u j ≤ (n : ℤ))
    (hRow : chartRowBound W ≤ M) (i : Fin D) :
    slideMatInt (chartIntMatrix W) u i ≤ (n : ℤ) * (M : ℤ) := by
  have hrow : (∑ j, (W i j : ℤ)) ≤ (M : ℤ) := by
    exact_mod_cast (row_sum_le_chartRowBound W i).trans hRow
  change (∑ j, (W i j : ℤ) * u j) ≤ (n : ℤ) * (M : ℤ)
  calc
    _ ≤ ∑ j, (W i j : ℤ) * (n : ℤ) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (Int.natCast_nonneg _)
    _ = (∑ j, (W i j : ℤ)) * (n : ℤ) := (Finset.sum_mul ..).symm
    _ ≤ (M : ℤ) * (n : ℤ) := mul_le_mul_of_nonneg_right hrow (Int.natCast_nonneg _)
    _ = _ := mul_comm _ _

def residualReadRadius (K : ℕ → ℕ) (l : ℕ) : ℕ := l + slideHeight K l * K l

/-- The stabilized pair agrees at matching sites far out in each translated chart. -/
theorem corridorPair_chart_agrees {k : ℕ} (hk : 0 < k)
    {f : TesterSpace k → Quadrant (k + 2) → Bool} {code : Bool → Cantor}
    {b K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant (k + 2)}
    (hStab : SlideStabilization f code b (residualReadRadius K) I head N a a')
    (hBounds : slideBounds b K) (hSigned : residualSignedChoicesFit hk K)
    (hg : goodSlideMatrix (slideMatrix a a'))
    {x y : TesterSpace k} (hPair : corridorPair I head b N ⟨0,hk⟩ true x y)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hW : W ∈ residualSlideCharts (slideMatrix a a'))
    (o : Quadrant (k + 2)) :
    ∃ m : ℕ, ∀ u : Quadrant (k + 1), (∀ j, m ≤ u j) →
      f x (o + natChart W u) = f y (o + natChart W u) := by
  classical
  let T := slideMatrix a a'
  obtain ⟨_, _, hRow⟩ := (residualSlideCharts_spec T hg).1 W hW
  let B := max N (Finset.univ.sup o)
  have hNB : N ≤ B := le_max_left _ _
  have hK := hBounds.1 hNB
  have hO (i : Fin (k + 2)) : o i ≤ B :=
    (Finset.le_sup (f := o) (Finset.mem_univ i)).trans (le_max_right _ _)
  let m := 2 * K B + slideHeight K B + 1
  refine ⟨m, ?_⟩
  intro u hu
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ u
    ⟨(0 : Fin (k+1)), Finset.mem_univ _⟩
  have hiBig : slideHeight K B < u i := by have h := hu i; dsimp [m] at h; omega
  obtain ⟨l, hl, huSmall, huLarge⟩ := boundary_shell_for_site hBounds.1 u i
    (fun j => hi j (Finset.mem_univ j)) hiBig
  have hlN : N ≤ l := hNB.trans hl.le
  have hTBound := slideMatrix_columns_bound hStab.2.2.2.2.2.1
  obtain ⟨c, w, hCW, hC0, _, hPos, hFit, hWabs, hWrow⟩ :=
    hSigned N hStab.2.2.1 T hTBound hg W hW i
  have hUnit : ∀ j, 2 * K N ≤ u j := by
    intro j
    have h := hu j
    dsimp [m] at h
    omega
  have huBig : (slidePeak l+3) * K N < u i :=
    (Nat.mul_le_mul_left _ hK).trans_lt huLarge
  have hShift := boundaryCorridor_deep (N := N) hlN u i w hUnit huBig hWabs hPos
  let v := intChartSite (o + natChart W u)
  have hDeep (s : ℕ) (h : Fin (k + 2)) :
      (2 * K N : ℤ) ≤ siteShiftBy v (slideMatInt T c) (total ((slideSigns N l).take s)) h := by
    have eh := congrFun (chart_translate_siteShiftBy W o u w (total ((slideSigns N l).take s))) h
    rw [hCW, eh]
    have hLower := chartInt_lower W hRow _ (2 * K N) (hShift s) h
    push_cast at hLower
    change (2 * (K N : ℤ)) ≤ (o h : ℤ) + _
    exact hLower.trans (le_add_of_nonneg_left (Int.natCast_nonneg _))
  obtain ⟨p, q, hp, hq, hSame, hTrans⟩ :=
    corridorTransport_of_stabilization hStab hBounds c hFit ⟨0,hk⟩ hC0 true x y hPair l hlN
  have hSite : quadrantOfIntSite v = o + natChart W u := by
    funext h
    change ((o + natChart W u) h : ℤ).toNat = (o + natChart W u) h
    exact Int.toNat_natCast _
  have hE : f x (o + natChart W u) = f p (quadrantOfIntSite (v + slideMatInt T c)) ∧
      f y (o + natChart W u) = f q (quadrantOfIntSite (v + slideMatInt T c)) := by
    have h := hTrans v hDeep
    rw [hSite] at h
    exact h
  have hSmall (j : Fin (k + 1)) : siteShiftBy (intChartSite u) w 1 j ≤ (slideHeight K l : ℤ) := by
    change (u j : ℤ) + 1 * w j ≤ (slideHeight K l : ℤ)
    have hw := hWabs j
    have hs := huSmall j
    omega
  have hRadius (h : Fin (k + 2)) :
      quadrantOfIntSite (v + slideMatInt T c) h ≤ residualReadRadius K l := by
    change (v h + slideMatInt T c h).toNat ≤ _
    have hEq := congrFun (chart_translate_siteShiftBy W o u w 1) h
    rw [← hCW] at hEq
    simp only [siteShiftBy, one_mul] at hEq
    rw [hEq]
    have hRowN := hWrow.trans (hBounds.1 hlN)
    have hUp := chartInt_upper W _ (slideHeight K l) (K l) hSmall hRowN h
    have ho := (hO h).trans hl.le
    change ((o h : ℤ) + slideMatInt (chartIntMatrix W) (siteShiftBy (intChartSite u) w 1) h).toNat ≤ _
    unfold residualReadRadius
    push_cast
    omega
  rw [hE.1, hE.2]
  exact hStab.2.2.2.2.1 (inferInstance : Finite Bool) l p q hp hq hSame _ hRadius

end HypersmoothCounterexamples.Comparisons
