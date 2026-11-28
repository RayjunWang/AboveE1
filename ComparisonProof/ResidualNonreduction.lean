import ComparisonProof.ResidualChartTransport
import ComparisonProof.SlidesStabilize

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

theorem corridorPair_paddedSlide {k : ℕ} {b K : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (hHead : head ∈ slideBox I)
    (hPair : corridorPair I head b N j true x y) :
    paddedSlide I N j x y := by
  refine ⟨hPair.1, hPair.2.1, corridorPair_positiveSlide hPair, ?_⟩
  let X (side : Bool) := canonicalCorridorTail hI hBounds N j true side
  have e := canonicalCorridorTail_tester_pair hPair hI hBounds hHead
  intro n hn q
  constructor
  · rw [← e.1, corridorTester_tail_word hI hHead (X false) j n hn]
    exact (X false j ⟨n,hn⟩).property q
  · rw [← e.2, corridorTester_tail_word hI hHead (X true) j n hn]
    exact (X true j ⟨n,hn⟩).property q

theorem slideMatReal_singleColumn {D k : ℕ} (T : SlideMatrix D k) (j : Fin k) :
    slideMatReal T (Pi.single j 1) = fun i => (T i j : ℝ) := by
  classical
  funext i
  unfold slideMatReal
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

theorem tester_notReducibleToResidual (k : ℕ) (hk : 0 < k) :
    ¬ BorelReducible (TesterRel k) (ResidualRel (k + 2)) := by
  classical
  rintro ⟨F, hF, hFRel⟩
  let f (x : TesterSpace k) := (F x).val
  have hf : Measurable f := measurable_subtype_coe.comp hF
  have hRel (x y : TesterSpace k) : TesterRel k x y ↔ ShiftRel (k + 2) Bool (f x) (f y) := hFRel x y
  let code (b : Bool) : Cantor := fun _ => b
  have hCode : Measurable code := measurable_of_countable code
  have hCodeInj : Function.Injective code := fun b a e => congrFun e 0
  obtain ⟨b, K, hBounds, hRanks, hChoices, hSigned⟩ := exists_residualSlideBudget hk
  let Q := residualReadRadius K
  obtain ⟨I, head, N, a, a', hStab⟩ :=
    stabilize_displacements_proof k (k + 2) hk Bool f hf (fun x y => (hRel x y).mp)
      code hCode hCodeInj b Q hRanks
  let T := slideMatrix a a'
  have hRank := stabilized_displacements_rank_proof k (k + 2) hk Bool f hf hRel code hCode hCodeInj
    b Q K hBounds hChoices I head N a a' hStab
  have hGood : goodSlideMatrix T := ⟨hRank.1,hRank.2.1⟩
  let j : Fin k := ⟨0, hk⟩
  obtain ⟨x, y, hPair⟩ := exists_corridorPair hStab.1 hBounds hStab.2.1 N j true
  have actual := hStab.2.2.2.2.2.2 j x y hPair.2.2.1
    (corridorPair_paddedSlide hStab.1 hBounds hStab.2.1 hPair)
  let h : Fin (k + 2) → ℤ := fun i => T i j
  have hne : h ≠ 0 := by
    intro e
    have e' : slideMatReal T (Pi.single j 1) = slideMatReal T 0 := by
      rw [slideMatReal_singleColumn]
      funext i
      have hz := congrFun e i
      change T i j = 0 at hz
      simp [slideMatReal, hz]
    have hbad := congrFun (hGood.1 e') j
    simp at hbad
  obtain ⟨L, hL, hNormal⟩ :=
    rationalPlane_integralNormal (slidePlane T) (slidePlane_finrank T hGood) (slidePlane_hasPositive T)
  have hKernel : NormalValue L h = 0 := by
    have h' : (fun i => (h i : ℝ)) ∈ realSpan (slidePlane T) :=
      slidePlane_contains_image T ⟨Pi.single j 1, slideMatReal_singleColumn T j⟩
    rw [hNormal] at h'
    have e := LinearMap.mem_ker.mp h'
    rw [realIntegralNormal_intSite] at e
    exact_mod_cast e
  obtain ⟨level, hCof⟩ := (F y).property.2 L hL h hne hKernel
  choose mark hDepth hMark using hCof
  let neg : Quadrant (k + 2) := fun i => (-h i).toNat
  let pos : Quadrant (k + 2) := fun i => (h i).toNat
  let z (n : ℕ) := mark n + neg
  have zAffine : ∃ w : Fin (k + 2) → ℝ, ∀ n, realSite (z n) - w ∈ realSpan (slidePlane T) := by
    refine ⟨realSite (z 0), fun n => ?_⟩
    rw [hNormal, LinearMap.mem_ker, map_sub]
    have add' (n : ℕ) : realSite (z n) = realSite (mark n) + realSite neg := by
      funext i
      exact Nat.cast_add _ _
    rw [add' n, add' 0, map_add, map_add, realIntegralNormal_site L (mark n),
      realIntegralNormal_site L (mark 0), (hMark n).1, (hMark 0).1, sub_self]
  have zGrow (m : ℕ) : ∀ᶠ n in atTop, ∀ i, m ≤ z n i := by
    filter_upwards [eventually_ge_atTop m] with n hn
    intro i
    exact hn.trans ((hDepth n i).trans (Nat.le_add_right _ _))
  obtain ⟨W, hW, o, s, u, hs, hChart, huGrow⟩ :=
    (residualSlideCharts_spec T hGood).2 z zAffine zGrow
  obtain ⟨m, heq⟩ := corridorPair_chart_agrees hk hStab hBounds hSigned hGood hPair W hW o
  let M := Finset.univ.sup (a j)
  have hDepthSub : ∀ᶠ n in atTop, ∀ i, M ≤ z (s n) i :=
    hs.tendsto_atTop.eventually (zGrow M)
  obtain ⟨n, hd, hu⟩ := (hDepthSub.and (huGrow m)).exists
  have synchronous : f x (z (s n)) = f y (z (s n)) := by
    rw [hChart n]
    exact heq (u n) hu
  let site := z (s n) - a j
  have hn' (i : Fin (k + 2)) : a j i ≤ z (s n) i :=
    (Finset.le_sup (f := a j) (Finset.mem_univ i)).trans (hd i)
  have hLeft : site + a j = z (s n) := by
    funext i
    change z (s n) i - a j i + a j i = z (s n) i
    exact Nat.sub_add_cancel (hn' i)
  have hRight : site + a' j = mark (s n) + pos := by
    funext i
    have hD := hn' i
    change a j i ≤ mark (s n) i + (-h i).toNat at hD
    change mark (s n) i + (-h i).toNat - a j i + a' j i =
      mark (s n) i + (h i).toNat
    have hT : h i = (a' j i : ℤ) - (a j i : ℤ) := rfl
    omega
  have hActual := congrFun actual site
  change f x (site + a j) = f y (site + a' j) at hActual
  rw [hLeft, hRight] at hActual
  exact (hMark (s n)).2 (hActual.symm.trans synchronous)

theorem countableNotReducibleToResidual_proof
    (d : ℕ) (hd : 2 ≤ d) : ¬ BorelReducible (ShiftRel d ℕ) (ResidualRel (d + 1)) := by
  cases d with
  | zero => omega
  | succ k =>
    intro h
    exact tester_notReducibleToResidual k (by omega) ((tester_borelReduction k).trans h)

end HypersmoothCounterexamples.Comparisons
