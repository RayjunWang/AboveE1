import ComparisonProof.AffineChartSubsequence

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

/-- Integral chart coordinates follow by rounding down and selecting a constant bounded remainder. -/
theorem affineChartSubsequence {D r : ℕ} (H : Submodule ℚ (Fin D → ℚ))
    (charts : Finset (Matrix (Fin D) (Fin r) ℕ)) (p : Quadrant D)
    (hRange : ∀ W ∈ charts, Set.range (realChart W) = (realSpan H : Set (Fin D → ℝ)))
    (hCover : ∀ x ∈ realSpan H, (∀ i, 0 ≤ x i) →
      ∃ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 ≤ v j) ∧ realChart W v = x)
    (hP : ∀ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 < v j) ∧ realChart W v = realSite p)
    (z : ℕ → Quadrant D)
    (hAffine : ∃ a : Fin D → ℝ, ∀ n, realSite (z n) - a ∈ realSpan H)
    (hGrow : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) :
    ∃ W ∈ charts, ∃ (o : Quadrant D) (subseq : ℕ → ℕ) (u : ℕ → Quadrant r),
      StrictMono subseq ∧ (∀ n, z (subseq n) = o + natChart W (u n)) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, m ≤ u n j) := by
  classical
  have hp : realSite p ∈ realSpan H := by
    obtain ⟨W, hW, _⟩ := hCover 0 (Submodule.zero_mem _) (fun _ => le_rfl)
    obtain ⟨v, _, hv⟩ := hP W hW
    change realSite p ∈ (realSpan H : Set (Fin D → ℝ))
    rw [← hRange W hW]
    exact ⟨v, hv⟩
  obtain ⟨a, ha⟩ := hAffine
  let b := z 0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hGrow (Finset.univ.sup b))
  let z' (n : ℕ) := z (N + n)
  have base (n : ℕ) (i : Fin D) : b i ≤ z' n i :=
    (Finset.le_sup (f := b) (Finset.mem_univ i)).trans (hN (N + n) (Nat.le_add_right _ _) i)
  have grow' (m : ℕ) : ∀ᶠ n in atTop, ∀ i, m ≤ z' n i := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hGrow m)
    exact eventually_atTop.mpr ⟨k, fun n hn => hk _ (by omega)⟩
  obtain ⟨k, hk, hkGrow⟩ := orthantBuffer p b z' base grow'
  let y (n : ℕ) := realSite (z' n) - realSite b - (k n : ℝ) • realSite p
  have hySpan (n : ℕ) : y n ∈ realSpan H := by
    apply Submodule.sub_mem
    · have hh := (realSpan H).sub_mem (ha (N + n)) (ha 0)
      convert hh using 1
      change realSite (z' n) - realSite b = realSite (z (N + n)) - a - (realSite (z 0) - a)
      simp only [z', b]
      abel
    · exact (realSpan H).smul_mem _ hp
  have hyNonneg (n : ℕ) (i : Fin D) : 0 ≤ y n i := by
    have hx : (b i : ℝ) + (k n : ℝ) * (p i : ℝ) ≤ (z' n i : ℝ) := by exact_mod_cast hk n i
    change 0 ≤ (z' n i : ℝ) - (b i : ℝ) - (k n : ℝ) * (p i : ℝ)
    linarith
  choose W hW v hv hrep using fun n => hCover (y n) (hySpan n) (hyNonneg n)
  let family (n : ℕ) : ↥charts := ⟨W n, hW n⟩
  obtain ⟨J, s, hs, hJ⟩ := exists_strictMono_const_fiber family
  have fixed (n : ℕ) : W (s n) = J.val := congrArg Subtype.val (hJ n)
  obtain ⟨pJ, hpJ, hChart⟩ := hP J.val J.property
  let coeff (n : ℕ) := v (s n) + (k (s n) : ℝ) • pJ
  have hcoeff (n : ℕ) (j : Fin r) : 0 ≤ coeff n j := by
    change 0 ≤ v (s n) j + (k (s n) : ℝ) * pJ j
    exact add_nonneg (hv (s n) j) (mul_nonneg (Nat.cast_nonneg _) (hpJ j).le)
  have hrepr (n : ℕ) : realSite (z' (s n)) = realSite b + realChart J.val (coeff n) := by
    have hh := hrep (s n)
    rw [fixed n] at hh
    change realSite (z' (s n)) = realSite b + realChart J.val (v (s n) + (k (s n) : ℝ) • pJ)
    rw [realChart_add, realChart_smul, hChart, hh]
    dsimp only [y]
    abel
  let floorCoeff (n : ℕ) : Quadrant r := fun j => ⌊coeff n j⌋₊
  have floorGrow (m : ℕ) : ∀ᶠ n in atTop, ∀ j, m ≤ floorCoeff n j := by
    have hmb (j : Fin r) : ∃ B : ℕ, (m : ℝ) ≤ (B : ℝ) * pJ j := by
      obtain ⟨B, hB⟩ := exists_nat_ge ((m : ℝ) / pJ j)
      exact ⟨B, (div_le_iff₀ (hpJ j)).mp hB⟩
    choose B hB using hmb
    let bound := Finset.univ.sup B
    have hd : Tendsto (fun n => k (s n)) atTop atTop := hkGrow.comp hs.tendsto_atTop
    filter_upwards [tendsto_atTop.mp hd bound] with n hn
    intro j
    apply Nat.le_floor
    change (m : ℝ) ≤ v (s n) j + (k (s n) : ℝ) * pJ j
    have hBj : B j ≤ bound := Finset.le_sup (f := B) (Finset.mem_univ j)
    have hCast : (B j : ℝ) ≤ (k (s n) : ℝ) := by exact_mod_cast hBj.trans hn
    exact (hB j).trans ((mul_le_mul_of_nonneg_right hCast (hpJ j).le).trans
      (le_add_of_nonneg_left (hv (s n) j)))
  choose o ho hoBound using fun n => floorChartResidue J.val (z' (s n)) b (coeff n) (hcoeff n) (hrepr n)
  let residue (n : ℕ) (i : Fin D) : Fin (b i + (∑ j, J.val i j) + 1) :=
    ⟨o n i, Nat.lt_succ_of_le (hoBound n i)⟩
  obtain ⟨c, t, ht, hc⟩ := exists_strictMono_const_fiber residue
  let origin : Quadrant D := fun i => (c i).val
  let subseq (n : ℕ) := N + s (t n)
  refine ⟨J.val, J.property, origin, subseq, fun n => floorCoeff (t n), ?_, ?_, ?_⟩
  · exact fun _ _ hn => Nat.add_lt_add_left (hs (ht hn)) N
  · intro n
    have hsame : o (t n) = origin := funext fun i => congrArg (fun f => (f i).val) (hc n)
    change z' (s (t n)) = origin + natChart J.val (floorCoeff (t n))
    rw [← hsame]
    exact ho (t n)
  · intro m
    exact ht.tendsto_atTop.eventually (floorGrow m)

end HypersmoothCounterexamples.Comparisons
