import ComparisonProof.ParametricFiniteThinning
import ComparisonProof.SlidesBoxes

set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

theorem increasing_range_injective : Function.Injective (fun x : Increasing => range x.val) := by
  intro x y hxy
  change range x.val = range y.val at hxy
  apply Subtype.ext
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy (x.val n) (y.val n) with h | h | h
    · have hmem : x.val n ∈ range y.val := hxy ▸ mem_range_self n
      obtain ⟨m, he⟩ := hmem
      have hm : m < n := y.property.lt_iff_lt.mp (he ▸ h)
      have hn := x.property.injective ((ih m hm).trans he)
      omega
    · exact h
    · have hmem : y.val n ∈ range x.val := hxy.symm ▸ mem_range_self n
      obtain ⟨m, he⟩ := hmem
      have hm : m < n := x.property.lt_iff_lt.mp (he ▸ h)
      have hn := y.property.injective ((ih m hm).symm.trans he)
      omega

/-- Reindex the reservoir and adjoin the prescribed finite initial segment. -/
noncomputable def liftRamseyStem (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hAbove : Above s L)
    (x : Increasing) : Increasing := by
  classical
  let tail := enumerateIncreasing L hL
  refine ⟨fun n => if h : n < s.card then rankLetter s ⟨n,h⟩ else tail.val (x.val (n-s.card)), ?_⟩
  intro i j hij
  by_cases hj : j < s.card
  · simp only [dif_pos hj, dif_pos (hij.trans hj)]
    exact rankLetter_strictMono s hij
  · by_cases hi : i < s.card
    · simp only [dif_pos hi, dif_neg hj]
      apply hAbove _ (rankLetter_mem _ _)
      rw [← range_enumerateIncreasing L hL]
      exact mem_range_self _
    · simp only [dif_neg hi, dif_neg hj]
      exact tail.property (x.property (by omega))

theorem liftRamseyStem_continuous (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hAbove : Above s L) :
    Continuous (liftRamseyStem s L hL hAbove) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  by_cases he : n < s.card
  · simpa only [liftRamseyStem, dif_pos he] using
      (continuous_const : Continuous (fun _ : Increasing => rankLetter s ⟨n, he⟩))
  · simp only [liftRamseyStem, dif_neg he]
    exact continuous_of_discreteTopology.comp ((continuous_apply (n-s.card)).comp continuous_subtype_val)

theorem liftRamseyStem_range (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hAbove : Above s L)
    (x : Increasing) : range (liftRamseyStem s L hL hAbove x).val =
      (s : Set ℕ) ∪ (enumerateIncreasing L hL).val '' range x.val := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : n < s.card
    · exact Or.inl (by simpa only [liftRamseyStem, dif_pos hn] using rankLetter_mem s ⟨n, hn⟩)
    · exact Or.inr ⟨x.val (n-s.card), mem_range_self _, by simp [liftRamseyStem, hn]⟩
  · intro hz
    rcases hz with hz | ⟨_, ⟨n, rfl⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := rankLetter_surjOn s hz
      exact ⟨i.val, by simp [liftRamseyStem, i.isLt]⟩
    · exact ⟨s.card + n, by simp [liftRamseyStem]⟩

theorem liftRamseyStem_surj (s : Finset ℕ) {L M : Set ℕ} (hL : L.Infinite) (hAbove : Above s L)
    {y : Increasing} (hy : y ∈ ramseyNeighborhood s ((enumerateIncreasing L hL).val '' M)) :
    ∃ x ∈ RamseyCone M, liftRamseyStem s L hL hAbove x = y := by
  let g := (enumerateIncreasing L hL).val
  let R := M ∩ g ⁻¹' range y.val
  have dis : ∀ n, g n ∉ (s : Set ℕ) := by
    intro n hn
    have hmem : g n ∈ L := by
      rw [← range_enumerateIncreasing L hL]
      exact mem_range_self _
    exact (lt_irrefl _ (hAbove _ hn _ hmem))
  have image : g '' R = range y.val \ (s : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hm.2, dis m⟩
    · rintro ⟨hz, hs⟩
      rcases hy.2 hz with hm | ⟨m, hm, rfl⟩
      · contradiction
      · exact ⟨m, ⟨hm,hz⟩, rfl⟩
  have inf : R.Infinite := by
    intro hf
    have hi := (infinite_range_increasing y).diff s.finite_toSet
    rw [← image] at hi
    exact hi (hf.image g)
  let x := enumerateIncreasing R inf
  refine ⟨x, ?_, increasing_range_injective ?_⟩
  · change range x.val ⊆ M
    rw [range_enumerateIncreasing]
    exact inter_subset_left
  · change range (liftRamseyStem s L hL hAbove x).val = range y.val
    rw [liftRamseyStem_range, range_enumerateIncreasing, ← show g = (enumerateIncreasing L hL).val from rfl, image]
    apply Subset.antisymm
    · exact union_subset hy.1 diff_subset
    · intro z hz
      by_cases hzs : z ∈ (s : Set ℕ)
      · exact Or.inl hzs
      · exact Or.inr ⟨hz, hzs⟩

end HypersmoothCounterexamples.Comparisons
