import ComparisonProof.SlidesPackedBoxes

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem finite_ramsey_constant {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] {g : Increasing → A} (hg : Measurable g) (s : Finset ℕ)
    {R : Set ℕ} (hR : R.Infinite) (habove : Above s R) :
    ∃ M ⊆ R, M.Infinite ∧
      ∀ x ∈ ramseyNeighborhood s M, ∀ y ∈ ramseyNeighborhood s M, g x = g y := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let C (c : A) := {x | g x = c}
  let P (c : A) (M : Set ℕ) := ramseyNeighborhood s M ⊆ C c ∨ ramseyNeighborhood s M ⊆ (C c)ᶜ
  have hmono (c : A) (L M : Set ℕ) (hML : M ⊆ L) : P c L → P c M :=
    Or.imp ((ramseyNeighborhood_mono s hML).trans) ((ramseyNeighborhood_mono s hML).trans)
  have hthin (c : A) (_hc : c ∈ (Finset.univ : Finset A)) (L : Set ℕ) (hLR : L ⊆ R)
      (hL : L.Infinite) : ∃ M ⊆ L, M.Infinite ∧ P c M :=
    galvinPrikry (hg (measurableSet_singleton c)) s L hL (habove.mono hLR)
  obtain ⟨M,hMR,hM,hP⟩ := thin_finset Finset.univ P hmono R hR hthin
  refine ⟨M,hMR,hM,?_⟩
  intro x hx y hy
  rcases hP (g x) (Finset.mem_univ _) with hall | hnone
  · exact (hall hy).symm
  · exact (hnone hx rfl).elim

/-- Thin a reservoir at each shell, and put all of the next shell's
alphabets in the thinned reservoir. -/
theorem selectSlideAlphabets {k : ℕ} {L : Set ℕ} (hL : L.Infinite) (b : ℕ → ℕ)
    (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hThin : ∀ n (s : RamseyStage L), ∃ R ⊆ s.pool, R.Infinite ∧ P n s.stem R) :
    ∃ I : SlideAlphabets k, orderedSlideAlphabets I b ∧ (∀ n j, (I n j : Set ℕ) ⊆ L) ∧
      ∀ n, ∃ (stem : Finset ℕ) (pool : Set ℕ), P n stem pool ∧
        (∀ m < n, ∀ j, I m j ⊆ stem) ∧
        (∀ m ≥ n, ∀ j, (I m j : Set ℕ) ⊆ pool) := by
  classical
  let R (n : ℕ) (s : RamseyStage L) := (hThin n s).choose
  have hR (n : ℕ) (s : RamseyStage L) :
      R n s ⊆ s.pool ∧ (R n s).Infinite ∧ P n s.stem (R n s) := (hThin n s).choose_spec
  let width (n : ℕ) : ℕ := 2 * b n + 1
  let word (n : ℕ) (s : RamseyStage L) := enumerateIncreasing (R n s) (hR n s).2.1
  have word_mem (n : ℕ) (s : RamseyStage L) (i : ℕ) : (word n s).val i ∈ R n s := by
    rw [← range_enumerateIncreasing (R n s) (hR n s).2.1]
    exact mem_range_self _
  let pick (n : ℕ) (s : RamseyStage L) (j : Fin k) :=
    (Finset.univ : Finset (Fin (width n))).image (fun a => (word n s).val (j.val * width n + a.val))
  have pick_mem (n : ℕ) (s : RamseyStage L) (j : Fin k) {x : ℕ} (hx : x ∈ pick n s j) :
      x ∈ R n s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact word_mem n s _
  have pick_card (n : ℕ) (s : RamseyStage L) (j : Fin k) : (pick n s j).card = width n := by
    change ((Finset.univ : Finset (Fin (width n))).image
      (fun a => (word n s).val (j.val * width n + a.val))).card = _
    rw [Finset.card_image_of_injective]
    · simp
    · intro i t h
      apply Fin.ext
      have h' := (word n s).property.injective h
      omega
  have pick_order (n : ℕ) (s : RamseyStage L) (i j : Fin k) (hij : i < j) :
      ∀ x ∈ pick n s i, ∀ y ∈ pick n s j, x < y := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    apply (word n s).property
    have hi : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hinc := Nat.mul_le_mul_right (width n) hi
    rw [Nat.add_mul,one_mul] at hinc
    have ha := a.isLt
    omega
  let nextStem (n : ℕ) (s : RamseyStage L) := s.stem ∪ Finset.univ.biUnion (pick n s)
  let next (n : ℕ) (s : RamseyStage L) : RamseyStage L :=
    { stem := nextStem n s
      pool := R n s ∩ Ioi ((nextStem n s).sup id)
      subset_base := inter_subset_left.trans ((hR n s).1.trans s.subset_base)
      infinite_pool := tail_infinite (hR n s).2.1 _
      stem_below := by
        intro x hx y hy
        exact (Finset.le_sup (f := id) hx).trans_lt hy.2 }
  let initial : RamseyStage L :=
    { stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL, stem_below := by
        intro _ h
        simp at h }
  let S : ℕ → RamseyStage L := Nat.rec initial next
  let I : SlideAlphabets k := fun n => pick n (S n)
  have hPool : Antitone (fun n => (S n).pool) :=
    antitone_nat_of_succ_le fun n => inter_subset_left.trans (hR n (S n)).1
  have hStem : Monotone (fun n => (S n).stem) :=
    monotone_nat_of_le_succ fun n => Finset.subset_union_left
  have hPickStem (n : ℕ) (j : Fin k) : I n j ⊆ (S (n+1)).stem := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
  have hPickPool (n : ℕ) (j : Fin k) : (I n j : Set ℕ) ⊆ (S n).pool :=
    fun x hx => (hR n (S n)).1 (pick_mem n (S n) j hx)
  refine ⟨I,⟨fun n j => pick_card n (S n) j,?_⟩,
    fun n j => (hPickPool n j).trans (S n).subset_base, ?_⟩
  · intro n m i j h x hx y hy
    rcases h with hnm | ⟨rfl,hij⟩
    · exact (S m).stem_below x (hStem (Nat.succ_le_of_lt hnm) (hPickStem n i hx))
        y (hPickPool m j hy)
    · exact pick_order n (S n) i j hij x hx y hy
  · intro n
    refine ⟨(S n).stem,R n (S n),(hR n (S n)).2.2,
      fun m hm j => (hPickStem m j).trans (hStem (Nat.succ_le_of_lt hm)),?_⟩
    intro m hm j
    by_cases hnm : m=n
    · subst m
      exact fun _ hx => pick_mem n (S n) j hx
    · have hs : n+1 ≤ m := by omega
      exact (hPickPool m j).trans ((hPool hs).trans inter_subset_left)

theorem packedPlain_mem_neighborhood {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k}
    {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b) (w : PackedSlideBox I none)
    (N : ℕ) {stem : Finset ℕ} {pool : Set ℕ}
    (hStem : ∀ n < N, ∀ j, I n j ⊆ stem)
    (hPool : ∀ n ≥ N, ∀ j, (I n j : Set ℕ) ⊆ pool) :
    ∃ st : Finset ℕ, st ⊆ stem ∧
      streamOfPackedBox hk hI none w ∈ ramseyNeighborhood st pool ∧
      ∀ u : PackedSlideBox I none, (∀ n < N, ∀ j, w n j = u n j) →
        streamOfPackedBox hk hI none u ∈ ramseyNeighborhood st pool := by
  classical
  let cut := packedStart (slideSlotWidth hk none) (k*N)
  let st := (Finset.range cut).image (streamOfPackedBox hk hI none w).val
  have hindex (p : ℕ) :
      (packedBlock (slideSlotWidth hk none) (slideSlotWidth_pos hk none) p)/k < N ↔ p < cut := by
    rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm, packedBlock_lt_iff]
  have hHeadMem (p : ℕ) (hp : p < cut) : (streamOfPackedBox hk hI none w).val p ∈ stem := by
    let q := packedBlock (slideSlotWidth hk none) (slideSlotWidth_pos hk none) p
    let j : Fin k := ⟨q%k,Nat.mod_lt _ hk⟩
    exact hStem (q/k) ((hindex p).mpr hp) j
      ((w (q/k) j).property.2 (packedColumn (slideSlotWidth hk none) (slideSlotWidth_pos hk none) p))
  have hNeighbor (u : PackedSlideBox I none) (he : ∀ p < cut,
      (streamOfPackedBox hk hI none w).val p = (streamOfPackedBox hk hI none u).val p) :
      streamOfPackedBox hk hI none u ∈ ramseyNeighborhood st pool := by
    constructor
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      rw [he p (Finset.mem_range.mp hp)]
      exact mem_range_self _
    · rintro _ ⟨p,rfl⟩
      by_cases hp : p < cut
      · left
        rw [← he p hp]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hp)
      · right
        let q := packedBlock (slideSlotWidth hk none) (slideSlotWidth_pos hk none) p
        let j : Fin k := ⟨q%k,Nat.mod_lt _ hk⟩
        exact hPool (q/k) (Nat.le_of_not_lt fun h => hp ((hindex p).mp h)) j
          ((u (q/k) j).property.2 (packedColumn (slideSlotWidth hk none) (slideSlotWidth_pos hk none) p))
  refine ⟨st, ?_, hNeighbor w (by simp),fun u hu => hNeighbor u ?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hHeadMem p (Finset.mem_range.mp hp)
  · exact streamOfPackedBox_agreeBefore hk hI none hu

end HypersmoothCounterexamples.Comparisons

