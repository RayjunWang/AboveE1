import ComparisonProof.SlidesCorridorShell

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev CorridorTail {k : ℕ} (I : SlideAlphabets k) (N : ℕ) (j : Fin k) :=
  ∀ n : {n : ℕ // N ≤ n}, PaddedSlideWord (I n.val j) (n.val+1) (slideLength N)

abbrev CorridorTailProduct {k : ℕ} (I : SlideAlphabets k) (N : ℕ) :=
  ∀ j : Fin k, CorridorTail I N j

noncomputable def corridorTester {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : TesterSpace k :=
  slideBoxDecode hI (fun n j =>
    if h : N ≤ n then
      ⟨fun q => (w j ⟨n,h⟩).val.val ⟨q.val,by simpa only [Nat.zero_add] using q.isLt⟩,
        fun _ _ hq => (w j ⟨n,h⟩).val.property.1 hq,
        fun _ => (w j ⟨n,h⟩).val.property.2 _⟩
    else slideBoxEncode hHead n j)

theorem corridorTester_mem {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : corridorTester hI hHead w ∈ slideBox I :=
  slideBoxDecode_mem hI _

theorem corridorTester_tail_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) (j : Fin k) (n : ℕ) (hn : N ≤ n) :
    shellWord ((corridorTester hI hHead w) j) n = (w j ⟨n,hn⟩).val.val := by
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [hn]

theorem corridorTester_head_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) :
    agreeBefore N (corridorTester hI hHead w) head := by
  intro n hn j
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [Nat.not_le_of_lt hn,slideBoxEncode]

theorem corridorTester_paddedSlide {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    {x y : CorridorTailProduct I N} (j : Fin k) (hOther : ∀ i, i ≠ j → x i = y i)
    (hMove : ∀ n : {n : ℕ // N ≤ n}, paddedOverlap (x j n) (y j n)) :
    paddedSlide I N j (corridorTester hI hHead x) (corridorTester hI hHead y) := by
  have hInit : agreeBefore N (corridorTester hI hHead x) (corridorTester hI hHead y) :=
    fun n hn i => (corridorTester_head_word hI hHead x n hn i).trans
      (corridorTester_head_word hI hHead y n hn i).symm
  refine ⟨corridorTester_mem hI hHead x,corridorTester_mem hI hHead y,⟨hInit,?_,?_⟩,?_⟩
  · intro i hi
    apply shellWords_injective
    intro n
    by_cases hn : N ≤ n
    · rw [corridorTester_tail_word hI hHead x i n hn,corridorTester_tail_word hI hHead y i n hn,hOther i hi]
    · exact hInit n (Nat.lt_of_not_le hn) i
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact (hMove ⟨n,hn⟩).1 q.castSucc q.succ rfl
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact ⟨(x j ⟨n,hn⟩).property q,(y j ⟨n,hn⟩).property q⟩

def canonicalCorridorTail {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (N : ℕ) (j₀ : Fin k) (useSlide second : Bool) : CorridorTailProduct I N :=
  fun j n => corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) useSlide
    (decide (second = true ∧ j = j₀))

theorem canonicalCorridorTail_tester_eq {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    {head : TesterSpace k} (hHead : head ∈ slideBox I) (j₀ : Fin k) (useSlide second : Bool)
    (x : TesterSpace k) (hx : x ∈ slideBox I) (hInit : agreeBefore N x head)
    (hrank : ∀ n ≥ N, ∀ j : Fin k, ∀ q : Fin (n+1),
      alphabetRank (I n j) (shellWord (x j) n q) = corridorRank b j₀ useSlide second n j q.val) :
    corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide second) = x := by
  let w := canonicalCorridorTail hI hBounds N j₀ useSlide second
  funext j
  apply shellWords_injective
  intro n
  by_cases hn : N ≤ n
  · funext q
    apply alphabetRank_injectiveOn (I n j) (corridorTester_mem hI hHead w n j q) (hx n j q)
    rw [hrank n hn j q, corridorTester_tail_word hI hHead w j n hn]
    change alphabetRank (I n j)
      (corridorStartWord hBounds hn (I n j) (hI.1 n j) useSlide
        (decide (second = true ∧ j = j₀)) |>.val.val q) = _
    rw [corridorStartWord_rank,corridorRankWindow_at_zero]
  · exact (corridorTester_head_word hI hHead w n (Nat.lt_of_not_le hn) j).trans
      (hInit n (Nat.lt_of_not_le hn) j).symm

theorem canonicalCorridorTail_tester_pair {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j₀ : Fin k} {useSlide : Bool} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j₀ useSlide x y)
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (hHead : head ∈ slideBox I) :
    corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide false) = x ∧
      corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide true) = y := by
  obtain ⟨hx,hy,hxHead,hyHead,hRanks⟩ := hPair
  refine ⟨canonicalCorridorTail_tester_eq hI hBounds hHead j₀ _ _ x hx hxHead ?_,
    canonicalCorridorTail_tester_eq hI hBounds hHead j₀ _ _ y hy hyHead ?_⟩
  · intro n hn j q
    simpa [corridorRank] using (hRanks n hn j q).1
  · intro n hn j q
    have h := (hRanks n hn j q).2
    by_cases hJ : j=j₀
    · cases useSlide <;> simp [corridorRank,hJ] at * <;> omega
    · simpa [corridorRank,hJ] using h

end HypersmoothCounterexamples.Comparisons

