import ComparisonProof.SlidesBoxes

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem generous_slideRank_bound {b K : ℕ → ℕ} (hBounds : slideBounds b K) (n : ℕ) :
    4 * (n + 1) + 2 ≤ b n := by
  have h := hBounds.2.2.2 n
  have hle : 20 * (n + 3) ≤
      20 * (slidePeak (n + 1) + (n + 1) + 2) * (K n + 1) := by
    calc
      20 * (n + 3) ≤ 20 * (slidePeak (n + 1) + (n + 1) + 2) :=
        Nat.mul_le_mul_left 20 (by omega)
      _ ≤ 20 * (slidePeak (n + 1) + (n + 1) + 2) * (K n + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Ranks of the two designated tail words before any transport. -/
def corridorRank {k : ℕ} (b : ℕ → ℕ) (j₀ : Fin k) (useSlide second : Bool)
    (n : ℕ) (j : Fin k) (q : ℕ) : ℕ :=
  b n + 4 * q + if second = true ∧ j = j₀ then
    if useSlide then 4 else if q = n / 2 then 1 else 0
  else 0

theorem corridorRank_strictMono {k : ℕ} (b : ℕ → ℕ) (j₀ : Fin k)
    (useSlide second : Bool) (n : ℕ) (j : Fin k) :
    StrictMono (corridorRank b j₀ useSlide second n j) := by
  intro i q hiq
  unfold corridorRank
  by_cases h : second = true ∧ j = j₀
  · cases useSlide
    · simp only [if_pos h, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> omega
    · simp only [if_pos h, ↓reduceIte]
      omega
  · simp only [if_neg h]
    omega

theorem corridorRank_lt {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j₀ : Fin k) (useSlide second : Bool) (n : ℕ) (j : Fin k) {q : ℕ} (hq : q ≤ n) :
    corridorRank b j₀ useSlide second n j q < (I n j).card := by
  have hb := generous_slideRank_bound hBounds n
  rw [hI.1 n j]
  unfold corridorRank
  split
  · cases useSlide <;> simp <;> (try split) <;> omega
  · omega

theorem exists_corridorPair {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    {head : TesterSpace k} (hhead : head ∈ slideBox I) (N : ℕ)
    (j₀ : Fin k) (useSlide : Bool) :
    ∃ x y, corridorPair I head b N j₀ useSlide x y := by
  classical
  let words (side : Bool) : SlideBoxProduct I := fun n j =>
    if n < N then slideBoxEncode hhead n j else
      ⟨fun q => rankLetter (I n j)
        ⟨corridorRank b j₀ useSlide side n j q.val,
          corridorRank_lt hI hBounds j₀ useSlide side n j (by have := q.isLt; omega)⟩,
        fun _ _ h => rankLetter_strictMono _ (corridorRank_strictMono b j₀ useSlide side n j h),
        fun _ => rankLetter_mem _ _⟩
  let point (side : Bool) := slideBoxDecode hI (words side)
  have hHead (side : Bool) : agreeBefore N (point side) head := by
    intro n hn j
    funext q
    rw [show point side = slideBoxDecode hI (words side) from rfl, slideBoxDecode_shell]
    simp [words, hn, slideBoxEncode]
  have hRank (side : Bool) (n : ℕ) (hn : N ≤ n) (j : Fin k) (q : Fin (n+1)) :
      alphabetRank (I n j) (shellWord (point side j) n q) =
        corridorRank b j₀ useSlide side n j q.val := by
    rw [show point side = slideBoxDecode hI (words side) from rfl, slideBoxDecode_shell]
    simp [words, Nat.not_lt_of_ge hn, alphabetRank_rankLetter]
  refine ⟨point false, point true, slideBoxDecode_mem hI _, slideBoxDecode_mem hI _,
    hHead false, hHead true, fun n hn j q => ?_⟩
  refine ⟨?_,?_⟩
  · simp [hRank false n hn j q, corridorRank]
  · rw [hRank true n hn j q]
    by_cases hj : j = j₀
    · cases useSlide <;> simp [corridorRank, hj] <;> omega
    · simp [corridorRank, hj]

theorem corridorPair_positiveSlide {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j₀ : Fin k} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j₀ true x y) : positiveSlide N j₀ x y := by
  classical
  obtain ⟨hx, hy, hxHead, hyHead, hRanks⟩ := hPair
  have hHead : agreeBefore N x y := fun n hn j => (hxHead n hn j).trans (hyHead n hn j).symm
  refine ⟨hHead, ?_, ?_⟩
  · intro j hj
    apply shellWords_injective
    intro n
    by_cases hn : n < N
    · exact hHead n hn j
    · funext q
      apply alphabetRank_injectiveOn _ (hx n j q) (hy n j q)
      have ⟨ha,hb⟩ := hRanks n (Nat.le_of_not_lt hn) j q
      simpa [hj, ha] using hb.symm
  · intro n hn q
    apply alphabetRank_injectiveOn _ (hx n j₀ q.succ) (hy n j₀ q.castSucc)
    rw [(hRanks n hn j₀ q.succ).1, (hRanks n hn j₀ q.castSucc).2]
    simp

theorem corridorPair_not_testerRel {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j false x y) : ¬ TesterRel k x y := by
  classical
  rintro ⟨a, a', hgrade, hshift⟩
  let h := slideGrade a'
  let u := a j.succ
  let v := a' j.succ
  have hu : u ≤ h := by
    change a j.succ ≤ slideGrade a'
    rw [← hgrade]
    exact le_slideGrade a j.succ
  have hv : v ≤ h := le_slideGrade a' j.succ
  let m := N + h + v + 1
  let n := 2 * m
  let t := m - v
  let w := n - h - t
  have hn : N ≤ n := by dsimp [n,m]; omega
  have htm : t + v = m := by dsimp [t,m]; omega
  have hmiddle : m = n / 2 := by dsimp [n]; omega
  have hsum : w + t + h = n := by dsimp [w,t,n,m]; omega
  have hleft : w + (h - u) + (t + u) = n := by omega
  have hright : w + (h - v) + (t + v) = n := by omega
  have h0 := congrArg (fun f : TesterSpace k => planarLabel (f j) (w,t)) hshift
  change planarLabel (increasingShift (slideCoordinate j a) (x j)) (w,t) =
    planarLabel (increasingShift (slideCoordinate j a') (y j)) (w,t) at h0
  rw [planarLabel_increasingShift, planarLabel_increasingShift] at h0
  have hca : slideCoordinate j a = (h - u, u) := by simp [slideCoordinate,h,u,hgrade]
  have hcb : slideCoordinate j a' = (h - v, v) := rfl
  rw [hca,hcb] at h0
  change planarLabel (x j) (w + (h-u), t+u) = planarLabel (y j) (w+(h-v),t+v) at h0
  let qx : Fin (n+1) := ⟨t+u, by omega⟩
  let qy : Fin (n+1) := ⟨t+v, by omega⟩
  have he : shellWord (x j) n qx = shellWord (y j) n qy := by
    unfold shellWord
    have hxs : n - qx.val = w + (h-u) := by change n - (t+u) = _; omega
    have hys : n - qy.val = w + (h-v) := by change n - (t+v) = _; omega
    rw [hxs,hys]
    exact h0
  have hr := congrArg (alphabetRank (I n j)) he
  rw [(hPair.2.2.2.2 n hn j qx).1,(hPair.2.2.2.2 n hn j qy).2] at hr
  have hqy : qy.val = n / 2 := htm.trans hmiddle
  simp [hqy] at hr
  omega

end HypersmoothCounterexamples.Comparisons

