import ComparisonProof.SlidesRankWindow
import ComparisonProof.SlidesPairs

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem alphabetRank_strictMonoOn (I : Finset ℕ) :
    StrictMonoOn (alphabetRank I) (I : Set ℕ) := by
  intro a ha b hb h
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I ha
  obtain ⟨s,rfl⟩ := rankLetter_surjOn I hb
  rw [alphabetRank_rankLetter,alphabetRank_rankLetter]
  exact (rankLetter_strictMono I).lt_iff_lt.mp h

def wordOfTester {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (hx : x ∈ slideBox I) (n : ℕ) (j : Fin k) : IncreasingWord (I n j) (n+1) :=
  ⟨shellWord (x j) n,shellWord_strictMono _ _,hx n j⟩

theorem paddedSlide_overlap_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {j : Fin k}
    {x y : TesterSpace k} (hN : 1 ≤ N) (h : paddedSlide I N j x y)
    (n : ℕ) (hn : N ≤ n) :
    Overlap (wordOfTester h.1 n j) (wordOfTester h.2.1 n j) := by
  constructor
  · intro i t hit
    have hi : i.val < n := by have := t.isLt; omega
    have eq := h.2.2.1.2.2 n hn (⟨i.val,hi⟩ : Fin n)
    change shellWord (x j) n _ = shellWord (y j) n _
    convert eq using 2
    exact Fin.ext hit.symm
  · intro i hi
    have hn' : 0 < n := by omega
    let q : Fin n := ⟨n-1,by omega⟩
    have eq := h.2.2.1.2.2 n hn q
    have hq : q.succ = i := Fin.ext (by dsimp [q]; omega)
    change shellWord (x j) n i < shellWord (y j) n i
    rw [← hq,eq]
    exact shellWord_strictMono (y j) n (by change q.val < q.val + 1; omega)

def joinedWord {I : Finset ℕ} {r : ℕ} (hr : 0 < r) {u v : IncreasingWord I r}
    (h : Overlap u v) : IncreasingWord I (r+1) where
  val := fun i => if hi : i.val < r then u.val ⟨i.val,hi⟩ else v.val ⟨r-1,by omega⟩
  property := by
    constructor
    · intro i j hij
      have hj := j.isLt
      have hlt : i.val < j.val := hij
      by_cases hjr : j.val < r
      · simp only [dif_pos (hlt.trans hjr),dif_pos hjr]
        exact u.property.1 hlt
      · have hi : i.val < r := by omega
        simp only [dif_pos hi,dif_neg hjr]
        let last : Fin r := ⟨r-1,by omega⟩
        have hile : (⟨i.val,hi⟩ : Fin r) ≤ last := by
          change i.val ≤ r-1
          omega
        exact (u.property.1.monotone hile).trans_lt (h.2 last (by change r-1+1=r; omega))
    · intro i
      by_cases hi : i.val < r
      · simpa only [dif_pos hi] using u.property.2 ⟨i.val,hi⟩
      · simpa only [dif_neg hi] using v.property.2 ⟨r-1,by omega⟩

theorem joinedWord_left {I : Finset ℕ} {r : ℕ} (hr : 0 < r)
    {u v : IncreasingWord I r} (h : Overlap u v) (i : Fin r) :
    (joinedWord hr h).val i.castSucc = u.val i := by
  simp [joinedWord,i.isLt]

theorem joinedWord_right {I : Finset ℕ} {r : ℕ} (hr : 0 < r)
    {u v : IncreasingWord I r} (h : Overlap u v) (i : Fin r) :
    (joinedWord hr h).val i.succ = v.val i := by
  by_cases hi : i.val+1 < r
  · have he := h.1 i ⟨i.val+1,hi⟩ rfl
    simpa [joinedWord,hi] using he
  · have he : (⟨r-1,by omega⟩ : Fin r) = i := Fin.ext (by
      change r-1 = i.val
      have := i.isLt
      omega)
    simp [joinedWord,hi,he]

/-- Extend the ranks of one finite word by consecutive integers on both sides. -/
def extendWordRanks (I : Finset ℕ) {r : ℕ} (w : IncreasingWord I (r+1)) (t : ℤ) : ℤ :=
  if t < 0 then (alphabetRank I (w.val 0) : ℤ) + t
  else if ht : t < (r:ℤ)+1 then
    (alphabetRank I (w.val ⟨t.toNat,by omega⟩) : ℤ)
  else (alphabetRank I (w.val (Fin.last r)) : ℤ) + (t-r)

theorem extendWordRanks_val (I : Finset ℕ) {r : ℕ} (w : IncreasingWord I (r+1))
    (q : Fin (r+1)) :
    extendWordRanks I w q.val = alphabetRank I (w.val q) := by
  have hlt : (q.val:ℤ) < (r:ℤ)+1 := by have := q.isLt; omega
  simp [extendWordRanks,hlt]

theorem extendWordRanks_strictMono (I : Finset ℕ) {r : ℕ} (w : IncreasingWord I (r+1)) :
    StrictMono (extendWordRanks I w) := by
  let q (t : Fin (r+1)) := alphabetRank I (w.val t)
  have hq : StrictMono q := fun _ _ h =>
    alphabetRank_strictMonoOn I (w.property.2 _) (w.property.2 _) (w.property.1 h)
  intro i j hij
  change (if i<0 then (q 0:ℤ)+i else if hi : i<(r:ℤ)+1 then
      (q ⟨i.toNat,by omega⟩:ℤ) else (q (Fin.last r):ℤ)+(i-r)) <
    (if j<0 then (q 0:ℤ)+j else if hj : j<(r:ℤ)+1 then
      (q ⟨j.toNat,by omega⟩:ℤ) else (q (Fin.last r):ℤ)+(j-r))
  split_ifs with h₁ h₂ h₃ h₄ h₅
  all_goals try omega
  · have hh := hq.monotone (Fin.zero_le ⟨j.toNat,by omega⟩)
    omega
  · have hh := hq.monotone (Fin.zero_le (Fin.last r))
    omega
  · have hh := hq (show (⟨i.toNat,by omega⟩ : Fin (r+1)) < ⟨j.toNat,by omega⟩ from by
      change i.toNat < j.toNat
      omega)
    omega
  · have hh := hq.monotone (Fin.le_last ⟨i.toNat,by omega⟩)
    omega

theorem walk_padded_overlap_to_slide {I : Finset ℕ} {r N : ℕ} (hr : 0 < r)
    {u v : IncreasingWord I r} (h : Overlap u v)
    (hu : ∀ i, paddedLetter I (slideLength N) (u.val i))
    (hv : ∀ i, paddedLetter I (slideLength N) (v.val i)) :
    Walk Overlap (slideSigns 0 N) u v := by
  let w := joinedWord hr h
  have hw (i : Fin (r+1)) : paddedLetter I (slideLength N) (w.val i) := by
    dsimp [w,joinedWord]
    split
    · exact hu _
    · exact hv _
  let F := extendWordRanks I w
  let hF := extendWordRanks_strictMono I w
  let s := slideSigns 0 N
  have hBound (m : ℕ) : RankWindowBounds I r F (0+total (s.take m)) := by
    intro i
    let p := total (s.take m)
    have hp0 : 0 ≤ p := (prefix_slideSigns (Nat.zero_le N) m).1
    have hpL : p ≤ (slideLength N:ℤ) := by
      have hAbs := total_take_abs_le_length s m
      dsimp [p,slideLength,s] at *
      omega
    let t := p + (i.val:ℤ)
    have ht : 0 ≤ t := by dsimp [t]; omega
    have hi := i.isLt
    simp only [zero_add]
    change 0 ≤ extendWordRanks I w t ∧ (extendWordRanks I w t).toNat < I.card
    unfold extendWordRanks
    rw [if_neg (by omega)]
    split
    · obtain ⟨_,hlo,hhi⟩ := hw (⟨t.toNat,by omega⟩ : Fin (r+1))
      simp
      omega
    · obtain ⟨_,hlo,hhi⟩ := hw (Fin.last r)
      dsimp [t]
      omega
  have hwlk := rankWindowWalk I r F hF s 0 hBound
  have hu' : rankWindow I r F hF 0 (by simpa [total] using hBound 0) = u := by
    apply Subtype.ext
    funext q
    apply alphabetRank_injectiveOn I ((rankWindow I r F hF 0
      (by simpa [total] using hBound 0)).property.2 q) (u.property.2 q)
    rw [rankWindow_rank]
    change (extendWordRanks I w (0+(q.val:ℤ))).toNat = _
    have rep := extendWordRanks_val I w q.castSucc
    rw [zero_add]
    change extendWordRanks I w q.val = _ at rep
    rw [rep,joinedWord_left hr h]
    simp
  have hv' : rankWindow I r F hF (0+total s) (by simpa using hBound s.length) = v := by
    apply Subtype.ext
    funext q
    apply alphabetRank_injectiveOn I ((rankWindow I r F hF (0+total s)
      (by simpa using hBound s.length)).property.2 q) (v.property.2 q)
    rw [rankWindow_rank]
    have rep := extendWordRanks_val I w q.succ
    change (extendWordRanks I w ((0+total s) + q.val)).toNat = _
    rw [show total s = 1 from total_slideSigns 0 N]
    rw [show (0+1:ℤ)+(q.val:ℤ) = ((q.succ.val:ℕ):ℤ) by simp; omega,rep,joinedWord_right hr h]
    simp
  rwa [hu',hv'] at hwlk

end HypersmoothCounterexamples.Comparisons

