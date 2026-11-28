import ComparisonProof.SlidesReading
import ComparisonProof.SlidesJoin
import ComparisonProof.SlidesPaddedWalk

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev WholeWordProduct {k : ℕ} (I : SlideAlphabets k) :=
  ∀ (n : ℕ) (j : Fin k), IncreasingWord (I n j) (n+1)

noncomputable def assembleWords {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) : TesterSpace k :=
  slideBoxDecode hI (fun n j => ⟨fun q => (w n j).val
    ⟨q.val,by simpa only [Nat.zero_add] using q.isLt⟩,
    fun _ _ h => (w n j).property.1 h, fun _ => (w n j).property.2 _⟩)

theorem assembleWords_shell {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) (n : ℕ) (j : Fin k) :
    shellWord ((assembleWords hI w) j) n = (w n j).val := by
  funext q
  unfold assembleWords
  rw [slideBoxDecode_shell]

theorem assembleWords_mem {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) :
    assembleWords hI w ∈ slideBox I := slideBoxDecode_mem hI _

theorem assemble_wordsOfTester {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {x : TesterSpace k} (hx : x ∈ slideBox I) :
    assembleWords hI (wordOfTester hx) = x := by
  funext j
  apply shellWords_injective
  intro n
  rw [assembleWords_shell]
  rfl

/-- An unpadded elementary slide at one component, shell by shell. -/
def shellSlide {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    (w u : ∀ i : Fin k, IncreasingWord (I n i) (n+1)) : Prop :=
  Overlap (w j) (u j) ∧ ∀ i, i ≠ j → w i = u i

def resizeWord {I : Finset ℕ} {r t : ℕ} (w : IncreasingWord I r)
    (h : r=t) : IncreasingWord I t :=
  ⟨fun i => w.val ⟨i.val,by simpa only [h] using i.isLt⟩,
    fun _ _ hlt => w.property.1 hlt, fun _ => w.property.2 _⟩

def joinShell {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    {w u : ∀ i : Fin k, IncreasingWord (I n i) (n+1)}
    (h : shellSlide j w u) (i : Fin k) : IncreasingWord (I n i) (markedWidth (some j) n i) :=
  if hi : i=j then
    by subst i; exact resizeWord (joinedWord (Nat.succ_pos n) h.1) (by simp [markedWidth])
  else resizeWord (w i) (by simp [markedWidth,Ne.symm hi])

theorem joinShell_apply {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    {w u : ∀ i : Fin k, IncreasingWord (I n i) (n+1)} (h : shellSlide j w u)
    (second : Bool) (i : Fin k) (a : Fin (n+1)) :
    (joinShell j h i).val
      ⟨a.val + (if some j = some i ∧ second = true then 1 else 0),by
        have ha := a.isLt
        unfold markedWidth
        by_cases hji : j=i <;> cases second <;> simp [hji] <;> omega⟩ =
      (if second then (u i).val a else (w i).val a) := by
  by_cases hi : i=j
  · subst i
    cases second with
    | false =>
        simpa [joinShell,resizeWord,markedWidth] using joinedWord_left (Nat.succ_pos n) h.1 a
    | true =>
        simpa [joinShell,resizeWord,markedWidth] using joinedWord_right (Nat.succ_pos n) h.1 a
  · have hEq := h.2 i hi
    cases second <;> simp [joinShell,resizeWord,markedWidth,hi,Ne.symm hi,hEq]

theorem joinShell_congr {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    {w u w' u' : ∀ i : Fin k, IncreasingWord (I n i) (n+1)}
    (h : shellSlide j w u) (h' : shellSlide j w' u') (hw : w=w') (hu : u=u') :
    joinShell j h = joinShell j h' := by
  subst w'
  subst u'
  rfl

theorem read_joinedShells {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (j : Fin k) {w u : WholeWordProduct I}
    (h : ∀ n, shellSlide j (w n) (u n)) (second : Bool) :
    readPackedTester hk (some j) second
      (streamOfPackedBox hk hI (some j) (fun n => joinShell j (h n))) =
    assembleWords hI (if second then u else w) := by
  funext i
  apply shellWords_injective
  intro n
  funext a
  rw [read_streamOfPackedBox,assembleWords_shell,joinShell_apply]
  cases second <;> rfl

def chosenHeadWords {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hRank : enoughRanksForClosedWalks b) : WholeWordProduct I :=
  fun n j => rankWindow (I n j) (n+1) id strictMono_id 0
    (headRankBounds _ _ (by have h := hRank n; rw [hI.1] ; omega))

theorem chosen_headPaths {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hRank : enoughRanksForClosedWalks b) :
    ∀ (n : {n : ℕ // n < N}) (j : Fin k),
    Walk Overlap (slideSigns 0 N) (chosenHeadWords hI hRank n.val j)
      (chosenHeadWords hI hRank n.val j) := by
  intro n j
  exact headWord_closed_walk _ n.val N n.property (by rw [hI.1]; exact hRank n.val)

/-- A trajectory moving only the chosen component, with already prescribed
words at every intermediate head shell. -/
theorem lift_paddedSlide_to_shellPath {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I) (j : Fin k)
    (headPath : ∀ (n : {n : ℕ // n<N}), ℕ → IncreasingWord (I n.val j) (n.val+1))
    (hh0 : ∀ n, headPath n 0 = head n.val j)
    (hhEnd : ∀ n, headPath n (slideLength N) = head n.val j)
    (hhStep : ∀ (n : {n : ℕ // n<N}) (a : ℕ) (ha : a < slideLength N),
      oriented Overlap (slideSigns 0 N)[a] (headPath n a) (headPath n (a+1)))
    {x y : TesterSpace k} (hx : agreeBefore N x (assembleWords hI head))
    (hN : 1 ≤ N) (hxy : paddedSlide I N j x y) :
    ∃ p : ℕ → WholeWordProduct I,
      p 0 = wordOfTester hxy.1 ∧ p (slideLength N) = wordOfTester hxy.2.1 ∧
      (∀ m (hm : m < slideLength N) n, oriented (shellSlide j) (slideSigns 0 N)[m]
        (p m n) (p (m+1) n)) ∧
      ∀ (m : ℕ) (n : {n : ℕ // n<N}) (i : Fin k),
        (p m n.val i).val =
          if i=j then fun a => (headPath n m).val a else (head n.val i).val := by
  classical
  have tail_walk (n : {n : ℕ // N ≤ n}) :=
    walk_padded_overlap_to_slide (Nat.succ_pos n.val)
      (paddedSlide_overlap_word hN hxy n.val n.property)
      (fun q => (hxy.2.2.2 n.val n.property q).1) (fun q => (hxy.2.2.2 n.val n.property q).2)
  have tail_seq (n : {n : ℕ // N ≤ n}) := walk_sequence (tail_walk n)
  choose tail ht0 htEnd htStep using tail_seq
  let stepWord (m n : ℕ) : IncreasingWord (I n j) (n+1) :=
    if hn : n<N then headPath ⟨n,hn⟩ m else tail ⟨n,Nat.le_of_not_lt hn⟩ m
  let p (m n : ℕ) : ∀ i : Fin k, IncreasingWord (I n i) (n+1) :=
    Function.update (wordOfTester hxy.1 n) j (stepWord m n)
  have headAgreeX (n : ℕ) (hn : n<N) (i : Fin k) : wordOfTester hxy.1 n i = head n i := by
    apply Subtype.ext
    exact (hx n hn i).trans (assembleWords_shell hI head n i)
  have headAgreeY (n : ℕ) (hn : n<N) (i : Fin k) : wordOfTester hxy.2.1 n i = head n i := by
    apply Subtype.ext
    exact ((hxy.2.2.1.1 n hn i).symm.trans (hx n hn i)).trans (assembleWords_shell hI head n i)
  refine ⟨p,?_,?_,?_,?_⟩
  · funext n i
    by_cases hi : i=j
    · subst i
      by_cases hn : n<N
      · simp [p,stepWord,hn,hh0,headAgreeX n hn j]
      · simp [p,stepWord,hn,ht0]
    · simp [p,Function.update_of_ne hi]
  · funext n i
    by_cases hi : i=j
    · subst i
      by_cases hn : n<N
      · simp [p,stepWord,hn,hhEnd,headAgreeY n hn j]
      · simp [p,stepWord,hn,htEnd,slideLength]
    · simp only [p,Function.update_of_ne hi]
      apply Subtype.ext
      change shellWord (x i) n = shellWord (y i) n
      rw [hxy.2.2.1.2.1 i hi]
  · intro m hm n
    have hw : oriented Overlap (slideSigns 0 N)[m] (stepWord m n) (stepWord (m+1) n) := by
      by_cases hn : n<N
      · simpa [stepWord,hn] using hhStep ⟨n,hn⟩ m hm
      · simpa [stepWord,hn] using htStep ⟨n,Nat.le_of_not_lt hn⟩ m hm
    cases hb : (slideSigns 0 N)[m] with
    | false =>
        refine ⟨?_,fun i hi => by simp [p,Function.update_of_ne hi]⟩
        simpa [oriented,p,hb] using hw
    | true =>
        refine ⟨?_,fun i hi => by simp [p,Function.update_of_ne hi]⟩
        simpa [oriented,p,hb] using hw
  · intro m n i
    by_cases hi : i=j
    · subst i
      simp [p,stepWord,n.property]
    · simp [p,hi,headAgreeX n.val n.property i]

end HypersmoothCounterexamples.Comparisons

