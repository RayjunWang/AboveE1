import ComparisonProof.SlidesTaggedPrefix
import ComparisonProof.SlidesShellPaths

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev ShellTagProduct (k : ℕ) := ∀ n, Fin k → Fin (n+1) → Cantor

abbrev ShellPosition (k : ℕ) := Σ n : ℕ, Fin k × Fin (n+1)

def shellPositionLetter {k : ℕ} {I : SlideAlphabets k} (w : WholeWordProduct I)
    (p : ShellPosition k) : ℕ :=
  (w p.1 p.2.1).val p.2.2

theorem orderedSlideAlphabets_mem_unique {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {n l : ℕ} {j h : Fin k} {m : ℕ}
    (hm : m ∈ I n j) (hm' : m ∈ I l h) : n=l ∧ j=h := by
  have hn : n=l := by
    rcases lt_trichotomy n l with he | he | he
    · exact (lt_irrefl _ (hI.2 n l j h (Or.inl he) m hm m hm')).elim
    · exact he
    · exact (lt_irrefl _ (hI.2 l n h j (Or.inl he) m hm' m hm)).elim
  subst l
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j h with he | he | he
  · exact (lt_irrefl _ (hI.2 n n j h (Or.inr ⟨rfl,he⟩) m hm m hm')).elim
  · exact he
  · exact (lt_irrefl _ (hI.2 n n h j (Or.inr ⟨rfl,he⟩) m hm' m hm)).elim

theorem shellPositionLetter_injective {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) :
    Function.Injective (shellPositionLetter w) := by
  rintro ⟨n,j,q⟩ ⟨l,h,u⟩ he
  have he' : (w n j).val q = (w l h).val u := he
  have hm : (w n j).val q ∈ I n j := (w n j).property.2 q
  have hm' : (w n j).val q ∈ I l h := he' ▸ (w l h).property.2 u
  obtain ⟨rfl,rfl⟩ := orderedSlideAlphabets_mem_unique hI hm hm'
  obtain rfl := (w n j).property.1.injective he'
  rfl

noncomputable def extendShellTags {k : ℕ} {I : SlideAlphabets k} (w : WholeWordProduct I)
    (t : ShellTagProduct k) (δ : ℕ → Cantor) (m : ℕ) : Cantor := by
  classical
  exact if h : ∃ p, shellPositionLetter w p = m then
    t h.choose.1 h.choose.2.1 h.choose.2.2
    else δ m

theorem extendShellTags_agree {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) (t : ShellTagProduct k)
    (δ : ℕ → Cantor) (n : ℕ) (j : Fin k) (q : Fin (n+1)) :
    extendShellTags w t δ ((w n j).val q) = t n j q := by
  have h : ∃ p, shellPositionLetter w p = (w n j).val q := ⟨⟨n,j,q⟩,rfl⟩
  have he : h.choose = ⟨n,j,q⟩ := shellPositionLetter_injective hI w h.choose_spec
  simp only [extendShellTags,dif_pos h]
  exact congrArg (fun p : ShellPosition k => t p.1 p.2.1 p.2.2) he

theorem extendShellTags_eq_bits {k : ℕ} {I : SlideAlphabets k}
    (w : WholeWordProduct I) (t t' : ShellTagProduct k) (δ : ℕ → Cantor) (D : ℕ)
    (h : ∀ n j q p, p < D → t n j q p = t' n j q p) :
    ∀ m p, p < D → extendShellTags w t δ m p = extendShellTags w t' δ m p := by
  classical
  intro m p hp
  unfold extendShellTags
  by_cases hSome : ∃ q, shellPositionLetter w q = m
  · simp only [dif_pos hSome]
    exact h _ _ _ p hp
  · simp [hSome]

def appendTaggedTail {k N : ℕ} {I : SlideAlphabets k} (head : WholeWordProduct I)
    (X : TaggedCorridorTailProduct I N) : WholeWordProduct I :=
  fun n j => if hn : N ≤ n then (X j ⟨n,hn⟩).1.val else head n j

def appendTaggedTailLabels {k N : ℕ} {I : SlideAlphabets k} (head : WholeWordProduct I)
    (δ : ℕ → Cantor) (X : TaggedCorridorTailProduct I N) : ShellTagProduct k :=
  fun n j q => if hn : N ≤ n then (X j ⟨n,hn⟩).2 q else δ ((head n j).val q)

def wholeWordsAsPacked {k : ℕ} {I : SlideAlphabets k} (w : WholeWordProduct I) :
    PackedSlideBox I none :=
  fun n j => resizeWord (w n j) (by simp [markedWidth])

noncomputable def evaluateTaggedTail {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    (g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A)
    (head : WholeWordProduct I) (defaults : ℕ → Cantor) (X : TaggedCorridorTailProduct I N) :
    Quadrant D → A :=
  let w := appendTaggedTail head X
  let t := appendTaggedTailLabels head defaults X
  g (wholeWordsAsPacked w,extendShellTags w t defaults)

theorem taggedFiniteReading_of_prefix {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (head : WholeWordProduct I) (defaults : ℕ → Cantor) (Q depth : ℕ → ℕ)
    (hRead : ∀ l (w : PackedSlideBox I none) (r r' : ℕ → Cantor),
      (∀ m p, p < depth l → r m p = r' m p) →
      ∀ v : Quadrant D, (∀ h, v h ≤ Q l) → g (w,r) v = g (w,r') v) :
    TaggedFiniteReading (N := N) (evaluateTaggedTail g head defaults) Q depth := by
  intro l X Y hW hT v hv
  have hw : appendTaggedTail head X = appendTaggedTail head Y := by
    funext n j
    by_cases hn : N ≤ n <;> simp [appendTaggedTail,hn,hW]
  have ht (n : ℕ) (j : Fin k) (q : Fin (n+1)) (p : ℕ) (hp : p < depth l) :
      appendTaggedTailLabels head defaults X n j q p = appendTaggedTailLabels head defaults Y n j q p := by
    by_cases hn : N ≤ n
    · simpa [appendTaggedTailLabels,hn] using hT j ⟨n,hn⟩ q p hp
    · simp [appendTaggedTailLabels,hn]
  unfold evaluateTaggedTail
  rw [hw]
  exact hRead l _ _ _ (extendShellTags_eq_bits _ _ _ _ _ ht) v hv

end HypersmoothCounterexamples.Comparisons
