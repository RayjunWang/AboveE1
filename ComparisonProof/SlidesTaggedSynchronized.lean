import ComparisonProof.SlidesTaggedAssembly

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem taggedPaddedOverlap_all_common {I : Finset ℕ} {r L : ℕ}
    {X Y : TaggedPaddedWord I r L} (h : taggedPaddedOverlap X Y)
    (u v : Fin r) (he : X.1.val.val u = Y.1.val.val v) :
    X.2 u = Y.2 v := by
  have hv : v.val+1 < r := by
    by_contra! hn
    have hl : v.val+1 = r := by omega
    have hx : X.1.val.val u ≤ X.1.val.val v := X.1.val.property.1.monotone (by
      change u.val ≤ v.val
      have := u.isLt
      omega)
    have hlt := h.1.2 v hl
    omega
  let v' : Fin r := ⟨v.val+1,hv⟩
  have hx : X.1.val.val v' = Y.1.val.val v := h.1.1 v v' rfl
  have hu : u = v' := X.1.val.property.1.injective (he.trans hx.symm)
  subst u
  exact h.2 v v' rfl

theorem appendTaggedTail_common_label {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I) (defaults : ℕ → Cantor)
    {X Y : TaggedCorridorTailProduct I N} {j : Fin k} (h : taggedTailAdjacent j X Y)
    (v w : ShellPosition k)
    (he : shellPositionLetter (appendTaggedTail head X) v =
      shellPositionLetter (appendTaggedTail head Y) w) :
    appendTaggedTailLabels head defaults X v.1 v.2.1 v.2.2 =
      appendTaggedTailLabels head defaults Y w.1 w.2.1 w.2.2 := by
  rcases v with ⟨n,i,u⟩
  rcases w with ⟨l,h',v⟩
  change (appendTaggedTail head X n i).val u = (appendTaggedTail head Y l h').val v at he
  have hLeft := (appendTaggedTail head X n i).property.2 u
  have hRight := (appendTaggedTail head Y l h').property.2 v
  rw [← he] at hRight
  obtain ⟨rfl,rfl⟩ := orderedSlideAlphabets_mem_unique hI hLeft hRight
  by_cases hn : N ≤ n
  · simp only [appendTaggedTailLabels,dif_pos hn]
    have hWord : (X i ⟨n,hn⟩).1.val.val u = (Y i ⟨n,hn⟩).1.val.val v :=
      by simpa only [appendTaggedTail,dif_pos hn] using he
    by_cases hj : i=j
    · subst i
      exact taggedPaddedOverlap_all_common (h.2 ⟨n,hn⟩) u v hWord
    · have hComp := congrFun (h.1 i hj) ⟨n,hn⟩
      rw [← hComp] at hWord ⊢
      rw [(X i ⟨n,hn⟩).1.val.property.1.injective hWord]
  · simp only [appendTaggedTailLabels,dif_neg hn]
    exact congrArg defaults (by simpa only [appendTaggedTail,dif_neg hn] using he)

theorem exists_synchronizedTailTags {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I) (defaults : ℕ → Cantor)
    {X Y : TaggedCorridorTailProduct I N} {j : Fin k} (h : taggedTailAdjacent j X Y) :
    ∃ r : ℕ → Cantor,
      (∀ n j q, r ((appendTaggedTail head X n j).val q) = appendTaggedTailLabels head defaults X n j q) ∧
      (∀ n j q, r ((appendTaggedTail head Y n j).val q) = appendTaggedTailLabels head defaults Y n j q) := by
  classical
  let wX := appendTaggedTail head X
  let wY := appendTaggedTail head Y
  let tX := appendTaggedTailLabels head defaults X
  let tY := appendTaggedTailLabels head defaults Y
  let r := extendShellTags wX tX (extendShellTags wY tY defaults)
  refine ⟨r,extendShellTags_agree hI _ _ _,fun n i q => ?_⟩
  let m := (wY n i).val q
  change r m = tY n i q
  by_cases he : ∃ p, shellPositionLetter wX p = m
  · have h := appendTaggedTail_common_label hI head defaults h he.choose ⟨n,i,q⟩ he.choose_spec
    simpa only [r,extendShellTags,dif_pos he] using h
  · have hRest : r m = extendShellTags wY tY defaults m := by
      unfold r
      simp only [extendShellTags,dif_neg he]
    exact hRest.trans (extendShellTags_agree hI wY tY defaults n i q)

def EvalTagsExtensional {k D : ℕ} {I : SlideAlphabets k} {A : Type*}
    (g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A) : Prop :=
  ∀ (w : WholeWordProduct I) (r r' : ℕ → Cantor),
    (∀ n j q, r ((w n j).val q) = r' ((w n j).val q)) →
    g (wholeWordsAsPacked w,r) = g (wholeWordsAsPacked w,r')

theorem evaluateTaggedTail_from_tags {k D N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ} {A : Type*}
    (hI : orderedSlideAlphabets I b)
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hG : EvalTagsExtensional g) (head : WholeWordProduct I) (defaults : ℕ → Cantor)
    (X : TaggedCorridorTailProduct I N) (r : ℕ → Cantor)
    (hr : ∀ n j q, r ((appendTaggedTail head X n j).val q) = appendTaggedTailLabels head defaults X n j q) :
    evaluateTaggedTail g head defaults X = g (wholeWordsAsPacked (appendTaggedTail head X),r) := by
  apply hG
  intro n j q
  change extendShellTags _ _ _ _ = _
  rw [extendShellTags_agree hI]
  exact (hr n j q).symm

theorem assembleTaggedTail_eq {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I)
    (X : TaggedCorridorTailProduct I N) :
    assembleWords hI (appendTaggedTail head X) =
      corridorTester hI (assembleWords_mem hI head) (fun j n => (X j n).1) := by
  funext j
  apply shellWords_injective
  intro n
  rw [assembleWords_shell]
  by_cases hn : N ≤ n
  · rw [corridorTester_tail_word _ _ _ _ _ hn]
    simp [appendTaggedTail,hn]
  · rw [corridorTester_head_word _ _ _ n (Nat.lt_of_not_ge hn) j,assembleWords_shell]
    simp [appendTaggedTail,hn]

theorem taggedAdjacent_paddedSlide {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I)
    {X Y : TaggedCorridorTailProduct I N} {j : Fin k} (h : taggedTailAdjacent j X Y) :
    paddedSlide I N j (assembleWords hI (appendTaggedTail head X))
      (assembleWords hI (appendTaggedTail head Y)) := by
  rw [assembleTaggedTail_eq,assembleTaggedTail_eq]
  exact corridorTester_paddedSlide hI (assembleWords_mem hI head) j
    (fun i hi => funext fun n => congrArg Prod.fst (congrFun (h.1 i hi) n))
    (fun n => (h.2 n).1)

theorem wordOfTester_assemble {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I)
    (hm : assembleWords hI w ∈ slideBox I) :
    wordOfTester hm = w := by
  funext n i
  apply Subtype.ext
  exact assembleWords_shell hI w n i

end HypersmoothCounterexamples.Comparisons
