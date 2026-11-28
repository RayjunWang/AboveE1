import ComparisonProof.SlidesTaggedCopy

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem read_plain_packedWords_assemble {k : ℕ} (hk : 0 < k)
    {I : SlideAlphabets k} {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b)
    (w : WholeWordProduct I) (side : Bool) :
    readPackedTester hk none side (streamOfPackedBox hk hI none (wholeWordsAsPacked w)) =
      assembleWords hI w := by
  funext j
  apply shellWords_injective
  intro n
  funext q
  rw [read_streamOfPackedBox,assembleWords_shell]
  simp [wholeWordsAsPacked,resizeWord]

noncomputable def packedTaggedOutput {k D : ℕ} (hk : 0 < k)
    {I : SlideAlphabets k} {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b)
    {A : Type*} (f : (Quadrant (k+1) → Cantor) → (Quadrant D → A))
    (combine : (Fin k → Cantor) → Cantor) (tag : ℕ → Cantor → Cantor)
    (z : PackedSlideBox I none × (ℕ → Cantor)) : Quadrant D → A :=
  f (taggedTesterEncoding combine
    (readPackedTester hk none false (streamOfPackedBox hk hI none z.1),fun m => tag m (z.2 m)))

theorem packedTaggedOutput_extensional {k D : ℕ} (hk : 0 < k)
    {I : SlideAlphabets k} {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b)
    {A : Type*} (f : (Quadrant (k+1) → Cantor) → (Quadrant D → A))
    (combine : (Fin k → Cantor) → Cantor) (tag : ℕ → Cantor → Cantor) :
    EvalTagsExtensional (packedTaggedOutput hk hI f combine tag) := by
  intro w r s h
  dsimp only [packedTaggedOutput]
  apply congrArg f
  rw [read_plain_packedWords_assemble hk hI]
  funext v
  have ht : taggedName (assembleWords hI w,fun m => tag m (r m)) v =
      taggedName (assembleWords hI w,fun m => tag m (s m)) v := by
    funext j
    let n := slideGrade v
    let q : Fin (n+1) := ⟨v j.succ,Nat.lt_succ_of_le (le_slideGrade v j.succ)⟩
    have hw : (slideName (assembleWords hI w) v).2 j = (w n j).val q :=
      congrFun (assembleWords_shell hI w n j) q
    unfold taggedName
    dsimp only
    rw [hw,h n j q]
  simp only [taggedTesterEncoding,ht]

theorem cantorToCountableCollapse_of_boxReading {k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N)
    {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hRanks : enoughRanksForClosedWalks b) (hChoices : nonnegativeChoicesFit (k+1) k K)
    (hSigned : signedIdentityChoicesFit hk K)
    (f : (Quadrant (k+1) → Cantor) → (Quadrant (k+1) → ℕ))
    (combine : (Fin k → Cantor) → Cantor) (hc : Continuous combine) (hci : Function.Injective combine)
    (tag : ℕ → Cantor → Cantor) (hTag : ∀ m, Topology.IsEmbedding (tag m))
    (hRead : ∀ v, Continuous (fun z => packedTaggedOutput hk hI f combine tag z v))
    (reading : TaggedElementaryReading N (packedTaggedOutput hk hI f combine tag)) :
    ∃ (η : (ℕ → Cantor) → (Quadrant (k+1) → Cantor)) (a : Quadrant (k+1)),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel (k+1) Cantor (η r) (η s)) ∧
        (∀ r s, forward a (f (η r)) = forward a (f (η s))) := by
  let g := packedTaggedOutput hk hI f combine tag
  let defaults : ℕ → Cantor := fun _ _ => false
  let head := chosenHeadWords hI hRanks
  have hg : EvalTagsExtensional g := packedTaggedOutput_extensional hk hI f combine tag
  obtain ⟨a,a',hCrops⟩ := taggedSlide_uniform_crops hI hRanks hN reading hg defaults
  obtain ⟨depth,hDepth,hPrefix⟩ := exists_uniform_box_tag_depth (slideHeight K) hRead
  have hReg : TaggedFiniteReading (N := N) (evaluateTaggedTail g head defaults) (slideHeight K) depth :=
    taggedFiniteReading_of_prefix head defaults (slideHeight K) depth hPrefix
  obtain ⟨j,crop,hCollapse⟩ :=
    tagged_reference_collapse hk hN hI hBounds hChoices hSigned hCrops hReg hDepth
  let η := middleTagCopy (N := N) hI hBounds head j depth defaults combine tag
  refine ⟨η,crop,middleTagCopy_isEmbedding hI hBounds head j depth defaults combine hc hci tag hTag,
    middleTagCopy_reduces hI hBounds head j depth defaults combine hci tag (fun m => (hTag m).injective),?_⟩
  have hOutput (r : ℕ → Cantor) :
      evaluateTaggedTail (N := N) g head defaults
        (taggedReferenceTail hI hBounds (middleRawTags (N := N) hI hBounds j depth defaults r)) =
        f (η r) := by
    rw [evaluateTaggedReference_of_middleTags hI hBounds hg head j depth defaults r]
    unfold g packedTaggedOutput η middleTagCopy
    rw [read_plain_packedWords_assemble hk hI]
  have hEq (r : ℕ → Cantor) : forward crop (f (η r)) =
      forward crop (evaluateTaggedTail g head defaults (taggedReferenceTail (N := N) hI hBounds defaults)) := by
    have h := hCollapse _ defaults (middleRawTags_agree hI hBounds j depth defaults r)
    rwa [hOutput] at h
  exact fun r s => (hEq r).trans (hEq s).symm

theorem strict_of_cantorToCountableCollapse (d : ℕ)
    (hCollapse : ∀ f : (Quadrant d → Cantor) → (Quadrant d → ℕ),
      Measurable f →
      (∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) →
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
        (∀ r s, forward a (f (η r)) = forward a (f (η s)))) :
    BorelStrict (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  refine ⟨shiftRel_nat_to_cantor d,?_⟩
  rintro ⟨f,hf,hRed⟩
  obtain ⟨η,a,_hEmb,hη,hEq⟩ := hCollapse f hf (fun x y => (hRed x y).mp)
  let r : ℕ → Cantor := fun _ _ => false
  let s : ℕ → Cantor := fun _ _ => true
  have hRelated : ShiftRel d ℕ (f (η r)) (f (η s)) := ⟨a,a,hEq r s⟩
  obtain ⟨n,hn⟩ := (hη r s).mpr ((hRed (η r) (η s)).mpr hRelated)
  have hBool := congrFun (hn n le_rfl) 0
  simp [r,s] at hBool

end HypersmoothCounterexamples.Comparisons
