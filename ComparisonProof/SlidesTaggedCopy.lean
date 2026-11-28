import ComparisonProof.SlidesTaggedStabilize
import ComparisonProof.TaggedTester

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def padTagPrefix (d : ℕ) (base tag : Cantor) : Cantor :=
  fun p => if p<d then base p else tag (p-d)

theorem padTagPrefix_continuous (d : ℕ) (base : Cantor) :
    Continuous (padTagPrefix d base) := by
  apply continuous_pi
  intro p
  by_cases hp : p<d
  · simpa [padTagPrefix,hp] using (continuous_const : Continuous (fun _ : Cantor => base p))
  · simpa [padTagPrefix,hp] using (continuous_apply (p-d) : Continuous (fun x : Cantor => x (p-d)))

theorem padTagPrefix_injective (d : ℕ) (base : Cantor) :
    Function.Injective (padTagPrefix d base) := by
  intro x y h
  funext p
  have he := congrFun h (d+p)
  simpa [padTagPrefix,show ¬ d+p<d by omega] using he

def middleLetter {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j : Fin k) (n : {n : ℕ // N ≤ n}) : ℕ :=
  (corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) false false).val.val
    ⟨n.val/2,by omega⟩

theorem middleLetter_mem {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j : Fin k) (n : {n : ℕ // N ≤ n}) : middleLetter hI hBounds j n ∈ I n.val j :=
  (corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) false false).val.property.2 _

theorem middleLetter_rank {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j : Fin k) (n : {n : ℕ // N ≤ n}) :
    alphabetRank (I n.val j) (middleLetter hI hBounds j n) = b n.val+4*(n.val/2) := by
  rw [middleLetter,corridorStartWord_rank]
  change ((b n.val : ℤ) + 4 * ((n.val/2 : ℕ):ℤ)).toNat = b n.val+4*(n.val/2)
  omega

theorem middleLetter_injective {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k) :
    Function.Injective (middleLetter (N := N) hI hBounds j) := by
  intro n n' he
  apply Subtype.ext
  exact (orderedSlideAlphabets_mem_unique hI (middleLetter_mem hI hBounds j n)
    (he ▸ middleLetter_mem hI hBounds j n')).1

noncomputable def middleRawTags {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults : ℕ → Cantor) (r : ℕ → Cantor) (m : ℕ) : Cantor := by
  classical
  exact if h : ∃ n : {n : ℕ // N ≤ n}, middleLetter hI hBounds j n = m then
      padTagPrefix (depth h.choose.val) (defaults m) (r (h.choose.val-N))
    else defaults m

theorem middleRawTags_at {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r : ℕ → Cantor) (n : {n : ℕ // N ≤ n}) :
    middleRawTags (N := N) hI hBounds j depth defaults r (middleLetter hI hBounds j n) =
      padTagPrefix (depth n.val) (defaults (middleLetter hI hBounds j n)) (r (n.val-N)) := by
  have h : ∃ n' : {n : ℕ // N ≤ n}, middleLetter hI hBounds j n'=middleLetter hI hBounds j n := ⟨n,rfl⟩
  have he : h.choose = n := middleLetter_injective hI hBounds j h.choose_spec
  simp only [middleRawTags,dif_pos h,he]

theorem middleRawTags_continuous {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults : ℕ → Cantor) :
    Continuous (middleRawTags (N := N) hI hBounds j depth defaults) := by
  apply continuous_pi
  intro m
  classical
  by_cases h : ∃ n : {n : ℕ // N ≤ n}, middleLetter hI hBounds j n = m
  · simpa only [middleRawTags,dif_pos h] using
      (padTagPrefix_continuous (depth h.choose.val) (defaults m)).comp (continuous_apply (h.choose.val-N))
  · simpa only [middleRawTags,dif_neg h] using (continuous_const : Continuous (fun _ : ℕ → Cantor => defaults m))

theorem middleRawTags_at_other {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r : ℕ → Cantor)
    (n : ℕ) (i : Fin k) {m : ℕ} (hm : m∈I n i)
    (hOther : n<N ∨ i≠j ∨ alphabetRank (I n i) m ≠ b n+4*(n/2)) :
    middleRawTags (N := N) hI hBounds j depth defaults r m = defaults m := by
  classical
  have hn : ¬ ∃ t : {n : ℕ // N ≤ n}, middleLetter hI hBounds j t = m := by
    rintro ⟨t,rfl⟩
    obtain ⟨ht,hi⟩ := orderedSlideAlphabets_mem_unique hI hm (middleLetter_mem hI hBounds j t)
    subst n i
    have := t.property
    rcases hOther with hh | hh | hh
    · omega
    · exact hh rfl
    · exact hh (middleLetter_rank hI hBounds j t)
  simp only [middleRawTags,dif_neg hn]

theorem middleRawTags_agree {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r : ℕ → Cantor) :
    TailTagsAgree (N := N) I b depth j (middleRawTags (N := N) hI hBounds j depth defaults r) defaults := by
  refine ⟨fun n _ i m hm h => middleRawTags_at_other hI hBounds j depth defaults r n i hm (Or.inr h),?_⟩
  intro n hn i m hm p hp
  classical
  by_cases he : ∃ t : {n : ℕ // N ≤ n}, middleLetter hI hBounds j t = m
  · obtain ⟨t,rfl⟩ := he
    obtain ⟨ht,hi⟩ := orderedSlideAlphabets_mem_unique hI hm (middleLetter_mem hI hBounds j t)
    subst n i
    rw [middleRawTags_at,padTagPrefix,if_pos hp]
  · simp only [middleRawTags,dif_neg he]

theorem middleRawTags_late {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r s : ℕ → Cantor)
    {n L : ℕ} (hL : N+L ≤ n) (hr : ∀ l ≥ L, r l = s l)
    (i : Fin k) {m : ℕ} (hm : m∈I n i) :
    middleRawTags (N := N) hI hBounds j depth defaults r m =
      middleRawTags (N := N) hI hBounds j depth defaults s m := by
  classical
  by_cases he : ∃ t : {n : ℕ // N ≤ n}, middleLetter hI hBounds j t = m
  · obtain ⟨t,rfl⟩ := he
    obtain ⟨ht,hi⟩ := orderedSlideAlphabets_mem_unique hI hm (middleLetter_mem hI hBounds j t)
    subst n i
    rw [middleRawTags_at,middleRawTags_at,hr _ (by omega)]
  · simp only [middleRawTags,dif_neg he]

def taggedReferenceWords {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) : WholeWordProduct I :=
  appendTaggedTail head (taggedReferenceTail (N := N) hI hBounds (fun _ _ => false))

theorem taggedReferenceWords_eq {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (r : ℕ → Cantor) :
    appendTaggedTail head (taggedReferenceTail (N := N) hI hBounds r) =
      taggedReferenceWords (N := N) hI hBounds head := by
  funext n j
  by_cases hn : N ≤ n <;> simp [appendTaggedTail,taggedReferenceWords,taggedReferenceTail,tagPaddedWord,hn]

theorem taggedReference_observes_middle {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (n : {n : ℕ // N ≤ n})
    (v : Quadrant (k+1)) (hCoord : slideCoordinate j v = (n.val-n.val/2,n.val/2)) :
    (slideName (assembleWords hI (taggedReferenceWords (N := N) hI hBounds head)) v).2 j =
      middleLetter hI hBounds j n := by
  change planarLabel ((assembleWords hI (taggedReferenceWords (N := N) hI hBounds head)) j)
    (slideCoordinate j v) = _
  rw [hCoord]
  change shellWord _ n.val (⟨n.val/2,by omega⟩ : Fin (n.val+1)) = _
  rw [assembleWords_shell]
  simp [taggedReferenceWords,appendTaggedTail,n.property,taggedReferenceTail,tagPaddedWord,middleLetter]

theorem slideName_letter_mem {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (h : x ∈ slideBox I) (a : Quadrant (k+1)) (j : Fin k) :
    (slideName x a).2 j ∈ I (slideGrade a) j :=
  h _ j ⟨a j.succ,Nat.lt_succ_of_le (le_slideGrade a j.succ)⟩

noncomputable def middleTagCopy {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (depth : ℕ → ℕ) (defaults : ℕ → Cantor)
    (combine : (Fin k → Cantor) → Cantor) (tag : ℕ → Cantor → Cantor)
    (r : ℕ → Cantor) : Quadrant (k+1) → Cantor :=
  taggedTesterEncoding combine
    (assembleWords hI (taggedReferenceWords (N := N) hI hBounds head),
      fun m => tag m (middleRawTags (N := N) hI hBounds j depth defaults r m))

theorem middleTagCopy_isEmbedding {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (depth : ℕ → ℕ) (defaults : ℕ → Cantor)
    (combine : (Fin k → Cantor) → Cantor) (hc : Continuous combine) (hci : Function.Injective combine)
    (tag : ℕ → Cantor → Cantor) (hTag : ∀ m, Topology.IsEmbedding (tag m)) :
    Topology.IsEmbedding (middleTagCopy (N := N) hI hBounds head j depth defaults combine tag) := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · exact (taggedTesterEncoding_continuous hc).comp <| continuous_const.prodMk <|
      continuous_pi fun m => (hTag m).continuous.comp <|
        (continuous_apply m).comp (middleRawTags_continuous (N := N) hI hBounds j depth defaults)
  · intro r s he
    funext t
    let n : {n : ℕ // N ≤ n} := ⟨N+t,by omega⟩
    obtain ⟨v,hv⟩ := slideCoordinate_surjective j (n.val-n.val/2,n.val/2)
    have hm := taggedReference_observes_middle hI hBounds head j n v hv
    have hEval := tagLetter_injective (congrFun he v)
    have hTogether := congrFun (hci (congrArg Prod.snd hEval)) j
    change tag _ (middleRawTags (N := N) hI hBounds j depth defaults r _) =
      tag _ (middleRawTags (N := N) hI hBounds j depth defaults s _) at hTogether
    rw [hm] at hTogether
    have hRaw := (hTag _).injective hTogether
    rw [middleRawTags_at,middleRawTags_at] at hRaw
    have hh := padTagPrefix_injective _ _ hRaw
    simpa [n] using hh

theorem middleTagCopy_reduces {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (depth : ℕ → ℕ) (defaults : ℕ → Cantor)
    (combine : (Fin k → Cantor) → Cantor) (hc : Function.Injective combine)
    (tag : ℕ → Cantor → Cantor) (hTag : ∀ m, Function.Injective (tag m)) (r s : ℕ → Cantor) :
    E1 r s ↔ ShiftRel (k+1) Cantor
      (middleTagCopy (N := N) hI hBounds head j depth defaults combine tag r)
      (middleTagCopy (N := N) hI hBounds head j depth defaults combine tag s) := by
  let w := taggedReferenceWords (N := N) hI hBounds head
  let x := assembleWords hI w
  let R (z : ℕ → Cantor) (m : ℕ) := tag m (middleRawTags (N := N) hI hBounds j depth defaults z m)
  change E1 r s ↔ ShiftRel (k+1) Cantor (taggedTesterEncoding combine (x,R r))
    (taggedTesterEncoding combine (x,R s))
  rw [← taggedTesterEncoding_iff hc]
  constructor
  · rintro ⟨L,hL⟩
    let a : Quadrant (k+1) := Fin.cons (N+L) (fun _ : Fin k => 0)
    have ha : slideGrade a = N+L := by simp [slideGrade,a,Fin.sum_univ_succ]
    refine ⟨a,a,rfl,rfl,fun v => ?_⟩
    funext i
    let m := (slideName x (v+a)).2 i
    have hm := slideName_letter_mem (assembleWords_mem hI w) (v+a) i
    have hg : N+L ≤ slideGrade (v+a) := by rw [slideGrade_add,ha]; omega
    exact congrArg (tag m) (middleRawTags_late hI hBounds j depth defaults r s hg hL i hm)
  · rintro ⟨a,a',_hGrade,hSh,hTags⟩
    refine ⟨2 * slideGrade a,fun t ht => ?_⟩
    let n : {n : ℕ // N ≤ n} := ⟨N+t,by omega⟩
    let q := n.val/2
    let p := (n.val-q,q)
    let e := slideCoordinate j a
    have he₁ : e.1 ≤ p.1 := by
      have hj := le_slideGrade a j.succ
      dsimp [e,slideCoordinate,p,q,n]
      omega
    have he₂ : e.2 ≤ p.2 := by
      have hj := le_slideGrade a j.succ
      dsimp [e,slideCoordinate,p,q,n]
      omega
    obtain ⟨v,hv⟩ := slideCoordinate_surjective j (p.1-e.1,p.2-e.2)
    have hv' : slideCoordinate j (v+a) = p := by
      rw [slideCoordinate_add,hv]
      exact Prod.ext (Nat.sub_add_cancel he₁) (Nat.sub_add_cancel he₂)
    have hm := taggedReference_observes_middle hI hBounds head j n (v+a) hv'
    have hName : (slideName x (v+a)).2 = (slideName x (v+a')).2 := by
      rw [slideName_observation_add,slideName_observation_add,hSh]
    have htj := congrFun (hTags v) j
    change R r ((slideName x (v+a)).2 j) = R s ((slideName x (v+a')).2 j) at htj
    rw [← congrFun hName j] at htj
    change (slideName x (v+a)).2 j = middleLetter hI hBounds j n at hm
    rw [hm] at htj
    have hRaw := hTag _ htj
    rw [middleRawTags_at,middleRawTags_at] at hRaw
    have hh := padTagPrefix_injective _ _ hRaw
    simpa [n] using hh

theorem evaluateTaggedReference_of_middleTags {k D N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    {A : Type*} {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hG : EvalTagsExtensional g) (head : WholeWordProduct I)
    (j : Fin k) (depth : ℕ → ℕ) (defaults r : ℕ → Cantor) :
    evaluateTaggedTail (N := N) g head defaults
      (taggedReferenceTail hI hBounds (middleRawTags (N := N) hI hBounds j depth defaults r)) =
      g (wholeWordsAsPacked (taggedReferenceWords (N := N) hI hBounds head),
        middleRawTags (N := N) hI hBounds j depth defaults r) := by
  let u := middleRawTags (N := N) hI hBounds j depth defaults r
  let X := taggedReferenceTail (N := N) hI hBounds u
  rw [← taggedReferenceWords_eq hI hBounds head u]
  apply evaluateTaggedTail_from_tags hI hG head defaults X u
  intro n i q
  by_cases hn : N ≤ n
  · simp [appendTaggedTail,appendTaggedTailLabels,hn,taggedReferenceTail,X,tagPaddedWord]
  · simpa [appendTaggedTail,appendTaggedTailLabels,hn] using
      (middleRawTags_at_other hI hBounds j depth defaults r n i ((head n i).property.2 q)
        (Or.inl (Nat.lt_of_not_ge hn)))

end HypersmoothCounterexamples.Comparisons
