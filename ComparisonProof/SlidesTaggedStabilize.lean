import ComparisonProof.SlidesTaggedSynchronized
import ComparisonProof.SlidesStabilize

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

structure TaggedElementaryReading {k D : ℕ} {A : Type*} {I : SlideAlphabets k}
    (N : ℕ) (g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A) where
  crops : (j : Fin k) → PackedSlideBox I (some j) → Quadrant D × Quadrant D
  cropsBound : ∀ j (w : PackedSlideBox I (some j)) i, (crops j w).1 i ≤ N ∧ (crops j w).2 i ≤ N
  cropsUniform : ∀ j (w u : PackedSlideBox I (some j)), (∀ n < N, w n = u n) → crops j w = crops j u
  cropsWitness : ∀ j (w u : WholeWordProduct I) (r : ℕ → Cantor)
      (h : ∀ n, shellSlide j (w n) (u n)),
    let a := crops j (fun n => joinShell j (h n))
    forward a.1 (g (wholeWordsAsPacked w,r)) = forward a.2 (g (wholeWordsAsPacked u,r))

def taggedStepCrops {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) : Quadrant D × Quadrant D :=
  if hm : m < slideLength N then
    let crops := reading.crops j (directedShellStep p h m hm)
    if (slideSigns 0 N)[m] then crops else crops.swap
  else (0,0)

theorem taggedStepCrops_spec {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (hm : m < slideLength N) (r : ℕ → Cantor) :
    forward (taggedStepCrops reading j p h m).1 (g (wholeWordsAsPacked (p m),r)) =
      forward (taggedStepCrops reading j p h m).2 (g (wholeWordsAsPacked (p (m+1)),r)) := by
  let w := if (slideSigns 0 N)[m] then p m else p (m+1)
  let u := if (slideSigns 0 N)[m] then p (m+1) else p m
  have hu (n : ℕ) : shellSlide j (w n) (u n) := by
    dsimp [w,u]
    have ho := h m hm n
    cases hs : (slideSigns 0 N)[m] <;> simpa [oriented,hs] using ho
  have hw := reading.cropsWitness j w u r hu
  change forward (reading.crops j (directedShellStep p h m hm)).1 (g (wholeWordsAsPacked w,r)) =
    forward (reading.crops j (directedShellStep p h m hm)).2 (g (wholeWordsAsPacked u,r)) at hw
  unfold taggedStepCrops
  simp only [dif_pos hm]
  cases hs : (slideSigns 0 N)[m]
  · simpa [hs,w,u] using hw.symm
  · simpa [hs,w,u] using hw

theorem taggedStepCrops_bound {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (i : Fin D) :
    (taggedStepCrops reading j p h m).1 i ≤ N ∧ (taggedStepCrops reading j p h m).2 i ≤ N := by
  by_cases hm : m < slideLength N
  · have hBound := reading.cropsBound j (directedShellStep p h m hm) i
    cases hs : (slideSigns 0 N)[m]
    · simpa [taggedStepCrops,hm,hs] using hBound.symm
    · simpa [taggedStepCrops,hm,hs] using hBound
  · simp [taggedStepCrops,hm]

theorem taggedStepCrops_unchanged {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    {p q : ℕ → WholeWordProduct I} (hp : SignedShellPath (N := N) j p)
    (hq : SignedShellPath (N := N) j q)
    (he : ∀ m n, n < N → p m n = q m n) (m : ℕ) :
    taggedStepCrops reading j p hp m = taggedStepCrops reading j q hq m := by
  unfold taggedStepCrops
  by_cases hm : m < slideLength N
  · simp only [dif_pos hm]
    have hSame := reading.cropsUniform j (directedShellStep p hp m hm)
      (directedShellStep q hq m hm) (fun n hn => by
        unfold directedShellStep
        apply joinShell_congr j
        · cases hs : (slideSigns 0 N)[m] <;> simp [he _ _ hn]
        · cases hs : (slideSigns 0 N)[m] <;> simp [he _ _ hn])
    rw [hSame]
  · simp [hm]

theorem compose_taggedStepCrops {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (hm : m ≤ slideLength N) (r : ℕ → Cantor) :
    forward (∑ i ∈ Finset.range m,(taggedStepCrops reading j p h i).1) (g (wholeWordsAsPacked (p 0),r)) =
      forward (∑ i ∈ Finset.range m,(taggedStepCrops reading j p h i).2) (g (wholeWordsAsPacked (p m),r)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact forward_pair_concat (ih (Nat.le_of_succ_le hm))
      (taggedStepCrops_spec reading j p h m (Nat.lt_of_succ_le hm) r)

theorem taggedSlide_uniform_crops {k D N : ℕ} {A : Type*} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hI : orderedSlideAlphabets I b) (hRank : enoughRanksForClosedWalks b)
    (hN : 1 ≤ N) (reading : TaggedElementaryReading N g) (hG : EvalTagsExtensional g)
    (defaults : ℕ → Cantor) :
    ∃ a a' : Fin k → Quadrant D,
      TaggedCropWitnesses (evaluateTaggedTail (N := N) g (chosenHeadWords hI hRank) defaults) a a' := by
  classical
  let head := chosenHeadWords hI hRank
  suffices hEach : ∀ j : Fin k, ∃ a b : Quadrant D,
      (∀ i, a i ≤ cropBound N ∧ b i ≤ cropBound N) ∧
      (∀ (X Y : TaggedCorridorTailProduct I N), taggedTailAdjacent j X Y →
        forward a (evaluateTaggedTail g head defaults X) =
        forward b (evaluateTaggedTail g head defaults Y)) by
    choose a b hBound hWitness using hEach
    exact ⟨a,b,hBound,hWitness⟩
  intro j
  choose headPath hStart hEnd hStep using fun n : {n : ℕ // n < N} =>
    walk_sequence (chosen_headPaths hI hRank n j)
  have paths {X Y : TaggedCorridorTailProduct I N} (hAdj : taggedTailAdjacent j X Y) :
      ∃ p : ℕ → WholeWordProduct I,
        p 0 = appendTaggedTail head X ∧ p (slideLength N) = appendTaggedTail head Y ∧
        SignedShellPath (N := N) j p ∧
        ∀ (m : ℕ) (n : {n : ℕ // n<N}) (i : Fin k),
          (p m n.val i).val =
            if i=j then (headPath n m).val else (head n.val i).val := by
    have hPair := taggedAdjacent_paddedSlide hI head hAdj
    have hx : agreeBefore N (assembleWords hI (appendTaggedTail head X)) (assembleWords hI head) := by
      intro n hn i
      rw [assembleWords_shell,assembleWords_shell]
      simp [appendTaggedTail,Nat.not_le_of_lt hn]
    obtain ⟨p,hp₀,hp₁,hps,hph⟩ :=
      lift_paddedSlide_to_shellPath hI head j headPath hStart hEnd hStep hx hN hPair
    exact ⟨p,hp₀.trans (wordOfTester_assemble hI _ _),hp₁.trans (wordOfTester_assemble hI _ _),hps,hph⟩
  by_cases hEx : ∃ X Y : TaggedCorridorTailProduct I N, taggedTailAdjacent j X Y
  · obtain ⟨X₀,Y₀,hAdj₀⟩ := hEx
    obtain ⟨p₀,_hp₀,_hp₁,hps₀,hph₀⟩ := paths hAdj₀
    let S := Finset.range (slideLength N)
    let a := ∑ m ∈ S,(taggedStepCrops reading j p₀ hps₀ m).1
    let a' := ∑ m ∈ S,(taggedStepCrops reading j p₀ hps₀ m).2
    refine ⟨a,a',fun i => ?_,fun X Y hAdj => ?_⟩
    · have hcap : slideLength N * N ≤ cropBound N := by
        unfold cropBound
        rw [Nat.mul_comm (slideLength N)]
        exact Nat.mul_le_mul_right _ (by omega)
      constructor
      · apply le_trans _ hcap
        simp only [a,Finset.sum_apply]
        calc
          _ ≤ ∑ _ ∈ S, N := Finset.sum_le_sum fun m _ => (taggedStepCrops_bound reading j p₀ hps₀ m i).1
          _ = _ := by simp [S,Nat.mul_comm]
      · apply le_trans _ hcap
        simp only [a',Finset.sum_apply]
        calc
          _ ≤ ∑ _ ∈ S, N := Finset.sum_le_sum fun m _ => (taggedStepCrops_bound reading j p₀ hps₀ m i).2
          _ = _ := by simp [S,Nat.mul_comm]
    · obtain ⟨p,hp₀,hp₁,hps,hph⟩ := paths hAdj
      have hHead (m n : ℕ) (hn : n<N) : p m n = p₀ m n := by
        funext i
        apply Subtype.ext
        exact (hph m ⟨n,hn⟩ i).trans (hph₀ m ⟨n,hn⟩ i).symm
      have hCrop (m : ℕ) := taggedStepCrops_unchanged reading j hps hps₀ hHead m
      obtain ⟨r,hX,hY⟩ := exists_synchronizedTailTags hI head defaults hAdj
      have he := compose_taggedStepCrops reading j p hps _ le_rfl r
      simp only [hCrop,hp₀,hp₁] at he
      rwa [evaluateTaggedTail_from_tags hI hG head defaults X r hX,
        evaluateTaggedTail_from_tags hI hG head defaults Y r hY]
  · exact ⟨0,0,fun _ => by simp,fun X Y hAdj => (hEx ⟨X,Y,hAdj⟩).elim⟩

end HypersmoothCounterexamples.Comparisons
