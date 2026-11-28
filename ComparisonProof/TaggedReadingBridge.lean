import ComparisonProof.ParametricTagBoxes
import ComparisonProof.TaggedCropReading
import ComparisonProof.SlidesTaggedEndpoint
import Solutions.ComparisonFiniteAlphabet

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set

namespace HypersmoothCounterexamples.Comparisons

/-- Simultaneous reading of countably many discrete Borel tests. -/
def ParametricReading : Prop :=
  ∀ q : ℕ → Increasing × TesterTags → ℕ, (∀ j, Measurable (q j)) →
    ∃ M : Set ℕ, M.Infinite ∧ ∃ P : TagRectangle,
      ∀ j, ContinuousOn (q j) (RamseyCone M ×ˢ P.carrier)

theorem ParametricReading.countable {J : Type} [Countable J] [Nonempty J]
    (read : ParametricReading) (q : J → Increasing × TesterTags → ℕ) (h : ∀ j, Measurable (q j)) :
    ∃ M : Set ℕ, M.Infinite ∧ ∃ P : TagRectangle,
      ∀ j, ContinuousOn (q j) (RamseyCone M ×ˢ P.carrier) := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  obtain ⟨M, hM, P, hc⟩ := read (q ∘ e) (fun j => h (e j))
  exact ⟨M, hM, P, fun j => by obtain ⟨n, rfl⟩ := he j; exact hc n⟩

theorem packedTagInput_continuous {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (mark : Option (Fin k)) (P : TagRectangle) :
    Continuous (fun p : PackedSlideBox I mark × TesterTags =>
      (streamOfPackedBox hk hI mark p.1, fun m => P.embed m (p.2 m))) :=
  ((continuous_streamOfPackedBox hk hI mark).comp continuous_fst).prodMk
    (continuous_pi fun m => (P.embedding m).continuous.comp ((continuous_apply m).comp continuous_snd))

theorem packedTagInput_mapped {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (mark : Option (Fin k)) (P : TagRectangle) {M : Set ℕ}
    (hM : ∀ n j, (I n j : Set ℕ) ⊆ M) (p : PackedSlideBox I mark × TesterTags) :
    (streamOfPackedBox hk hI mark p.1, fun m => P.embed m (p.2 m)) ∈ RamseyCone M ×ˢ P.carrier :=
  ⟨streamOfPackedBox_mem hk hI mark p.1 hM, fun m => mem_range_self _⟩

theorem cantorCollapse_of_parametricReading (read : ParametricReading) {k : ℕ} (hk : 0 < k)
    (f : (Quadrant (k + 1) → Cantor) → Quadrant (k + 1) → ℕ) (hf : Measurable f)
    (hom : ∀ x y, ShiftRel (k + 1) Cantor x y → ShiftRel (k + 1) ℕ (f x) (f y)) :
    ∃ (η : (ℕ → Cantor) → (Quadrant (k + 1) → Cantor)) (a : Quadrant (k + 1)),
      Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel (k + 1) Cantor (η r) (η s)) ∧
      (∀ r s, forward a (f (η r)) = forward a (f (η s))) := by
  classical
  obtain ⟨combine, hcc, hci⟩ := exists_continuous_cantorArrayCode (Fin k)
  choose enum cut hm hc using fun j => exists_taggedPackedCropWitness hk j hcc hci hf hom
  let q : Fin k ⊕ Quadrant (k + 1) → Increasing × TesterTags → ℕ :=
    Sum.elim cut (fun v p => taggedPackedOutput hk none false combine f p v)
  have hqm (j : Fin k ⊕ Quadrant (k + 1)) : Measurable (q j) := by
    cases j with
    | inl i => exact hm i
    | inr v => exact (measurable_pi_apply v).comp (taggedPackedOutput_measurable hk none false hcc hf)
  obtain ⟨M, hM, P, readOn⟩ := read.countable q hqm
  obtain ⟨b, K, hb, hr, hchoices, hsigned⟩ := exists_signedIdentityChoices hk
  obtain ⟨I, hI, subM, _⟩ := selectSlideAlphabets (k := k) hM b (fun _ _ _ => True)
    (fun _ s => ⟨s.pool, subset_rfl, s.infinite_pool, True.intro⟩)
  let test (j : Fin k) (p : PackedSlideBox I (some j) × TesterTags) :=
    cut j (streamOfPackedBox hk hI (some j) p.1, fun m => P.embed m (p.2 m))
  have testCont (j : Fin k) : Continuous (test j) :=
    (readOn (.inl j)).comp_continuous (packedTagInput_continuous hk hI (some j) P)
      (packedTagInput_mapped hk hI (some j) P subM)
  letI (n : ℕ) (j l : Fin k) : Finite (IncreasingWord (I n l) (markedWidth (some j) n l)) :=
    increasingWord_finite _ _
  letI (n : ℕ) (j l : Fin k) : CompactSpace (IncreasingWord (I n l) (markedWidth (some j) n l)) :=
    Finite.compactSpace
  choose m depth prefixes using fun j => exists_uniform_word_tag_prefix (testCont j)
  have bound (j : Fin k) : ∃ B : ℕ, ∀ p : PackedSlideBox I (some j) × TesterTags, ∀ i,
      (enum j (test j p)).1 i ≤ B ∧ (enum j (test j p)).2 i ≤ B := by
    let depthAt (n : ℕ) := max (Finset.univ.sup (enum j n).1) (Finset.univ.sup (enum j n).2)
    obtain ⟨B, hB⟩ := bounded_continuous_nat_range
      ((continuous_of_discreteTopology : Continuous depthAt).comp (testCont j))
    refine ⟨B, fun p i => ⟨?_, ?_⟩⟩
    · exact (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_left _ _).trans (hB p))
    · exact (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans (hB p))
  choose B hB using bound
  let N := max 1 (max (Finset.univ.sup m) (Finset.univ.sup B))
  let D := Finset.univ.sup depth
  let base : TesterTags := fun _ _ => false
  let frozen (r : TesterTags) : TesterTags := fun j => tagPrefix (base j) D (r j)
  let tag (j : ℕ) := P.embed j ∘ tagPrefix (base j) D
  let Q : TagRectangle := ⟨tag, fun j => (P.embedding j).comp (tagPrefix_embedding _ _)⟩
  let g := packedTaggedOutput hk hI f combine tag
  have gCont (v : Quadrant (k + 1)) : Continuous (fun z => g z v) := by
    have cp : ContinuousOn (q (.inr v)) (RamseyCone M ×ˢ Q.carrier) :=
      (readOn (.inr v)).mono (fun p h => ⟨h.1, fun j => by
        obtain ⟨x, hx⟩ := h.2 j
        exact ⟨tagPrefix (base j) D x, hx⟩⟩)
    have main : Continuous (fun z : PackedSlideBox I none × TesterTags =>
        q (.inr v) (streamOfPackedBox hk hI none z.1, fun i => Q.embed i (z.2 i))) :=
      cp.comp_continuous (packedTagInput_continuous hk hI none Q)
        (packedTagInput_mapped hk hI none Q subM)
    simpa only [q, Sum.elim_inr, Q, g, packedTaggedOutput, taggedPackedOutput] using main
  let W (j : Fin k) (w : PackedSlideBox I (some j)) := enum j (test j (w, frozen base))
  have reading : TaggedElementaryReading N g := by
    refine ⟨W, ?_, ?_, ?_⟩
    · intro j w i
      have hble : B j ≤ N := (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact ⟨(hB j _ i).1.trans hble, (hB j _ i).2.trans hble⟩
    · intro j w u hu
      have hml : m j ≤ N := (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact congrArg (enum j) (prefixes j w u _ _ (fun n hn => hu n (hn.trans_le hml)) (fun _ _ _ => rfl))
    · intro j w u r he
      let joined : PackedSlideBox I (some j) := fun n => joinShell j (he n)
      let z : Increasing × TesterTags :=
        (streamOfPackedBox hk hI (some j) joined, fun m => tag m (r m))
      have spec := hc j z
      have wd : cut j z = test j (joined, frozen base) := by
        apply prefixes j joined joined (frozen r) (frozen base) (fun _ _ => rfl)
        intro var p hp
        have hpd : p < D := hp.trans_le (Finset.le_sup (Finset.mem_univ j))
        rw [show frozen r var p = base var p from tagPrefix_agrees _ _ _ _ hpd,
          show frozen base var p = base var p from tagPrefix_agrees _ _ _ _ hpd]
      rw [wd] at spec
      unfold taggedPackedOutput z at spec
      rw [read_joinedShells hk hI j he false, read_joinedShells hk hI j he true] at spec
      simp only [Bool.false_eq_true, if_false, if_true] at spec
      dsimp only [W, g, packedTaggedOutput]
      rw [read_plain_packedWords_assemble hk hI, read_plain_packedWords_assemble hk hI]
      exact spec
  exact cantorToCountableCollapse_of_boxReading hk (le_max_left _ _) hI hb hr hchoices hsigned
    f combine hcc hci tag Q.embedding gCont reading

end HypersmoothCounterexamples.Comparisons
