import ComparisonProof.RamseyWordRectangle
import ComparisonProof.ParametricRelative
import ComparisonProof.ParametricWordBorel

set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

private def initialLocatedVariables : LocatedWordSequence FiniteCantorLetter where
  word n := FreeMonoid.of (n, none)
  nonempty n := by simp
  ordered n := by simp
  separated i j hij := by simpa [locatedWordBefore] using hij

private theorem initialLocatedVariables_variable : IsVariableWordSequence initialLocatedVariables := by
  intro n
  exact ⟨(n, none), by simp [initialLocatedVariables], rfl⟩

private theorem stripLocatedWords_continuous : Continuous stripLocatedWords := by
  apply continuous_pi
  intro n
  let strip (w : LocatedWord FiniteCantorLetter) : ProjectionWord FiniteCantorLetter :=
    if h : w.toList ≠ [] then ⟨w.toList.map (fun p => p.2.getD default), by simpa using h⟩
    else ⟨[default], by simp⟩
  have hs : Continuous (fun X : LocatedWordSequence FiniteCantorLetter => strip (X.word n)) :=
    (continuous_of_discreteTopology : Continuous strip).comp (continuous_locatedWord_at n)
  refine hs.congr ?_
  intro X
  exact dif_pos (X.nonempty n)

/-- Every infinite coarsening of the word ends and every independent filling of the tracks
occurs as a constant reduction of the same variable-word sequence. -/
private theorem product_box_color (C : Set (Increasing × (ℕ → Cantor)))
    (hC : MeasurableSet C) :
    ∃ (M : Set ℕ) (Q : TagRectangle), M.Infinite ∧
      (RamseyCone M ×ˢ Q.carrier ⊆ C ∨ RamseyCone M ×ˢ Q.carrier ⊆ Cᶜ) := by
  classical
  let read : LocatedWordSequence FiniteCantorLetter → Increasing × (ℕ → Cantor) :=
    fun X => (wordEnds (stripLocatedWords X), namesToTags (stripLocatedWords X))
  have readContinuous : Continuous read := ((wordEnds_continuous FiniteCantorLetter).prodMk
    namesToTags_continuous).comp stripLocatedWords_continuous
  let q : LocatedWordSequence FiniteCantorLetter → Bool := fun X => if read X ∈ C then true else false
  have hq : Measurable q := Measurable.ite (hC.preimage readContinuous.measurable)
    measurable_const measurable_const
  obtain ⟨X, _, hX, b, monochrome⟩ := locatedWord_borel_homogeneous finiteCantorAlphabet
    finiteCantorAlphabet_mono finiteCantorAlphabet_exhausts q hq initialLocatedVariables
    initialLocatedVariables_variable
  let M := range (wordEnds (locatedTemplate X)).val
  let Q := tagsOfVariableWords X hX
  have color (z : Increasing × (ℕ → Cantor)) (hz : z ∈ RamseyCone M ×ˢ Q.carrier) :
      (if z ∈ C then true else false) = b := by
    choose r hr using hz.2
    obtain ⟨Y, hYX, hY, hFirst, hSecond⟩ := locatedWord_rectangle_covered X hX z.1 hz.1 r
    have eq : read Y = z := Prod.ext hFirst (hSecond.trans (funext hr))
    simpa only [q, eq] using monochrome Y hYX hY
  refine ⟨M, Q, infinite_range_increasing _, ?_⟩
  cases b with
  | false =>
    right
    intro z hz
    by_contra h
    have hzC : z ∈ C := not_not.mp h
    simpa [hzC] using color z hz
  | true =>
    left
    intro z hz
    by_contra h
    simpa [h] using color z hz

theorem parametricHomogeneity : ParametricHomogeneity := by
  classical
  intro C hC s L hL hAbove P
  let g := (enumerateIncreasing L hL).val
  let lift : Increasing × (ℕ → Cantor) → Increasing × (ℕ → Cantor) :=
    fun z => (liftRamseyStem s L hL hAbove z.1, fun i => P.embed i (z.2 i))
  have hlift : Continuous lift := by
    apply Continuous.prodMk ((liftRamseyStem_continuous s L hL hAbove).comp continuous_fst)
    apply continuous_pi
    intro i
    exact (P.embedding i).continuous.comp ((continuous_apply i).comp continuous_snd)
  obtain ⟨M, Q, hM, hom⟩ := product_box_color (lift ⁻¹' C) (hC.preimage hlift.measurable)
  let R : TagRectangle := ⟨fun i => P.embed i ∘ Q.embed i, fun i => (P.embedding i).comp (Q.embedding i)⟩
  refine ⟨g '' M, R, ?_, hM.image (enumerateIncreasing L hL).property.injective.injOn, ?_, ?_⟩
  · exact (image_subset_range g M).trans (range_enumerateIncreasing L hL).le
  · rintro i _ ⟨a, rfl⟩
    exact ⟨Q.embed i a, rfl⟩
  · have covered (z : Increasing × (ℕ → Cantor)) (hz : z ∈ ramseyNeighborhood s (g '' M) ×ˢ R.carrier) :
        ∃ p ∈ RamseyCone M ×ˢ Q.carrier, lift p = z := by
      obtain ⟨a, ha, hA⟩ := liftRamseyStem_surj s hL hAbove hz.1
      choose r hr using hz.2
      exact ⟨(a, fun i => Q.embed i (r i)), ⟨ha, fun i => ⟨r i, rfl⟩⟩, Prod.ext hA (funext hr)⟩
    rcases hom with hom | hom
    · exact Or.inl (fun z hz => by obtain ⟨p, hp, rfl⟩ := covered z hz; exact hom hp)
    · exact Or.inr (fun z hz => by obtain ⟨p, hp, rfl⟩ := covered z hz; exact hom hp)

end HypersmoothCounterexamples.Comparisons
