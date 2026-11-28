import ComparisonProof.BenchMixedOrdinary
import ComparisonProof.BenchMixedCrops

set_option autoImplicit false
open Set Function

namespace HypersmoothCounterexamples.Comparisons

universe u

private noncomputable def mixedFlag {X : Type*} (P : X → Prop) (x : X) : Bool := by
  classical
  exact if P x then true else false

private theorem mixedFlag_measurable {X : Type*} [MeasurableSpace X] {P : X → Prop}
    (hP : MeasurableSet {x | P x}) : Measurable (mixedFlag P) := by
  classical
  exact Measurable.ite hP measurable_const measurable_const

private theorem mixedFlag_eq {X : Type*} {P : X → Prop} {x y : X}
    (h : mixedFlag P x = mixedFlag P y) : P x ↔ P y := by
  classical
  by_cases hx : P x <;> by_cases hy : P y <;> simp_all [mixedFlag]

private def mixedParity (n : ℕ) : Fin 2 := ⟨n%2,Nat.mod_lt _ (by decide)⟩

private def mixedModFour (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩

private abbrev MixedSidePalette := Bool × Fin 4 × (Fin 3 ⊕ Fin 2)

private noncomputable def mixedSidePalette {A : Type u} (x : MixedGood (A := A)) :
    MixedSidePalette :=
  (mixedFlag MixedBad x.val,mixedModFour (mixedRadius x.val),mixedBadColor x)

private theorem mixedSidePalette_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedSidePalette (A := A)) :=
  ((mixedFlag_measurable measurableSet_mixedBad).comp measurable_subtype_coe).prodMk
    (((measurable_of_countable mixedModFour).comp
      (measurable_mixedRadius.comp measurable_subtype_coe)).prodMk measurable_mixedBadColor)

private theorem mixedSidePalette_proper {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedLeft x.val) (hy : MixedLeft y.val) (h : MixedArrow x.val y.val) :
    mixedSidePalette x ≠ mixedSidePalette y := by
  intro e
  have flags : MixedBad x.val ↔ MixedBad y.val := mixedFlag_eq (congrArg Prod.fst e)
  by_cases hb : MixedBad x.val
  · exact mixedBadColor_proper hb (flags.mp hb) h (congrArg (fun z => z.2.2) e)
  · exact mixedLeft_regular_separates hx hy hb h (congrArg (fun z => z.2.1.val) e)

private abbrev MixedDefectTags := Bool × Bool × Bool × Bool

private noncomputable def mixedDefectTags {A : Type u} (x : FreeArray 2 A) : MixedDefectTags :=
  (mixedFlag (fun z => mixedRadius z < 2) x, mixedFlag MixedInterior x,
    mixedFlag MixedLeft x, mixedFlag MixedLeft (mixedSwap x))

private theorem mixedDefectTags_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedDefectTags (A := A)) :=
  (mixedFlag_measurable (measurableSet_lt measurable_mixedRadius measurable_const)).prodMk
    ((mixedFlag_measurable measurableSet_mixedInterior).prodMk
      ((mixedFlag_measurable measurableSet_mixedLeft).prodMk
        ((mixedFlag_measurable measurableSet_mixedLeft).comp measurable_mixedSwap)))

private abbrev MixedWordPalette (A : Type u) := Fin 2 × (A × Fin 2)

private noncomputable def mixedWordPalette {A : Type u} (x : FreeArray 2 A) : MixedWordPalette A :=
  (mixedParity (mixedRadius x), mixedFirstLetter x, mixedParity (firstMixedIndex x))

private theorem mixedWordPalette_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedWordPalette (A := A)) :=
  ((measurable_of_countable mixedParity).comp measurable_mixedRadius).prodMk
    (measurable_mixedFirstLetter.prodMk ((measurable_of_countable mixedParity).comp
      measurable_firstMixedIndex))

private theorem mixedWordPalette_proper {A : Type u} {x y : FreeArray 2 A}
    (hr : mixedRadius x = mixedRadius y) (h : MixedArrow x y) :
    mixedWordPalette x ≠ mixedWordPalette y := by
  intro e
  exact mixedWordColor_proper hr h (congrArg (fun z => (z.2.1,z.2.2.val)) e)

private abbrev MixedPalette (A : Type u) :=
  MixedDefectTags × MixedWordPalette A × (MixedSidePalette × MixedSidePalette)

private noncomputable def mixedPalette {A : Type u} (x : MixedGood (A := A)) :
    MixedPalette A :=
  (mixedDefectTags x.val,mixedWordPalette x.val,mixedSidePalette x,mixedSidePalette (mixedGoodSwap x))

private theorem mixedPalette_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedPalette (A := A)) :=
  (mixedDefectTags_measurable.comp measurable_subtype_coe).prodMk
    ((mixedWordPalette_measurable.comp measurable_subtype_coe).prodMk
      (mixedSidePalette_measurable.prodMk (mixedSidePalette_measurable.comp measurable_mixedGoodSwap)))

private theorem mixedPalette_proper {A : Type u} {x y : MixedGood (A := A)}
    (h : MixedArrow x.val y.val) : mixedPalette x ≠ mixedPalette y := by
  intro eq
  have small : mixedRadius x.val < 2 ↔ mixedRadius y.val < 2 :=
    mixedFlag_eq (P := fun z : FreeArray 2 A => mixedRadius z < 2)
      (congrArg (fun z => z.1.1) eq)
  have inner : MixedInterior x.val ↔ MixedInterior y.val :=
    mixedFlag_eq (congrArg (fun z => z.1.2.1) eq)
  have left : MixedLeft x.val ↔ MixedLeft y.val :=
    mixedFlag_eq (congrArg (fun z => z.1.2.2.1) eq)
  have right : MixedLeft (mixedSwap x.val) ↔ MixedLeft (mixedSwap y.val) :=
    mixedFlag_eq (congrArg (fun z => z.1.2.2.2) eq)
  have word := congrArg (fun z => z.2.1) eq
  by_cases hs : mixedRadius x.val < 2
  · have hm : mixedRadius x.val % 2 = mixedRadius y.val % 2 :=
      congrArg (fun z => z.1.val) word
    have hr := small.mp hs
    exact mixedWordPalette_proper (by omega) h word
  by_cases hi : MixedInterior x.val
  · exact mixedWordPalette_proper (mixedInterior_radius_eq hi (inner.mp hi) h) h word
  by_cases hl : MixedLeft x.val
  · exact mixedSidePalette_proper hl (left.mp hl) h (congrArg (fun z => z.2.2.1) eq)
  by_cases hr : MixedLeft (mixedSwap y.val)
  · exact mixedSidePalette_proper hr (right.mpr hr) (mixedSwap_arrow h)
      (congrArg (fun z => z.2.2.2) eq.symm)
  exact mixedBoundary_pair_no_arrow (Nat.le_of_not_gt hs) (Nat.le_of_not_gt (mt small.mpr hs))
    hl hr hi (mt inner.mpr hi) h

theorem mixed_unitDirectionCropDichotomy (A : Type u) [MeasurableSpace A]
    [StandardBorelSpace A] [Finite A] :
    UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1) := by
  classical
  refine ⟨mixedWideFree,measurableSet_mixedWideFree,fun _ _ h => mixedWide_invariant h,
    mixedWideFree_crops,?_⟩
  letI : MeasurableSingletonClass (Fin 3 ⊕ Fin 2) :=
    ⟨fun z => measurableSet_sum_iff.mpr
      ⟨(Set.to_countable (Sum.inl ⁻¹' {z})).measurableSet,
        (Set.to_countable (Sum.inr ⁻¹' {z})).measurableSet⟩⟩
  letI : Fintype (MixedPalette A) := Fintype.ofFinite _
  let label := Fintype.equivFin (MixedPalette A)
  refine ⟨_,label ∘ mixedPalette,(measurable_of_countable label).comp mixedPalette_measurable,?_⟩
  intro x y h eq
  have p : mixedEast = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [mixedEast]
  have q : mixedNorth = Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp [mixedNorth]
  have hArrow : MixedArrow x.val y.val := Subtype.ext (by
    change forward mixedEast x.val.val = forward mixedNorth y.val.val
    simpa only [p,q] using h)
  exact mixedPalette_proper hArrow (label.injective eq)

end HypersmoothCounterexamples.Comparisons
