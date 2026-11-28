import ComparisonProof.BenchDiagonalDomain
import ComparisonProof.BenchSchneiderCropDirection

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def DiagonalSideCrops (A : Type u) [MeasurableSpace A] (b : Bool) : Prop :=
  ∃ C : ℕ → DiagonalWalkArray A b → Quadrant 2, (∀ n, Measurable (C n)) ∧
    ∀ x y : DiagonalWalkArray A b, ShiftRel 2 A x.val y.val →
      ∃ N : ℕ, ∀ n ≥ N, forward (C n x) x.val = forward (C n y) y.val

theorem diagonalBad_synchronizedCrops_of_sides (A : Type u) [MeasurableSpace A] [MeasurableEq A]
    (hSide : ∀ b, DiagonalSideCrops A b) : SynchronizedCropsOn (diagonalBadSet A) := by
  classical
  choose D hD hS using hSide
  let W := diagonalBadSet A
  let P : Set W := {x | RowEndsUnbounded (diagonalRows false x.val.val)}
  have hP : MeasurableSet P :=
    measurableSet_rowEndsUnbounded.preimage (((measurable_diagonalRows false).comp
      measurable_subtype_coe).comp measurable_subtype_coe)
  let left (x : P) : DiagonalWalkArray A false :=
    ⟨x.val.val.val,x.val.val.property,x.val.property,x.property⟩
  let right (x : ↥(Pᶜ)) : DiagonalWalkArray A true :=
    ⟨x.val.val.val,x.val.val.property,x.val.property,by
      obtain ⟨b,hb⟩ := diagonalRows_some_unbounded x.val.val x.val.property
      cases b with
      | false => exact (x.property hb).elim
      | true => exact hb⟩
  have hLeft : Measurable left := ((measurable_subtype_coe.comp measurable_subtype_coe).comp
    measurable_subtype_coe).subtype_mk
  have hRight : Measurable right := ((measurable_subtype_coe.comp measurable_subtype_coe).comp
    measurable_subtype_coe).subtype_mk
  let C (n : ℕ) (x : W) : Quadrant 2 :=
    if h : x ∈ P then D false n (left ⟨x,h⟩) else D true n (right ⟨x,h⟩)
  refine ⟨C,fun n => Measurable.dite ((hD false n).comp hLeft) ((hD true n).comp hRight) hP,?_⟩
  intro x y hr
  have hSame : x∈P ↔ y∈P := diagonalRows_unbounded_shiftRel false hr
  by_cases hX : x∈P
  · have hY := hSame.mp hX
    obtain ⟨N,hN⟩ := hS false (left ⟨x,hX⟩) (left ⟨y,hY⟩) hr
    exact ⟨N,fun n hn => by simpa only [C,dif_pos hX,dif_pos hY] using hN n hn⟩
  · have hY := mt hSame.mpr hX
    obtain ⟨N,hN⟩ := hS true (right ⟨x,hX⟩) (right ⟨y,hY⟩) hr
    exact ⟨N,fun n hn => by simpa only [C,dif_neg hX,dif_neg hY] using hN n hn⟩

theorem diagonal_unitDirectionCropDichotomy_of_sides (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] [Finite A]
    (hSide : ∀ b, DiagonalSideCrops A b) :
    UnitDirectionCropDichotomy A diagonalUnit 0 := by
  classical
  obtain ⟨c,hc,hProp⟩ := exists_nonconstantRay_palette A diagonalUnit
  let W := diagonalBadSet A
  let name (x : ↥(Wᶜ)) : NonconstantRayArray A diagonalUnit := ⟨x.val.val,not_not.mp x.property⟩
  have hName : Measurable name := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  letI := Fintype.ofFinite (A × Fin 2)
  let e := Fintype.equivFin (A × Fin 2)
  refine ⟨W,measurableSet_diagonalBadSet A,diagonalBadSet_shiftRel,
    diagonalBad_synchronizedCrops_of_sides A hSide,Fintype.card (A × Fin 2),
    e ∘ c ∘ name,(measurable_of_countable e).comp (hc.comp hName),?_⟩
  intro x y hEq hColor
  apply hProp (name x) (name y) _ (e.injective hColor)
  simpa [name,quadrantForward_zero] using hEq.symm

end HypersmoothCounterexamples.Comparisons
