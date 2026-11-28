import ComparisonProof.BenchDiagonalRows
import ComparisonProof.BenchRowWalk
import ComparisonProof.BenchSchneiderDirection
import ComparisonProof.PeriodsMarks

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def DiagonalWalkDomain {A : Type u} (flip : Bool) (x : Quadrant 2 → A) : Prop :=
  HasFreeTranslates x ∧ ¬HasNonconstantRay x diagonalUnit ∧
    RowEndsUnbounded (diagonalRows flip x)

abbrev DiagonalWalkArray (A : Type u) (flip : Bool) :=
  {x : Quadrant 2 → A // DiagonalWalkDomain flip x}

theorem diagonalUnit_positive : ∀ i, 0 < diagonalUnit i :=
  fun _ => Nat.zero_lt_one

theorem measurableSet_diagonalWalkDomain (A : Type u) [MeasurableSpace A] [MeasurableEq A] (flip : Bool) :
    MeasurableSet {x : Quadrant 2 → A | DiagonalWalkDomain flip x} := by
  exact measurableSet_hasFreeTranslates.inter ((measurableSet_hasNonconstantRay diagonalUnit).compl.inter
    (measurableSet_rowEndsUnbounded.preimage (measurable_diagonalRows flip)))

theorem diagonalWalkDomain_forward {A : Type u} (flip : Bool) (a : Quadrant 2) (x : Quadrant 2 → A)
    (hx : DiagonalWalkDomain flip x) : DiagonalWalkDomain flip (forward a x) :=
  ⟨freeTranslates_forward a hx.1,(hasNonconstantRay_crop x diagonalUnit a diagonalUnit_positive).not.mpr hx.2.1,
    (diagonalRows_unbounded_forward flip x a).mpr hx.2.2⟩

def diagonalWalkInput {A : Type u} (flip : Bool) (x : DiagonalWalkArray A flip) : RowWalkInput A :=
  ⟨diagonalRows flip x.val,diagonalRows_allEventuallyConstant flip x.property.2.1,x.property.2.2⟩

theorem measurable_diagonalWalkInput {A : Type u} [MeasurableSpace A] (flip : Bool) :
    Measurable (diagonalWalkInput (A := A) flip) :=
  ((measurable_diagonalRows flip).comp measurable_subtype_coe).subtype_mk

def diagonalBadSet (A : Type u) : Set (FreeArray 2 A) :=
  {x | ¬HasNonconstantRay x.val diagonalUnit}

theorem measurableSet_diagonalBadSet (A : Type u) [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet (diagonalBadSet A) :=
  (measurableSet_hasNonconstantRay diagonalUnit).compl.preimage measurable_subtype_coe

theorem diagonalBadSet_shiftRel {A : Type u} (x y : FreeArray 2 A) (hr : FreeShiftRel 2 A x y) :
    x∈diagonalBadSet A ↔ y∈diagonalBadSet A := by
  obtain ⟨a,b,h⟩ := hr
  change ¬HasNonconstantRay x.val diagonalUnit ↔ ¬HasNonconstantRay y.val diagonalUnit
  rw [← hasNonconstantRay_crop x.val diagonalUnit a diagonalUnit_positive,
    ← hasNonconstantRay_crop y.val diagonalUnit b diagonalUnit_positive,h]

theorem diagonal_unitDirection_of_hypersmooth (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] [Finite A]
    (hH : Hypersmooth (fun x y : diagonalBadSet A => FreeShiftRel 2 A x.val y.val)) :
    UnitDirectionDichotomy A diagonalUnit 0 := by
  classical
  obtain ⟨c,hc,hProp⟩ := exists_nonconstantRay_palette A diagonalUnit
  let W := diagonalBadSet A
  let name (x : ↥(Wᶜ)) : NonconstantRayArray A diagonalUnit := ⟨x.val.val,not_not.mp x.property⟩
  have hName : Measurable name := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  letI := Fintype.ofFinite (A × Fin 2)
  let e := Fintype.equivFin (A × Fin 2)
  refine ⟨W,measurableSet_diagonalBadSet A,diagonalBadSet_shiftRel,hH,Fintype.card (A × Fin 2),
    e ∘ c ∘ name,(measurable_of_countable e).comp (hc.comp hName),?_⟩
  intro x y hEq hColor
  apply hProp (name x) (name y) _ (e.injective hColor)
  simpa [name,quadrantForward_zero] using hEq.symm

end HypersmoothCounterexamples.Comparisons
