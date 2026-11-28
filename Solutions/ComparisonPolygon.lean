import ComparisonProof.PolygonResidual
import ComparisonProof.PolygonClockExistence
import Solutions.ComparisonPeriods

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def pairCode (a : Bool × Bool) (i : Fin 2) : Bool := if i = 0 then a.1 else a.2

theorem pairCode_injective : Function.Injective pairCode := by
  intro x y he
  exact Prod.ext (by simpa [pairCode] using congrFun he (0 : Fin 2))
    (by simpa [pairCode] using congrFun he (1 : Fin 2))

theorem residualPolygonEmbedding (r : ℕ) (hr : 1 ≤ r) :
    (∃ f : FreeArray r Cantor → StrongResidualArray (r + 2),
      Continuous f ∧ Function.Injective f ∧
        ∀ x y, FreeShiftRel r Cantor x y ↔ StrongResidualRel (r + 2) (f x) (f y)) ∧
    BorelReducible (ShiftRel r Cantor) (StrongResidualRel (r + 2)) := by
  let C := concretePolygonClock r
  letI : Countable (PolygonGroup C) := Function.Surjective.countable (f := C.projectLattice)
    (QuotientAddGroup.mk'_surjective C.embed.range)
  obtain ⟨read, mark, hread, hmark⟩ := exists_rayTables (PolygonGroup C)
  obtain ⟨code, continuousCode, injectiveCode⟩ := exists_continuous_cantorArrayCode (Quadrant r)
  let toTracks (x : Quadrant r → Cantor) := polygonCode C read mark code x
  let f (x : FreeArray r Cantor) : StrongResidualArray (r + 2) :=
    ⟨markerPack C.axis pairCode (toTracks x.val), markerPack_preserves_strongResidual C.axis
      pairCode_injective (polygonCode_strongResidual C read mark injectiveCode hread hmark x)⟩
  have tracksContinuous : Continuous toTracks := polygonCode_continuous C read mark continuousCode
  have isContinuous : Continuous f :=
    ((markerPack_continuous C.axis pairCode).comp
      (tracksContinuous.comp continuous_subtype_val)).subtype_mk _
  have isInjective : Function.Injective f := fun _ _ he => Subtype.ext
    (polygonCode_injective C read mark injectiveCode hread
      (markerPack_injective C.axis pairCode_injective (congrArg Subtype.val he)))
  have reduces (x y : FreeArray r Cantor) : FreeShiftRel r Cantor x y ↔
      StrongResidualRel (r + 2) (f x) (f y) :=
    (polygonCode_commonFuture C read mark injectiveCode hread hmark x.val y.val).trans
      (markerPack_commonFuture_iff C.axis pairCode_injective _ _).symm
  have meas : Measurable f :=
    ((markerPack_measurable C.axis pairCode).comp
      (tracksContinuous.measurable.comp measurable_subtype_coe)).subtype_mk
  exact ⟨⟨f, isContinuous, isInjective, reduces⟩,
    ((freeReplacement Bool).1 r hr).trans ⟨f, meas, reduces⟩⟩

end HypersmoothCounterexamples.Comparisons
