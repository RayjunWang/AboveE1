import ComparisonProof.BenchAxisPermutation
import ComparisonProof.BenchPlanarMarkerSync
import ComparisonProof.BenchPlanarCriterion

set_option autoImplicit false

open Set Filter

namespace HypersmoothCounterexamples.Comparisons

theorem freeFinitePlanarCrops_of_unitDirectionCropDichotomies
    (hBase : ∀ (B : Type) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionCropDichotomy B p q) :
    FreeFinitePlanarCrops := by
  intro m
  let A := Fin m → Bool
  let X := FreeArray 2 A
  obtain ⟨C,hC,hSync⟩ := synchronizedCropsOn_univ_of_unitDirectionCropDichotomies A hBase
  let into (x : X) : (Set.univ : Set X) := ⟨x,Set.mem_univ _⟩
  have hInto : Measurable into := measurable_id.subtype_mk
  refine ⟨fun n x => C n (into x),fun n => (hC n).comp hInto,?_⟩
  intro x y e
  exact eventually_atTop.mpr (hSync (into x) (into y) e)

theorem freeFinitePlanarCrops_of_four_unit_crop_cases
    (h0 : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) 0)
    (h1 : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 1 1) 0)
    (hD : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (periodDiagonal 2 1) 0)
    (hM : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1)) :
    FreeFinitePlanarCrops := by
  apply freeFinitePlanarCrops_of_unitDirectionCropDichotomies
  intro A _ _ _ p q hp
  exact unitDirectionCropDichotomy_of_four_cases A (h0 A) (h1 A) (hD A) (hM A) p q hp

/-- Horizontal, diagonal and mixed directions suffice for the crop synchronization theorem. -/
theorem freeFinitePlanarCrops_of_three_unit_crop_cases
    (hHorizontal : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) 0)
    (hDiagonal : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (periodDiagonal 2 1) 0)
    (hMixed : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1)) :
    FreeFinitePlanarCrops :=
  freeFinitePlanarCrops_of_four_unit_crop_cases hHorizontal
    (fun A _ _ _ => axis1_unitDirectionCropDichotomy (hHorizontal A)) hDiagonal hMixed

end HypersmoothCounterexamples.Comparisons
