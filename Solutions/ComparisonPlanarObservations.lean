import ComparisonProof.BenchHorizontalWalk
import ComparisonProof.BenchAxisPermutation
import ComparisonProof.BenchDiagonalEndpoint
import ComparisonProof.BenchMixedEndpoint
import ComparisonProof.BenchSchneiderConclusion

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private theorem finitePlanarCrops : FreeFinitePlanarCrops := by
  have first (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A] :
      UnitDirectionCropDichotomy A (Pi.single 0 1) 0 := by
    have eq : axisSite (0 : Fin 2) 1 = Pi.single 0 1 := by
      funext i
      fin_cases i <;> simp [axisSite]
    simpa only [eq] using horizontalUnitCropDichotomy A
  exact freeFinitePlanarCrops_of_four_unit_crop_cases first
    (fun A => axis1_unitDirectionCropDichotomy (first A))
    (fun A => diagonal_unitDirectionCropDichotomy A)
    mixed_unitDirectionCropDichotomy

theorem hypersmooth_of_planar_observations
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (_hfree : ∀ x : X, Function.Injective (fun a : Quadrant 2 => a +ᵥ x))
    (φ : ℕ → X → Quadrant 2 → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hequiv : ∀ (i : ℕ) (a : Quadrant 2) (x : X), φ i (a +ᵥ x) = forward a (φ i x))
    (hperiod : ∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) :
    Hypersmooth (ActionRel (d := 2) (X := X)) :=
  bench_hypersmooth_of_planar_observations_of_free_crops finitePlanarCrops X hT φ hφ hequiv hperiod

theorem planarObservationCriterion : PlanarObservationCriterion :=
  hypersmooth_of_planar_observations

end HypersmoothCounterexamples.Comparisons
