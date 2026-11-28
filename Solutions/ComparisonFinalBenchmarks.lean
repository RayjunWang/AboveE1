import ComparisonProof.ComparisonEndpoints
import Solutions.ComparisonPlanarObservations

set_option autoImplicit false

open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds
    (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) ∧
    ¬ BorelReducible (ShiftRel d ℕ) (ResidualRel (d + 1)) ∧
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (ResidualRel (d + 1)) ∧
    BorelStrict (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) ∧
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) ∧
    BorelEquiv (ProdRel (ShiftRel 2 Cantor) E1) (ShiftRel 2 Cantor) :=
  residual_bounds_of_planar_observations planarObservationCriterion d hd

theorem HypersmoothCounterexamples.Comparisons.shiftBenchmarkComparisons :
    (∀ R : BenchmarkedShift,
      BorelStrict E1 R.rel ∧ BorelIncomparable R.rel E3 ∧
        BorelIncomparable R.rel (PowerRel (ι := ℕ) E1)) ∧
    (∀ (d : ℕ) (_ : 2 ≤ d) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
        [AddAction (Quadrant d) X],
      (∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) →
      BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference) ∧
    BorelStrict (ShiftRel 3 Bool) (BernoulliJump (G := ℤ) E1) :=
  shift_benchmarks_of_planar_observations planarObservationCriterion
