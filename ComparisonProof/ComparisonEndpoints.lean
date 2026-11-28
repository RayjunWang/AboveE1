import ComparisonProof.BenchShiftFamilies
import ComparisonProof.BenchPower
import ComparisonProof.BenchBoundedStrict
import ComparisonProof.BenchRankOne
import ComparisonProof.BenchPlanarAbsorb
import ComparisonProof.ResidualNonreduction
import Solutions.ComparisonBinaryProduct
import Solutions.ComparisonFiniteAlphabet

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem residual_bounds_of_planar_observations (hplanar : PlanarObservationCriterion)
    (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) ∧
    ¬ BorelReducible (ShiftRel d ℕ) (ResidualRel (d + 1)) ∧
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (ResidualRel (d + 1)) ∧
    BorelStrict (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) ∧
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) ∧
    BorelEquiv (ProdRel (ShiftRel 2 Cantor) E1) (ShiftRel 2 Cantor) := by
  have decomp := residualDisjointSum_proof d hd
  have noReduction := countableNotReducibleToResidual_proof d hd
  have prod := binaryProductToResidual d hd
  have intoSum : BorelReducible (ShiftRel d Cantor) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) :=
    ⟨Sum.inl, measurable_inl, fun _ _ => Iff.rfl⟩
  have strict : BorelStrict (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) :=
    ⟨borelReducible_from_subtype _ _, fun h => noReduction
      ((shiftRel_nat_to_cantor d).trans (intoSum.trans (decomp.2.trans h)))⟩
  exact ⟨decomp, noReduction, prod.1.trans prod.2, strict,
    cantorProductToBinary d (by omega), bench_planarCantorAbsorption hplanar⟩

theorem axisBenchmark_comparisons (R : BenchmarkedShift) :
    BorelStrict E1 R.rel ∧ BorelIncomparable R.rel E3 ∧
      BorelIncomparable R.rel (PowerRel (ι := ℕ) E1) := by
  have power : ¬ BorelReducible R.rel (PowerRel (ι := ℕ) E1) := fun h =>
    increasing_not_borelReducible_E1Power ((increasing_to_benchmarked R).trans h)
  have E3above : ¬ BorelReducible R.rel E3 := fun h => power (h.trans E3_to_E1Power)
  have E3below := E3_not_borelReducible_benchmarked R
  exact ⟨E1_strict_benchmarked R, ⟨E3above, E3below⟩,
    ⟨power, fun h => E3below (E3_to_E1Power.trans h)⟩⟩

theorem shift_benchmarks_of_planar_observations (hplanar : PlanarObservationCriterion) :
    (∀ R : BenchmarkedShift,
      BorelStrict E1 R.rel ∧ BorelIncomparable R.rel E3 ∧
        BorelIncomparable R.rel (PowerRel (ι := ℕ) E1)) ∧
    (∀ (d : ℕ) (_ : 2 ≤ d) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
        [AddAction (Quadrant d) X],
      (∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) →
      BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference) ∧
    BorelStrict (ShiftRel 3 Bool) (BernoulliJump (G := ℤ) E1) := by
  refine ⟨axisBenchmark_comparisons, ?_,
    bench_binaryThreeRankOneJump hplanar (residualDisjointSum_proof 2 le_rfl).1⟩
  intro d hd X _ _ _ hT
  obtain ⟨bj, fs, bd, _⟩ := commonFutureBenchmarkBounds d hd X hT
  exact ⟨bj, fs, bd⟩

end HypersmoothCounterexamples.Comparisons
