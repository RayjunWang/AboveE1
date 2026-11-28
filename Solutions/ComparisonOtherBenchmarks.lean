import ComparisonProof.BenchShiftFamilies
import ComparisonProof.BenchCountableSets
import ComparisonProof.BenchCountablePower
import ComparisonProof.BenchHarmonicReverse
import ComparisonProof.BenchC0Forward
import ComparisonProof.BenchLpForward
import ComparisonProof.BenchMeasureForward
import ComparisonProof.BenchMeasureLower
import ComparisonProof.BenchBernoulliObstruction

set_option autoImplicit false

open Set Function Topology TopologicalSpace

namespace HypersmoothCounterexamples.Comparisons

universe u v

private def RaisedOrbit (x y : ULift.{u} BernoulliWitness.X) : Prop :=
  BernoulliWitness.Orbit x.down y.down

private theorem raised_standardBorel : StandardBorelSpace (ULift.{u} BernoulliWitness.X) := by
  obtain ⟨t,hB,hP⟩ := (inferInstance : StandardBorelSpace BernoulliWitness.X).polish
  letI : TopologicalSpace BernoulliWitness.X := t
  letI : BorelSpace BernoulliWitness.X := hB
  letI : PolishSpace BernoulliWitness.X := hP
  letI : TopologicalSpace (ULift.{u} BernoulliWitness.X) := inferInstance
  letI : PolishSpace (ULift.{u} BernoulliWitness.X) :=
    Homeomorph.ulift.isClosedEmbedding.polishSpace
  infer_instance

private theorem raised_countable : IsCountableBorelRel RaisedOrbit.{u} := by
  refine ⟨BernoulliWitness.orbit_equivalence.comap ULift.down, ?_, ?_⟩
  · exact BernoulliWitness.orbit_countableBorel.2.1.preimage
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd))
  · intro x
    have h : {y : ULift.{u} BernoulliWitness.X | RaisedOrbit x y} =
        ULift.up '' {y | BernoulliWitness.Orbit x.down y} := by
      ext y
      exact ⟨fun hy => ⟨y.down,hy,ULift.up_down y⟩,
        fun ⟨z,hz,hz'⟩ => hz' ▸ (show RaisedOrbit x ⟨z⟩ from hz)⟩
    rw [h]
    exact (BernoulliWitness.orbit_countableBorel.2.2 x.down).image _

private theorem raised_treeable : IsBorelTreeable RaisedOrbit.{u} := by
  let e : ULift.{u} BernoulliWitness.X ≃ BernoulliWitness.X := Equiv.ulift
  let G := BernoulliWitness.treeGraph.comap e.toEmbedding
  let g : G ≃g BernoulliWitness.treeGraph := SimpleGraph.Iso.comap e _
  refine ⟨G, ?_, g.isAcyclic_iff.mpr BernoulliWitness.treeGraph_acyclic, fun x y => ?_⟩
  · exact BernoulliWitness.treeGraph_measurable.preimage
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd))
  · exact (BernoulliWitness.treeGraph_reachable x.down y.down).trans g.reachable_iff

private theorem orbit_to_raised : BorelReducible BernoulliWitness.Orbit RaisedOrbit.{u} :=
  ⟨ULift.up, measurable_up, fun _ _ => Iff.rfl⟩

private theorem diagonal_power {X : Type*} [MeasurableSpace X] (E : X → X → Prop) :
    BorelReducible E (PowerRel (ι := ℕ) E) :=
  ⟨fun x _ => x, measurable_pi_lambda _ (fun _ => measurable_id),
    fun _ _ => ⟨fun h _ => h, fun h => h 0⟩⟩

private theorem countable_benchmarks (R : BenchmarkedShift)
    (hBern : ¬ BorelReducible BernoulliWitness.Orbit R.rel)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : X → X → Prop}
    (hCount : IsCountableBorelRel E) (hOrbit : BorelReducible BernoulliWitness.Orbit E) :
    BorelIncomparable R.rel E ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) E) := by
  have first := (E1_strict_benchmarked R).1
  have hRight := diagonal_power E
  have hPower : ¬ BorelReducible R.rel (PowerRel (ι := ℕ) E) := fun h =>
    bench_E1_not_borelReducible_countablePower hCount.2.2 (first.trans h)
  exact ⟨⟨fun h => hPower (h.trans hRight), fun h => hBern (hOrbit.trans h)⟩,
    ⟨hPower, fun h => hBern (hOrbit.trans (hRight.trans h))⟩⟩

theorem quadrantOtherBenchmarks_of_bernoulli
    (hBern : ∀ d, ¬ BorelReducible BernoulliWitness.Orbit (ShiftRel d Cantor))
    (R : BenchmarkedShift) :
    BorelIncomparable R.rel EqualCountableSets ∧
      BorelIncomparable R.rel SummableSymmetricDifference ∧
      BorelIncomparable R.rel ModC0 ∧
      (∀ p : ℝ, 1 ≤ p → BorelIncomparable R.rel (ModLp p)) ∧
      BorelIncomparable R.rel EquivalentCantorMeasures ∧
      (∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (Einf : X → X → Prop),
        IsUniversalCountableBorelRel Einf →
          BorelIncomparable R.rel Einf ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) Einf)) ∧
      (∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y] (EinfT : Y → Y → Prop),
        IsUniversalCountableTreeableBorelRel EinfT →
          BorelIncomparable R.rel EinfT ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) EinfT)) := by
  have first := (E1_strict_benchmarked R).1
  obtain ⟨d,hd⟩ := benchmarked_to_cantor R
  have hNo : ¬ BorelReducible BernoulliWitness.Orbit R.rel := fun h => hBern d (h.trans hd)
  refine ⟨⟨fun h => bench_E1_not_borelReducible_equalCountableSets (first.trans h),
    fun h => E3_not_borelReducible_benchmarked R (bench_E3_to_equalCountableSets.trans h)⟩,
    ⟨fun h => bench_E1_not_borelReducible_ModLp 1 le_rfl
      (first.trans (h.trans bench_summableSymmetricDifference_to_ModLp)),
      fun h => bench_E2_not_borelReducible_shift d (h.trans hd)⟩,
    ⟨fun h => bench_E1_not_borelReducible_ModC0 (first.trans h),
      fun h => bench_modC0_not_borelReducible_shift d (h.trans hd)⟩,
    fun p hp => ⟨fun h => bench_E1_not_borelReducible_ModLp p hp (first.trans h),
      fun h => bench_modLp_not_borelReducible_shift d p hp (h.trans hd)⟩,
    ⟨fun h => bench_E1_not_borelReducible_equivalentCantorMeasures (first.trans h),
      fun h => bench_equivalentCantorMeasures_not_borelReducible_shift d (h.trans hd)⟩,
    ?_, ?_⟩
  · intro X _ _ E hE
    letI : StandardBorelSpace (ULift.{u} BernoulliWitness.X) := raised_standardBorel
    exact countable_benchmarks R hNo hE.1
      (orbit_to_raised.trans (hE.2 (ULift.{u} BernoulliWitness.X) RaisedOrbit raised_countable))
  · intro Y _ _ E hE
    letI : StandardBorelSpace (ULift.{v} BernoulliWitness.X) := raised_standardBorel
    exact countable_benchmarks R hNo hE.1
      (orbit_to_raised.trans (hE.2.2 (ULift.{v} BernoulliWitness.X) RaisedOrbit
        raised_countable raised_treeable))

theorem quadrantOtherBenchmarks (R : BenchmarkedShift) :
    BorelIncomparable R.rel EqualCountableSets ∧
      BorelIncomparable R.rel SummableSymmetricDifference ∧
      BorelIncomparable R.rel ModC0 ∧
      (∀ p : ℝ, 1 ≤ p → BorelIncomparable R.rel (ModLp p)) ∧
      BorelIncomparable R.rel EquivalentCantorMeasures ∧
      (∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (Einf : X → X → Prop),
        IsUniversalCountableBorelRel Einf →
          BorelIncomparable R.rel Einf ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) Einf)) ∧
      (∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y] (EinfT : Y → Y → Prop),
        IsUniversalCountableTreeableBorelRel EinfT →
          BorelIncomparable R.rel EinfT ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) EinfT)) :=
  quadrantOtherBenchmarks_of_bernoulli bernoulli_not_borelReducible_shift R

end HypersmoothCounterexamples.Comparisons
