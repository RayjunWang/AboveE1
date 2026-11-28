import ComparisonProof.PeriodsRank

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem periodRankReduction (D : ℕ) (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : PeriodRankReduces D A P :=
  periodRankReduction_proof D A P

theorem freeReplacement (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) :=
  freeReplacement_proof A

end HypersmoothCounterexamples.Comparisons
