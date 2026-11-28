import ComparisonProof.SlidesFinite

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem finite_alphabet_separation :
    (∀ (d : ℕ) (A : Type u) [MeasurableSpace A] [DiscreteMeasurableSpace A]
      [Finite A] [Nonempty A], 2 ≤ d → ¬ BorelReducible (ShiftRel d ℕ) (ShiftRel d A)) ∧
    (∀ d : ℕ, 2 ≤ d → BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ)) ∧
    (∀ d : ℕ, 1 ≤ d → ¬ BorelReducible (ShiftRel (d + 1) ℕ) (ShiftRel d Cantor)) :=
  finite_alphabet_separation_proof

end HypersmoothCounterexamples.Comparisons
