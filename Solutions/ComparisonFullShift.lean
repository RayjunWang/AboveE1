import ComparisonProof.ParametricFromWords
import ComparisonProof.ParametricReading
import ComparisonProof.FullShiftEndpoint

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem fullShiftHierarchy (d : ℕ) (hd : 2 ≤ d) :
    BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel d Cantor) ∧
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d Bool) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel (d + 1) Bool) ∧
    (∀ f : (Quadrant d → Cantor) → (Quadrant d → ℕ),
      Measurable f →
      (∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) →
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
          ∀ r s, forward a (f (η r)) = forward a (f (η s))) :=
  fullShiftHierarchy_of_parametricReading (homogeneous_gives_parametricReading parametricHomogeneity) d hd

end HypersmoothCounterexamples.Comparisons
