import ComparisonProof.TaggedReadingBridge
import ComparisonProof.TwoTracks

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem fullShiftHierarchy_of_parametricReading (read : ParametricReading)
    (d : ℕ) (hd : 2 ≤ d) :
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
          ∀ r s, forward a (f (η r)) = forward a (f (η s))) := by
  have collapse (f : (Quadrant d → Cantor) → (Quadrant d → ℕ)) (hf : Measurable f)
      (hom : ∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) :
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
          ∀ r s, forward a (f (η r)) = forward a (f (η s)) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    exact cantorCollapse_of_parametricReading read (by omega) f hf hom
  have finite := finite_alphabet_separation.{0}.2.1 d hd
  have countable := strict_of_cantorToCountableCollapse d collapse
  have successor := cantorShift_to_successorBinary d
  have middle := countable.1.trans successor
  exact ⟨finite, countable, successor,
    ⟨finite.1.trans middle, fun h => countable.2 (successor.trans (h.trans finite.1))⟩,
    ⟨middle, fun h => countable.2 (successor.trans h)⟩, collapse⟩

end HypersmoothCounterexamples.Comparisons
