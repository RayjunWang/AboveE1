import ComparisonProof.SlidesTransport

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem stabilized_displacements_rank (k D : ℕ) (hk : 1 ≤ k)
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a') :
    Function.Injective (slideMatReal (slideMatrix a a')) ∧
      (∀ v ∈ Set.range (slideMatReal (slideMatrix a a')), (∀ i, 0 ≤ v i) → v = 0) ∧
      k ≤ D - 1 :=
  stabilized_displacements_rank_proof k D hk A f hf hReduces code hCode hInjective b Q K
    hBounds hChoices I head N a a' hStabilized

end HypersmoothCounterexamples.Comparisons
