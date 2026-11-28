import ComparisonProof.SlidesStabilize

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem stabilize_displacements (k D : ℕ) (hk : 1 ≤ k)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hHom : ∀ x y, TesterRel k x y → ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q : ℕ → ℕ) (hRanks : enoughRanksForClosedWalks b) :
    ∃ (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D),
      SlideStabilization f code b Q I head N a a' :=
  stabilize_displacements_proof k D hk A f hf hHom code hCode hInjective b Q hRanks

end HypersmoothCounterexamples.Comparisons
