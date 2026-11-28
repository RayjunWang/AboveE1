import ComparisonProof.PeriodsMissing

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem missingPlaneReduction
    (D : ℕ) (hD : 2 ≤ D) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) :=
  missingPlaneReduction_proof D hD X hT hfree M hBorel hCov L hL

end HypersmoothCounterexamples.Comparisons
