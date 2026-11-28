import HypersmoothProof.PlanarAssembly
import HypersmoothProof.PlanarObstruction

set_option autoImplicit false

open HypersmoothCounterexamples

theorem HypersmoothCounterexamples.theoremB :
    ∀ ℓ : ℕ, 3 ≤ ℓ → ¬ Hypersmooth (BinaryFreeRelation ℓ) :=
  binary_counterexample_of_increasing not_hypersmooth_increasingRelation
