import HypersmoothProof.BinaryReduction
import HypersmoothProof.Foundations
import HypersmoothProof.PlanarFibers

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem increasing_borelReducible_planar : BorelReducible IncreasingRelation PlanarRelation :=
  ⟨planarPoint, continuous_planarPoint.measurable, increasingRelation_iff_planarRelation⟩

theorem planar_counterexample_of_increasing (h : ¬ Hypersmooth IncreasingRelation) :
    Continuous (planarShift (1,0)) ∧ Continuous (planarShift (0,1)) ∧
    Function.Commute (planarShift (1,0)) (planarShift (0,1)) ∧
    ¬ Hypersmooth PlanarRelation ∧
    (∃ y : PlanarArrays,
      Cardinal.mk {x : PlanarArrays // planarShift (1,0) x = y} = Cardinal.continuum) ∧
    (∃ y : PlanarArrays,
      Cardinal.mk {x : PlanarArrays // planarShift (0,1) x = y} = Cardinal.continuum) :=
  ⟨continuous_planarShift _, continuous_planarShift _, planarShift_commute _ _,
    fun hP => h (hypersmooth_of_borelReducible increasing_borelReducible_planar hP),
    horizontal_continuum_fiber, vertical_continuum_fiber⟩

theorem binary_counterexample_of_increasing (h : ¬ Hypersmooth IncreasingRelation) :
    ∀ ℓ : ℕ, 3 ≤ ℓ → ¬ Hypersmooth (BinaryFreeRelation ℓ) := by
  intro ℓ hℓ
  obtain ⟨d,rfl⟩ : ∃ d, ℓ = d+3 := ⟨ℓ-3,(Nat.sub_add_cancel hℓ).symm⟩
  exact fun hb => h (hypersmooth_of_borelReducible (increasing_borelReducible_binaryFree d) hb)

end HypersmoothCounterexamples
