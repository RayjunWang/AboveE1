import HypersmoothProof.PlanarAssembly
import HypersmoothProof.PlanarObstruction

set_option autoImplicit false

open HypersmoothCounterexamples

theorem HypersmoothCounterexamples.theoremA :
    Continuous (planarShift (1,0)) ∧ Continuous (planarShift (0,1)) ∧
    Function.Commute (planarShift (1,0)) (planarShift (0,1)) ∧
    ¬ Hypersmooth PlanarRelation ∧
    (∃ y : PlanarArrays,
      Cardinal.mk {x : PlanarArrays // planarShift (1,0) x = y} = Cardinal.continuum) ∧
    (∃ y : PlanarArrays,
      Cardinal.mk {x : PlanarArrays // planarShift (0,1) x = y} = Cardinal.continuum) :=
  planar_counterexample_of_increasing not_hypersmooth_increasingRelation
