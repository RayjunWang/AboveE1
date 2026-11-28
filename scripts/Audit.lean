import HypersmoothCounterexamples
import Lean

#print axioms HypersmoothCounterexamples.theoremA
#print axioms HypersmoothCounterexamples.theoremB
#print axioms HypersmoothCounterexamples.exists_overlap_alphabets
#print axioms HypersmoothCounterexamples.not_hypersmooth_increasingRelation

run_meta do
  let standard := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    `HypersmoothCounterexamples.theoremA,
    `HypersmoothCounterexamples.theoremB,
    `HypersmoothCounterexamples.Comparisons.fullShiftHierarchy,
    `HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds,
    `HypersmoothCounterexamples.Comparisons.shiftBenchmarkComparisons,
    `HypersmoothCounterexamples.Comparisons.stabilize_displacements,
    `HypersmoothCounterexamples.Comparisons.stabilized_displacements_rank,
    `HypersmoothCounterexamples.Comparisons.finite_alphabet_separation,
    `HypersmoothCounterexamples.Comparisons.periodRankReduction,
    `HypersmoothCounterexamples.Comparisons.freeReplacement,
    `HypersmoothCounterexamples.Comparisons.missingPlaneReduction,
    `HypersmoothCounterexamples.Comparisons.residualPolygonEmbedding,
    `HypersmoothCounterexamples.Comparisons.cantorProductToBinary,
    `HypersmoothCounterexamples.Comparisons.binaryProductToResidual,
    `HypersmoothCounterexamples.Comparisons.commonFutureBenchmarkBounds,
    `HypersmoothCounterexamples.Comparisons.quadrantOtherBenchmarks,
    `HypersmoothCounterexamples.Comparisons.hypersmooth_of_planar_observations]
  for decl in declarations do
    unless (← Lean.getEnv).contains decl do
      throwError "Missing declaration {decl}"
    let axioms ← Lean.collectAxioms decl
    for axiomName in axioms do
      unless axiomName ∈ standard do
        throwError "{decl} uses unexpected axiom {axiomName}"
    Lean.logInfo m!"{decl} uses {axioms}"
