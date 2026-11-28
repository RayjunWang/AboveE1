import ComparisonProof.BenchBernoulliTree
import ComparisonProof.BenchOrbitAverages

set_option autoImplicit false

open MeasureTheory

namespace HypersmoothCounterexamples.Comparisons

theorem bernoulli_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible BernoulliWitness.Orbit (ShiftRel d Cantor) := by
  letI : Nonempty BernoulliWitness.X := nonempty_of_isProbabilityMeasure BernoulliWitness.μ
  rintro ⟨f,hf,hred⟩
  obtain ⟨p,hPos,hTotal,hAdd,hInv⟩ := exists_approximate_invariant_masses
    BernoulliWitness.μ BernoulliWitness.smul_preserving BernoulliWitness.smul_orbit_injective
    d f hf hred
  exact BernoulliWitness.no_approximately_invariant_mass p hTotal hPos hAdd
    (fun a => hInv (BernoulliWitness.letterGroup a) (BernoulliWitness.cone a))

end HypersmoothCounterexamples.Comparisons
