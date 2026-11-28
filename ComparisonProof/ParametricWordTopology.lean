import ComparisonProof.ParametricWordModel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

instance {A : Type*} : TopologicalSpace (LocatedWord A) := ⊥

instance {A : Type*} : DiscreteTopology (LocatedWord A) := ⟨rfl⟩

instance {A : Type*} : MeasurableSpace (LocatedWord A) := borel _

instance {A : Type*} : BorelSpace (LocatedWord A) := ⟨rfl⟩

instance {A : Type*} : DiscreteMeasurableSpace (LocatedWord A) :=
  ⟨fun s => (isOpen_discrete s).measurableSet⟩

instance {A : Type*} : TopologicalSpace (LocatedWordSequence A) :=
  TopologicalSpace.induced LocatedWordSequence.word inferInstance

instance {A : Type*} : MeasurableSpace (LocatedWordSequence A) := borel _

instance {A : Type*} : BorelSpace (LocatedWordSequence A) := ⟨rfl⟩

theorem continuous_locatedWordSequence {A : Type*} :
    Continuous (@LocatedWordSequence.word A) := continuous_induced_dom

theorem continuous_locatedWord_at {A : Type*} (n : ℕ) :
    Continuous (fun x : LocatedWordSequence A => x.word n) :=
  (continuous_apply n).comp continuous_locatedWordSequence

theorem measurable_locatedWord_at {A : Type*} (n : ℕ) :
    Measurable (fun x : LocatedWordSequence A => x.word n) := (continuous_locatedWord_at n).measurable

end HypersmoothCounterexamples.Comparisons
