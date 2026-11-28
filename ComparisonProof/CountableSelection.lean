import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem measurableSet_countable_choice_test {X I : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {chooseIndex : X → I} (hIndex : Measurable chooseIndex) {P : I → X → Prop}
    (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | P (chooseIndex x) x} := by
  have eq : {x | P (chooseIndex x) x} = ⋃ i, (chooseIndex ⁻¹' {i}) ∩ {x | P i x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨_, rfl, hx⟩, fun ⟨_, h, hp⟩ => h.symm ▸ hp⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => ((MeasurableSet.singleton i).preimage hIndex).inter (hP i)

theorem least_index_eq_of_iff {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∃ n, P n) (hQ : ∃ n, Q n) (h : ∀ n, P n ↔ Q n) :
    Nat.find hP = Nat.find hQ :=
  le_antisymm (Nat.find_min' hP ((h _).mpr (Nat.find_spec hQ)))
    (Nat.find_min' hQ ((h _).mp (Nat.find_spec hP)))

theorem measurable_countable_eval {X I A : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace A] {f : X → I → A} {index : X → I}
    (hf : Measurable f) (hi : Measurable index) : Measurable fun x => f x (index x) := by
  intro s hs
  exact measurableSet_countable_choice_test hi
    (fun i => ((measurable_pi_apply i).comp hf) hs)

end HypersmoothCounterexamples.Comparisons

