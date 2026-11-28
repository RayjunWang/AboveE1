import ComparisonProof.BenchFoundations
import HypersmoothProof.GalvinPrikry
import HypersmoothProof.PlanarProper

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev E1PowerPoint := ℕ → ℕ → Cantor

theorem increasing_related_crop (a : ℕ × ℕ) (x : Increasing) :
    IncreasingRelation x (increasingShift a x) := by
  refine ⟨a, 0, fun u => ?_⟩
  rw [add_zero, planarLabel_increasingShift]

theorem read_E1Power_cuts (f : Increasing → E1PowerPoint) (hf : Measurable f)
    (hom : ∀ x y, IncreasingRelation x y → PowerRel (ι := ℕ) E1 (f x) (f y)) :
    ∃ (M : Set ℕ) (cut : (ℕ × ℕ) → ℕ → Increasing → ℕ), M.Infinite ∧
      (∀ a i x j, cut a i x ≤ j → f x i j = f (increasingShift a x) i j) ∧
      (∀ a i, Continuous (fun x : RamseyCone M => cut a i x.val)) ∧
      ∀ i j k, Continuous (fun x : RamseyCone M => f x.val i j k) := by
  classical
  have hWitness (a : ℕ × ℕ) (i : ℕ) (x : Increasing) :
      ∃ n : ℕ, ∀ j, n ≤ j → f x i j = f (increasingShift a x) i j :=
    hom _ _ (increasing_related_crop a x) i
  let cut (a : ℕ × ℕ) (i : ℕ) (x : Increasing) := Nat.find (hWitness a i x)
  have cutMeas (a : ℕ × ℕ) (i : ℕ) : Measurable (cut a i) := by
    refine measurable_find (hWitness a i) fun n => ?_
    rw [show {x | ∀ j : ℕ, n ≤ j → f x i j = f (increasingShift a x) i j} =
        ⋂ j : ℕ, ⋂ _ : n ≤ j, {x | f x i j = f (increasingShift a x) i j} by
      ext x
      simp]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf))
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).comp (continuous_increasingShift a).measurable)
  let C : ((ℕ × ℕ) × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → Set Increasing :=
    Sum.elim (fun t => {x | cut t.1 t.2.1 x = t.2.2}) (fun t => {x | f x t.1 t.2.1 t.2.2 = true})
  have hm (j : ((ℕ × ℕ) × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : MeasurableSet (C j) := by
    cases j with
    | inl p => exact (measurableSet_singleton p.2.2).preimage (cutMeas p.1 p.2.1)
    | inr p => exact (measurableSet_singleton true).preimage ((measurable_pi_apply p.2.2).comp
        ((measurable_pi_apply p.2.1).comp ((measurable_pi_apply p.1).comp hf)))
  obtain ⟨M, _, hM, hRead⟩ := ramsey_read_borel_sets C hm Set.univ Set.infinite_univ
  refine ⟨M, cut, hM, fun a i x j => Nat.find_spec (hWitness a i x) j, fun a i => ?_, fun i j k => ?_⟩
  · apply continuous_of_prefix_locally
    intro x
    obtain ⟨len, hlen⟩ := hRead (.inl (a, i, cut a i x.val))
    exact ⟨len, fun y he => (hlen x.val x.property y.val y.property he).mp rfl⟩
  · apply continuous_of_prefix_locally
    intro x
    obtain ⟨len, hlen⟩ := hRead (.inr (i, j, k))
    refine ⟨len, fun y h => ?_⟩
    have e : f x.val i j k = true ↔ f y.val i j k = true := hlen _ x.property _ y.property h
    cases hx : f x.val i j k <;> cases hy : f y.val i j k <;> simp_all

end HypersmoothCounterexamples.Comparisons
