import ComparisonProof.FiniteTail
import ComparisonProof.CountableSelection

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev FiniteFreeCantor (d : ℕ) :=
  {x : Quadrant d → Cantor // (tailOrbitLimit x).Finite ∧ HasFreeTranslates x}

theorem hasFreeTranslates_forward {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) (a : Quadrant d) : HasFreeTranslates (forward a x) := by
  intro b c h
  change forward b (forward a x) = forward c (forward a x) at h
  rw [forward_add_eq, forward_add_eq] at h
  exact add_right_cancel (hx h)

def finiteFreeForward {d : ℕ} (a : Quadrant d) (x : FiniteFreeCantor d) :
    FiniteFreeCantor d :=
  ⟨forward a x.val, (tailOrbitLimit_forward_eq x.val a).symm ▸ x.property.1,
    hasFreeTranslates_forward x.property.2 a⟩

theorem finiteFreeForward_measurable {d : ℕ} (a : Quadrant d) :
    Measurable (finiteFreeForward a) :=
  ((forward_measurable a).comp measurable_subtype_coe).subtype_mk

noncomputable def finiteOrbitPeriod {d : ℕ} (x : FiniteFreeCantor d) : ℕ :=
  (tailOrbitLimit x.val).ncard.factorial

@[simp] theorem finiteOrbitPeriod_forward {d : ℕ} (a : Quadrant d) (x : FiniteFreeCantor d) :
    finiteOrbitPeriod (finiteFreeForward a x) = finiteOrbitPeriod x := by
  exact congrArg (fun K : Set (Quadrant d → Cantor) => K.ncard.factorial)
    (tailOrbitLimit_forward_eq x.val a)

def finiteOrbitDisagrees {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) (j : ℕ) : Prop :=
  ∃ u : Quadrant d, x.val u j ≠ x.val (u + axisSite i (finiteOrbitPeriod x)) j

theorem finiteOrbitDisagrees_exists {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) :
    ∃ j, finiteOrbitDisagrees i x j := by
  by_contra! h
  let v := axisSite i (finiteOrbitPeriod x)
  have equal : forward v x.val = forward 0 x.val := by
    funext u j
    have e : x.val u j = x.val (u + axisSite i (finiteOrbitPeriod x)) j :=
      not_ne_iff.mp (fun ne => h j ⟨u, ne⟩)
    simpa [forward, v] using e.symm
  exact axisSite_ne_zero i (Nat.factorial_ne_zero _) (x.property.2 equal)

/-- The first layer on which the factorial period of the tail limit still
has a disagreement. Its value tends to infinity along deep crops. -/
noncomputable def finiteTailClock {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) : ℕ := by
  classical
  exact Nat.find (finiteOrbitDisagrees_exists i x)

theorem finiteTailClock_spec {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) :
    finiteOrbitDisagrees i x (finiteTailClock i x) := by
  classical
  exact Nat.find_spec (finiteOrbitDisagrees_exists i x)

theorem finiteTailClock_measurable {d : ℕ} (i : Fin d) :
    Measurable (finiteTailClock i) := by
  classical
  have hp : Measurable (finiteOrbitPeriod (d := d)) :=
    (measurable_of_countable Nat.factorial).comp
      ((measurable_cantorTailOrbit_ncard d).comp measurable_subtype_coe)
  refine measurable_find (finiteOrbitDisagrees_exists i) fun j => ?_
  refine measurableSet_countable_choice_test
    (P := fun m x => ∃ u : Quadrant d, x.val u j ≠ x.val (u + axisSite i m) j) hp fun m => ?_
  have e : {x : FiniteFreeCantor d | ∃ u, x.val u j ≠ x.val (u + axisSite i m) j} =
      ⋃ u : Quadrant d, {x : FiniteFreeCantor d | x.val u j ≠ x.val (u + axisSite i m) j} := by
    ext x
    simp
  rw [e]
  refine MeasurableSet.iUnion fun u =>
    (measurableSet_eq_fun ?_ ?_).compl
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply u).comp measurable_subtype_coe)
  · exact (measurable_pi_apply j).comp
      ((measurable_pi_apply (u + axisSite i m)).comp measurable_subtype_coe)

theorem finiteTailClock_uniform_growth {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d)
    (bound : ℕ) :
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ j, n ≤ u j) →
      bound ≤ finiteTailClock i (finiteFreeForward u x) := by
  classical
  choose n hn using finiteTail_bit_eventually_agrees x.val x.property.1 i
  let N := (Finset.range bound).sup n
  refine ⟨N, ?_⟩
  intro u hu
  by_contra! h
  let k := finiteTailClock i (finiteFreeForward u x)
  have hk : n k ≤ N := Finset.le_sup (f := n) (Finset.mem_range.mpr h)
  obtain ⟨w, hw⟩ := finiteTailClock_spec i (finiteFreeForward u x)
  have eq := hn k (w + u) (fun j => hk.trans ((hu j).trans (Nat.le_add_left (u j) (w j))))
  apply hw
  change x.val (w + u) k =
    x.val (w + axisSite i (finiteOrbitPeriod (finiteFreeForward u x)) + u) k
  rw [finiteOrbitPeriod_forward, add_right_comm w]
  exact eq

end HypersmoothCounterexamples.Comparisons

