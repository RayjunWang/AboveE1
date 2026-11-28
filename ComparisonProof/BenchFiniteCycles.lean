import ComparisonProof.PeriodsNames
import Mathlib.Dynamics.PeriodicPts.Defs

set_option autoImplicit false

open Function MeasureTheory

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- A periodic Borel transformation admits three colors on its nontrivial successor edges. -/
theorem exists_measurable_cycleColor {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (T : X → X) (hT : Measurable T) (N : ℕ) (hN : 0 < N) (hCycle : ∀ x, (T^[N]) x = x) :
    ∃ color : X → Fin 3, Measurable color ∧ ∀ x, T x ≠ x → color (T x) ≠ color x := by
  classical
  let enc := embeddingReal X
  have hEnc := measurableEmbedding_embeddingReal X
  let key (x : X) (n : ℕ) := enc ((T^[n]) x)
  let best (n : ℕ) (x : X) : Prop := ∀ k : ℕ, key x n ≤ key x k
  have hExist (x : X) : ∃ n, best n x := by
    let f (n : Fin N) := key x n
    let n₀ : Fin N := ⟨0, hN⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨n₀, Finset.mem_univ n₀⟩
    refine ⟨i.val, fun k => ?_⟩
    let j : Fin N := ⟨k % N, Nat.mod_lt _ hN⟩
    have h := hi j (Finset.mem_univ j)
    have eq : (T^[k % N]) x = (T^[k]) x := (show IsPeriodicPt T N x from hCycle x).iterate_mod_apply k
    change key x i.val ≤ enc ((T^[k % N]) x) at h
    rw [eq] at h
    exact h
  let wait (x : X) := Nat.find (hExist x)
  have hWait : Measurable wait := by
    refine Measurable.find (f := fun n (_ : X) => n) (p := best) (fun _ => measurable_const) ?_ hExist
    intro n
    change MeasurableSet {x : X | ∀ k : ℕ, key x n ≤ key x k}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (hEnc.measurable.comp (hT.iterate n)) (hEnc.measurable.comp (hT.iterate k))
  have key_next (x : X) (n : ℕ) : key (T x) n = key x (n + 1) :=
    congrArg enc (iterate_succ_apply T n x).symm
  have key_prev (x : X) (n : ℕ) : ∃ i, key x n = key (T x) i := by
    cases n with
    | zero =>
      refine ⟨N - 1, ?_⟩
      rw [key_next, show N - 1 + 1 = N by omega]
      exact congrArg enc (hCycle x).symm
    | succ n => exact ⟨n, (key_next x n).symm⟩
  have best_next (x : X) (n : ℕ) : best n (T x) ↔ best (n + 1) x := by
    constructor
    · intro h k
      obtain ⟨j, hj⟩ := key_prev x k
      rw [← key_next, hj]
      exact h j
    · intro h k
      rw [key_next, key_next]
      exact h (k + 1)
  have hstep (x : X) (h : wait x ≠ 0) : wait (T x) + 1 = wait x := by
    have h1 : wait x ≤ wait (T x) + 1 :=
      Nat.find_min' (hExist x) ((best_next x _).mp (Nat.find_spec (hExist (T x))))
    have hh : best (wait x - 1) (T x) := by
      apply (best_next x _).mpr
      rw [show wait x - 1 + 1 = wait x by omega]
      exact Nat.find_spec (hExist x)
    have h2 : wait (T x) ≤ wait x - 1 := Nat.find_min' (hExist (T x)) hh
    omega
  have hzero (x : X) (hne : T x ≠ x) (hx : wait x = 0) : wait (T x) ≠ 0 := by
    intro hy
    have hb₀ : best 0 x := by simpa only [← hx] using Nat.find_spec (hExist x)
    have hNext := (best_next x 0).mp (show best 0 (T x) from by
      simpa only [← hy] using Nat.find_spec (hExist (T x)))
    have hEq : key x 0 = key x 1 := le_antisymm (hb₀ 1) (hNext 0)
    exact hne (hEnc.injective hEq.symm)
  let paint (n : ℕ) : Fin 3 := if n = 0 then ⟨2, by decide⟩ else ⟨n % 2, by omega⟩
  refine ⟨paint ∘ wait, (measurable_of_countable paint).comp hWait, ?_⟩
  intro x hx e
  have eq := congrArg Fin.val e
  change (paint (wait (T x))).val = (paint (wait x)).val at eq
  by_cases h : wait x = 0
  · have hn := hzero x hx h
    simp [paint, h, hn] at eq
    omega
  · have hS := hstep x h
    by_cases h' : wait (T x) = 0
    · simp [paint, h, h'] at eq
      omega
    · simp [paint, h, h'] at eq
      omega

end HypersmoothCounterexamples.Comparisons
