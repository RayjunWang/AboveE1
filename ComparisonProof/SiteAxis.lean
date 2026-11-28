import ComparisonProof.LatticeBasics

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def axisSite {d : ℕ} (i : Fin d) (n : ℕ) : Quadrant d :=
  fun j => if j = i then n else 0

@[simp] theorem axisSite_zero {d : ℕ} (i : Fin d) : axisSite i 0 = 0 := by
  funext j
  simp [axisSite]

theorem axisSite_add {d : ℕ} (i : Fin d) (n m : ℕ) :
    axisSite i n + axisSite i m = axisSite i (n + m) := by
  funext j
  by_cases h : j = i <;> simp [axisSite, h]

theorem axisSite_ne_zero {d : ℕ} (i : Fin d) {n : ℕ} (hn : n ≠ 0) :
    axisSite i n ≠ 0 := by
  intro e
  apply hn
  simpa [axisSite] using congrFun e i

end HypersmoothCounterexamples.Comparisons
