import ComparisonProof.PeriodsCrop
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def integerSiteRadius {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i => (v i).natAbs

theorem abs_le_integerSiteRadius {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    (v i).natAbs ≤ integerSiteRadius v :=
  Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)

def clippedIncrementBudget (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (u j - n)

theorem clippedIncrementBudget_step (u : ℕ → ℕ) (n : ℕ) :
    clippedIncrementBudget u n + u n ≤ clippedIncrementBudget u (n+1) + (2*n+1) := by
  have base : clippedIncrementBudget u n ≤ (∑ j ∈ Finset.range n, (u j - (n+1))) + n := by
    unfold clippedIncrementBudget
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((u j - (n+1)) + 1) :=
        Finset.sum_le_sum fun j _ => by omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have new : clippedIncrementBudget u (n+1) =
      (∑ j ∈ Finset.range n, (u j - (n+1))) + (u n - (n+1)) := by
    unfold clippedIncrementBudget
    rw [Finset.sum_range_succ]
  omega

theorem clippedIncrementBudget_eventually_matches (u v : ℕ → ℕ) 
    (h : ∃ N, ∀ j ≥ N, u j = v j) :
    ∃ N, ∀ n ≥ N, clippedIncrementBudget u n = clippedIncrementBudget v n := by
  obtain ⟨N,hN⟩ := h
  let M := (Finset.range N).sup fun j => max (u j) (v j)
  refine ⟨M, fun n hn => ?_⟩
  unfold clippedIncrementBudget
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : N ≤ j
  · rw [hN j h]
  · have hi : max (u j) (v j) ≤ M := Finset.le_sup (f := fun j => max (u j) (v j))
      (Finset.mem_range.mpr (by omega))
    have hu := (le_max_left (u j) (v j)).trans (hi.trans hn)
    have hv := (le_max_right (u j) (v j)).trans (hi.trans hn)
    rw [Nat.sub_eq_zero_of_le hu, Nat.sub_eq_zero_of_le hv]

/-- Increase the integral potentials monotonically without changing their eventual relative alignment. -/
theorem exists_alignedSchedule {d : ℕ} {X : Type u} [MeasurableSpace X]
    (p : ℕ → X → Fin d → ℤ) (hp : ∀ n, Measurable (p n)) (L : ℕ → ℕ) :
    ∃ A : ℕ → X → Quadrant d,
      (∀ x, A 0 x = 0) ∧ (∀ n, Measurable (A n)) ∧
      (∀ n x i, A n x i + L n ≤ A (n+1) x i) ∧
      ∀ x y w, (∃ N, ∀ n ≥ N, p n x - p n y = w) →
        ∃ N, ∀ n ≥ N, cropDifference (A n x) (A n y) = w := by
  let p' (n : ℕ) (x : X) := if n = 0 then 0 else p n x
  have hp' (n : ℕ) : Measurable (p' n) := by
    by_cases h : n = 0
    · simpa [p', h] using (measurable_const : Measurable (fun _ : X => (0 : Fin d → ℤ)))
    · simpa [p', h] using hp n
  let u (x : X) (n : ℕ) := integerSiteRadius (p' (n+1) x - p' n x)
  have hu (n : ℕ) : Measurable (fun x => u x n) :=
    (measurable_of_countable (fun t : (Fin d → ℤ) × (Fin d → ℤ) =>
      integerSiteRadius (t.1 - t.2))).comp ((hp' (n+1)).prodMk (hp' n))
  let k (n : ℕ) (x : X) := clippedIncrementBudget (u x) n
  have hk (n : ℕ) : Measurable (k n) := by
    change Measurable (fun x => ∑ j ∈ Finset.range n, (u x j - n))
    exact (Finset.range n).measurable_fun_sum fun j _ =>
      (measurable_of_countable (fun m : ℕ => m - n)).comp (hu j)
  let B : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun n a => a + L n + (2*n+1))
  let a (n : ℕ) (x : X) (i : Fin d) : ℤ := p' n x i + ((B n + k n x : ℕ) : ℤ)
  have ha (n : ℕ) (i : Fin d) : Measurable (fun x => a n x i) := by
    exact (measurable_of_countable (fun t : ℤ × ℕ => t.1 + ((B n + t.2 : ℕ) : ℤ))).comp
      (((measurable_pi_apply i).comp (hp' n)).prodMk (hk n))
  have ha₀ (x : X) (i : Fin d) : a 0 x i = 0 := by
    simp [a,B,k,clippedIncrementBudget,p']
  have haStep (n : ℕ) (x : X) (i : Fin d) :
      a n x i + (L n : ℤ) ≤ a (n+1) x i := by
    have hclip := clippedIncrementBudget_step (u x) n
    have hU := abs_le_integerSiteRadius (p' (n+1) x - p' n x) i
    change (p' (n+1) x i - p' n x i).natAbs ≤ u x n at hU
    change k n x + u x n ≤ k (n+1) x + (2*n+1) at hclip
    have hB : B (n+1) = B n + L n + (2*n+1) := rfl
    unfold a
    rw [hB]
    omega
  have haPos (n : ℕ) (x : X) (i : Fin d) : 0 ≤ a n x i := by
    induction n with
    | zero => rw [ha₀]
    | succ n ih =>
      exact ih.trans ((le_add_of_nonneg_right (Int.natCast_nonneg (L n)) : a n x i ≤ _).trans
        (haStep n x i))
  let A (n : ℕ) (x : X) (i : Fin d) := (a n x i).toNat
  have hA (n : ℕ) (x : X) (i : Fin d) : ((A n x i : ℕ) : ℤ) = a n x i :=
    Int.toNat_of_nonneg (haPos n x i)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x
    funext i
    simp [A, ha₀]
  · intro n
    apply measurable_pi_lambda
    intro i
    exact (measurable_of_countable Int.toNat).comp (ha n i)
  · intro n x i
    have h := haStep n x i
    rw [← hA n x i, ← hA (n+1) x i] at h
    exact_mod_cast h
  · intro x y w h
    obtain ⟨N,hN⟩ := h
    let N' := max 1 N
    have align (n : ℕ) (hn : N' ≤ n) : p' n x - p' n y = w := by
      have hpos : n ≠ 0 := by have := (le_max_left 1 N).trans hn; omega
      simpa only [p', if_neg hpos] using hN n ((le_max_right 1 N).trans hn)
    have sameIncrement (n : ℕ) (hn : N' ≤ n) : u x n = u y n := by
      apply congrArg integerSiteRadius
      have h1 := align n hn
      have h2 := align (n+1) (hn.trans (Nat.le_succ _))
      calc
        p' (n+1) x - p' n x = (p' (n+1) x - p' (n+1) y) -
            (p' n x - p' n y) + (p' (n+1) y - p' n y) := by abel
        _ = p' (n+1) y - p' n y := by rw [h1,h2,sub_self,zero_add]
    obtain ⟨M,hM⟩ := clippedIncrementBudget_eventually_matches (u x) (u y) ⟨N',sameIncrement⟩
    refine ⟨max N' M, fun n hn => ?_⟩
    have hkEq : k n x = k n y := hM n ((le_max_right N' M).trans hn)
    have halign := align n ((le_max_left N' M).trans hn)
    funext i
    change ((A n x i : ℕ) : ℤ) - ((A n y i : ℕ) : ℤ) = w i
    rw [hA, hA]
    unfold a
    rw [hkEq, add_sub_add_right_eq_sub]
    exact congrFun halign i

end HypersmoothCounterexamples.Comparisons
