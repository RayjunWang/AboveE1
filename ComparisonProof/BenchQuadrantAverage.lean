import ComparisonProof.SiteAxis
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Prod

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev AverageBox (d n : ℕ) := Fin d → Fin (n + 1)

def averageBoxSite {d n : ℕ} (u : AverageBox d n) : Quadrant d := fun i => (u i).val

noncomputable def quadrantAverage {d : ℕ} (g : Quadrant d → ℝ) (n : ℕ) : ℝ :=
  (∑ u : AverageBox d n, g (averageBoxSite u)) / (Fintype.card (AverageBox d n) : ℝ)

theorem quadrantAverage_nonneg {d : ℕ} {g : Quadrant d → ℝ} (hg : ∀ u, 0 ≤ g u) (n : ℕ) :
    0 ≤ quadrantAverage g n := div_nonneg (Finset.sum_nonneg fun u _ => hg (averageBoxSite u)) (by positivity)

theorem quadrantAverage_le_one {d : ℕ} {g : Quadrant d → ℝ} (hg : ∀ u, g u ≤ 1) (n : ℕ) :
    quadrantAverage g n ≤ 1 := by
  unfold quadrantAverage
  have hpos : (0 : ℝ) < Fintype.card (AverageBox d n) := by
    exact_mod_cast Fintype.card_pos (α := AverageBox d n)
  apply (div_le_iff₀ hpos).mpr
  simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum (s := Finset.univ) fun u _ => hg (averageBoxSite u))

theorem quadrantAverage_shiftAxis {d : ℕ} (g : Quadrant d → ℝ) (hg : ∀ u, g u ∈ Set.Icc 0 1)
    (i : Fin d) (n : ℕ) :
    |quadrantAverage (fun u => g (u + axisSite i 1)) n - quadrantAverage g n| ≤ 1 / ((n : ℝ) + 1) := by
  classical
  let R := {j : Fin d // j ≠ i} → Fin (n + 1)
  let e : AverageBox d n ≃ Fin (n + 1) × R := Equiv.piSplitAt i (fun _ => Fin (n + 1))
  let val (r : R) (j : ℕ) : Quadrant d := fun a => if h : a = i then j else (r ⟨a, h⟩).val
  have atSite (k : Fin (n + 1)) (r : R) : averageBoxSite (e.symm (k,r)) = val r k.val := by
    funext a
    by_cases h : a = i
    · subst a
      simp [e, Equiv.piSplitAt, val, averageBoxSite]
    · simp [e, Equiv.piSplitAt, val, averageBoxSite, h]
  have atNext (k : Fin (n + 1)) (r : R) :
      averageBoxSite (e.symm (k,r)) + axisSite i 1 = val r (k.val + 1) := by
    rw [atSite]
    funext a
    by_cases h : a = i <;> simp [val, axisSite, h]
  have slice (r : R) :
      ∑ k : Fin (n + 1), (g (val r (k.val + 1)) - g (val r k.val)) = g (val r (n + 1)) - g (val r 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => g (val r (k + 1)) - g (val r k))]
    simpa only [← Finset.sum_neg_distrib, neg_sub] using
      congrArg Neg.neg (Finset.sum_range_sub' (fun k => g (val r k)) (n + 1))
  have numerator :
      (∑ u : AverageBox d n, (g (averageBoxSite u + axisSite i 1) - g (averageBoxSite u))) =
      ∑ r : R, (g (val r (n + 1)) - g (val r 0)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [atNext, atSite]
    exact slice r
  have card : Fintype.card (AverageBox d n) = (n + 1) * Fintype.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have size : |∑ r : R, (g (val r (n + 1)) - g (val r 0))| ≤ (Fintype.card R : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have one (r : R) : |g (val r (n + 1)) - g (val r 0)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [(hg (val r (n + 1))).1, (hg (val r 0)).2],
        by linarith [(hg (val r (n + 1))).2, (hg (val r 0)).1]⟩
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) fun r _ => one r)
  simp only [quadrantAverage, ← sub_div, ← Finset.sum_sub_distrib, numerator, card,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, abs_div, abs_of_nonneg (by positivity :
      0 ≤ ((n : ℝ) + 1) * (Fintype.card R : ℝ))]
  calc
    _ ≤ (Fintype.card R : ℝ) / (((n : ℝ) + 1) * (Fintype.card R : ℝ)) :=
      div_le_div_of_nonneg_right size (by positivity)
    _ = _ := by field_simp

theorem quadrantAverage_shiftBound {d : ℕ} (g : Quadrant d → ℝ) (hg : ∀ u, g u ∈ Set.Icc 0 1)
    (b : Quadrant d) (n : ℕ) :
    |quadrantAverage (fun u => g (u + b)) n - quadrantAverage g n| ≤
      (∑ i, (b i : ℝ)) / ((n : ℝ) + 1) := by
  classical
  have inductionStep (m : ℕ) : ∀ b : Quadrant d, (∑ i, b i) = m →
      |quadrantAverage (fun u => g (u + b)) n - quadrantAverage g n| ≤
        (∑ i, (b i : ℝ)) / ((n : ℝ) + 1) := by
    induction m with
    | zero =>
      intro b h
      have hz : b = 0 := funext fun i => Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)).trans h.le)
      subst b
      simp
    | succ m ih =>
      intro b h
      obtain ⟨i, hi⟩ : ∃ i, 0 < b i := by
        by_contra! none
        have hz : b = 0 := funext fun i => Nat.eq_zero_of_le_zero (none i)
        simp [hz] at h
      let a : Quadrant d := fun j => if j = i then b j - 1 else b j
      have ha : a + axisSite i 1 = b := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [a, axisSite, Nat.sub_add_cancel hi]
        · simp [a, axisSite, hj]
      have hsum (s : ℕ) : (∑ j : Fin d, axisSite i s j) = s := by
        simp [axisSite]
      have hma : (∑ i, a i) = m := by
        rw [← ha] at h
        have hq := hsum 1
        simp only [Pi.add_apply, Finset.sum_add_distrib, hq] at h
        omega
      have he := quadrantAverage_shiftAxis (fun u => g (u + a)) (fun u => hg (u + a)) i n
      have hh : (fun u => g (u + axisSite i 1 + a)) = fun u => g (u + b) := by
        funext u
        rw [← ha]
        congr 1
        abel
      rw [hh] at he
      calc
        _ ≤ |quadrantAverage (fun u => g (u + b)) n - quadrantAverage (fun u => g (u + a)) n| +
            |quadrantAverage (fun u => g (u + a)) n - quadrantAverage g n| := abs_sub_le _ _ _
        _ ≤ 1 / ((n : ℝ) + 1) + (∑ i, (a i : ℝ)) / ((n : ℝ) + 1) := add_le_add he (ih a hma)
        _ = _ := by
          have hq := congrArg (fun n : ℕ => (n : ℝ)) (hsum 1)
          simp only [Nat.cast_sum, Nat.cast_one] at hq
          rw [← ha]
          simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, hq]
          ring
  exact inductionStep _ b rfl

end HypersmoothCounterexamples.Comparisons
