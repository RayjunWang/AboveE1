import ComparisonProof.Core
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

def realSite {d : ℕ} (u : Quadrant d) : Fin d → ℝ := fun i => (u i : ℝ)

theorem realChart_apply_sum {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (v : Fin r → ℝ)
    (i : Fin D) : realChart W v i = ∑ j, (W i j : ℝ) * v j := by
  rfl

theorem realChart_add {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (u v : Fin r → ℝ) :
    realChart W (u + v) = realChart W u + realChart W v := by
  funext i
  simp [realChart_apply_sum, mul_add, Finset.sum_add_distrib]

theorem realChart_smul {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (a : ℝ) (v : Fin r → ℝ) :
    realChart W (a • v) = a • realChart W v := by
  funext i
  simp only [realChart_apply_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem realChart_sub {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (u v : Fin r → ℝ) :
    realChart W (u - v) = realChart W u - realChart W v := by
  funext i
  simp [realChart_apply_sum, mul_sub, Finset.sum_sub_distrib]

theorem realChart_natChart {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (u : Quadrant r) :
    realChart W (realSite u) = realSite (natChart W u) := by
  funext i
  change (∑ j, (W i j : ℝ) * (u j : ℝ)) = ((∑ j, W i j * u j : ℕ) : ℝ)
  push_cast
  rfl

theorem exists_strictMono_const_fiber {A : Type*} [Finite A] (f : ℕ → A) :
    ∃ a : A, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, f (s n) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have ha' : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  have existsNext (n : ℕ) : ∃ m : ℕ, f m = a ∧ n < m := ha'.exists_gt n
  choose next hnext using existsNext
  let s (n : ℕ) := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ m => next m) n
  refine ⟨a, s, strictMono_nat_of_lt_succ fun n => (hnext (s n)).2, ?_⟩
  intro n
  cases n with
  | zero => exact (hnext 0).1
  | succ n => exact (hnext (s n)).1

theorem orthantBuffer {D : ℕ} (p b : Quadrant D) (z : ℕ → Quadrant D)
    (hBase : ∀ n i, b i ≤ z n i) (hGrow : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) :
    ∃ k : ℕ → ℕ, (∀ n i, b i + k n * p i ≤ z n i) ∧ Tendsto k atTop atTop := by
  classical
  let candidates (n : ℕ) := (Finset.range (n + 1)).filter (fun m => ∀ i, b i + m * p i ≤ z n i)
  let k (n : ℕ) := (candidates n).sup id
  have hk (n : ℕ) : k n ∈ candidates n := by
    have hn : (candidates n).Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), fun i => by simpa using hBase n i⟩⟩
    obtain ⟨m, hm, heq⟩ := Finset.sup_mem_of_nonempty (f := id) hn
    change m = k n at heq
    exact heq ▸ hm
  refine ⟨k, fun n => (Finset.mem_filter.mp (hk n)).2, ?_⟩
  apply tendsto_atTop.mpr
  intro m
  let bound := Finset.univ.sup (fun i => b i + m * p i)
  filter_upwards [hGrow bound, eventually_ge_atTop m] with n hn hm
  apply Finset.le_sup (s := candidates n) (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), fun i =>
    (Finset.le_sup (f := fun i => b i + m * p i) (Finset.mem_univ i)).trans (hn i)⟩

theorem floorChartResidue {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (z b : Quadrant D) (v : Fin r → ℝ) (hv : ∀ j, 0 ≤ v j)
    (h : realSite z = realSite b + realChart W v) :
    ∃ o : Quadrant D, z = o + natChart W (fun j => ⌊v j⌋₊) ∧
      ∀ i, o i ≤ b i + ∑ j, W i j := by
  let u : Quadrant r := fun j => ⌊v j⌋₊
  let rem := v - realSite u
  have hrLo (j : Fin r) : 0 ≤ rem j := by
    change 0 ≤ v j - ((u j : ℕ) : ℝ)
    exact sub_nonneg.mpr (Nat.floor_le (hv j))
  have hrHi (j : Fin r) : rem j ≤ 1 := by
    have h := Nat.lt_floor_add_one (v j)
    change v j - ((u j : ℕ) : ℝ) ≤ 1
    change v j < (u j : ℝ) + 1 at h
    linarith
  have hbnd (i : Fin D) : 0 ≤ realChart W rem i ∧ realChart W rem i ≤ ∑ j, (W i j : ℝ) := by
    rw [realChart_apply_sum]
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hrLo j)
    · apply Finset.sum_le_sum
      intro j _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrHi j) (Nat.cast_nonneg (W i j))
  have heq (i : Fin D) : (z i : ℝ) =
      (b i : ℝ) + (natChart W u i : ℝ) + realChart W rem i := by
    have hp := congrFun h i
    change (z i : ℝ) = (b i : ℝ) + realChart W v i at hp
    have hs := congrFun (realChart_sub W v (realSite u)) i
    rw [realChart_natChart] at hs
    change realChart W rem i = realChart W v i - (natChart W u i : ℝ) at hs
    linarith
  have hz (i : Fin D) : natChart W u i ≤ z i := by
    have hx := heq i
    have hLo := (hbnd i).1
    have hBase : (0 : ℝ) ≤ (b i : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show (natChart W u i : ℝ) ≤ (z i : ℝ) by linarith)
  let o := z - natChart W u
  refine ⟨o, ?_, fun i => ?_⟩
  · funext i
    change z i = z i - natChart W u i + natChart W u i
    exact (Nat.sub_add_cancel (hz i)).symm
  · have hsum := (hbnd i).2
    have hh := heq i
    change z i - natChart W u i ≤ b i + ∑ j, W i j
    have hNat : z i ≤ b i + (∑ j, W i j) + natChart W u i := by
      exact_mod_cast (show (z i : ℝ) ≤ (b i : ℝ) + (∑ j, (W i j : ℝ)) + (natChart W u i : ℝ) by
        linarith)
    omega

end HypersmoothCounterexamples.Comparisons
