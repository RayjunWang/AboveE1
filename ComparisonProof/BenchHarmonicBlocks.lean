import ComparisonProof.BenchOtherArrows
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Set Function Topology
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev UnitSequences := ℕ → Set.Icc (0 : ℝ) 1

def UnitL1 (x y : UnitSequences) : Prop :=
  Summable fun n : ℕ => |(x n).val - (y n).val|

private abbrev DyadicBlocks := Σ n : ℕ, Fin (2 ^ n)

private def blockIndex (u : DyadicBlocks) : ℕ := 2 ^ u.1 - 1 + u.2.val

private theorem blockIndex_succ (u : DyadicBlocks) : blockIndex u + 1 = 2^u.1 + u.2.val := by
  unfold blockIndex
  have h : 0 < (2:ℕ)^u.1 := by positivity
  omega

private theorem index_log (u : DyadicBlocks) : Nat.log 2 (blockIndex u + 1) = u.1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [blockIndex_succ]
    exact Nat.le_add_right _ _
  · rw [blockIndex_succ, pow_succ]
    have h := u.2.isLt
    omega

private noncomputable def blockEquiv : DyadicBlocks ≃ ℕ := Equiv.ofBijective blockIndex (by
  constructor
  · intro x y h
    have he : x.1 = y.1 := by rw [← index_log x, ← index_log y, h]
    cases x with
    | mk n i =>
      cases y with
      | mk m j =>
        dsimp only at he
        subst m
        have heq : i = j := Fin.ext (Nat.add_left_cancel h)
        cases heq
        rfl
  · intro n
    let k := Nat.log 2 (n+1)
    have hlow : (2:ℕ)^k ≤ n+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    have hhigh : n+1 < (2:ℕ)^(k+1) := Nat.lt_pow_succ_log_self (by decide) (n+1)
    let v : Fin (2^k) := ⟨n+1-2^k, by rw [pow_succ] at hhigh; omega⟩
    refine ⟨⟨k,v⟩, ?_⟩
    have h := blockIndex_succ ⟨k,v⟩
    change blockIndex ⟨k,v⟩ + 1 = (2:ℕ)^k + (n+1-2^k) at h
    omega)

private noncomputable def roundAt (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℕ :=
  ⌊(2 : ℝ) ^ n * x.val⌋₊

private theorem roundAt_bound (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : roundAt n x ≤ 2^n := by
  have hl := Nat.floor_le (show 0 ≤ (2 : ℝ)^n * x.val from mul_nonneg (by positivity) x.property.1)
  have hu : (2 : ℝ)^n * x.val ≤ (2 : ℝ)^n := by
    simpa using mul_le_mul_of_nonneg_left x.property.2 (show 0 ≤ (2 : ℝ)^n by positivity)
  unfold roundAt
  exact_mod_cast hl.trans hu

private noncomputable def rowsCode (x : UnitSequences) (i : ℕ) : Bool :=
  let q := blockEquiv.symm i
  decide (q.2.val < roundAt q.1 (x q.1))

private theorem rowsCode_measurable : Measurable rowsCode := by
  have hR (n : ℕ) : Measurable (roundAt n) := by
    apply measurable_to_countable'
    intro m
    have heq : roundAt n ⁻¹' {m} =
        (fun x : Set.Icc (0 : ℝ) 1 => (2 : ℝ)^n * x.val) ⁻¹'
          Set.Ico (m : ℝ) ((m : ℝ)+1) := by
      ext x
      exact Nat.floor_eq_iff (mul_nonneg (by positivity) x.property.1)
    rw [heq]
    exact (measurable_const.mul measurable_subtype_coe) measurableSet_Ico
  apply measurable_pi_lambda
  intro i
  let q := blockEquiv.symm i
  exact (measurable_of_countable (fun a : ℕ => decide (q.2.val < a))).comp
    ((hR q.1).comp (measurable_pi_apply q.1))

private noncomputable def diffWeight (x y : UnitSequences) (u : DyadicBlocks) : ℝ :=
  if decide (u.2.val < roundAt u.1 (x u.1)) = decide (u.2.val < roundAt u.1 (y u.1))
  then 0 else 1 / ((blockIndex u : ℝ) + 1)

private theorem diffWeight_nonneg (x y : UnitSequences) (u : DyadicBlocks) :
    0 ≤ diffWeight x y u := by unfold diffWeight; split <;> positivity

private theorem block_summable_iff (x y : UnitSequences) :
    SummableSymmetricDifference (rowsCode x) (rowsCode y) ↔
      Summable fun n : ℕ => ∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩ := by
  have hE : SummableSymmetricDifference (rowsCode x) (rowsCode y) ↔ Summable (diffWeight x y) := by
    unfold SummableSymmetricDifference
    rw [← blockEquiv.summable_iff]
    apply Iff.of_eq
    congr 1
    funext u
    have he : blockEquiv u = blockIndex u := rfl
    have hc (z : UnitSequences) :
        rowsCode z (blockEquiv u) = decide (u.2.val < roundAt u.1 (z u.1)) := by
      unfold rowsCode
      rw [Equiv.symm_apply_apply]
    change (if rowsCode x (blockEquiv u) = rowsCode y (blockEquiv u)
      then 0 else 1 / ((blockEquiv u : ℝ)+1)) = diffWeight x y u
    rw [hc x, hc y, he]
    rfl
  rw [hE, summable_sigma_of_nonneg (diffWeight_nonneg x y)]
  simp only [tsum_fintype]
  exact ⟨And.right, fun h => ⟨fun _ => (hasSum_fintype _).summable, h⟩⟩

private theorem thresholdDiffCount {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j : Fin N, (if decide (j.val < a) = decide (j.val < b) then 0 else (1 : ℝ)) =
      (b : ℝ) - (a : ℝ) := by
  have hcond (j : ℕ) :
      (if decide (j < a) = decide (j < b) then 0 else (1 : ℝ)) =
        if j ∈ Finset.Ico a b then 1 else 0 := by
    by_cases ha : j < a <;> by_cases hb : j < b
    · simp [ha, hb]
    · omega
    · simp [ha, hb, le_of_not_gt ha]
    · simp [ha, hb]
  rw [Fin.sum_univ_eq_sum_range (fun j => if decide (j < a) = decide (j < b) then 0 else (1 : ℝ))]
  simp only [hcond, Finset.sum_boole, Finset.filter_mem_eq_inter]
  have him : Finset.range N ∩ Finset.Ico a b = Finset.Ico a b := by
    apply Finset.inter_eq_right.mpr
    intro j hj
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hbN)
  rw [him, Nat.card_Ico, Nat.cast_sub hab]

private theorem prefixDiffCount {N a b : ℕ} (haN : a ≤ N) (hbN : b ≤ N) :
    ∑ j : Fin N, (if decide (j.val < a) = decide (j.val < b) then 0 else (1 : ℝ)) =
      |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with hab | hba
  · rw [thresholdDiffCount hab hbN, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hab)
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
    simpa only [eq_comm] using thresholdDiffCount hba haN

private theorem harmonic_le (u : DyadicBlocks) :
    1 / (2 * (2 : ℝ)^u.1) ≤ 1 / ((blockIndex u : ℝ)+1) ∧
      1 / ((blockIndex u : ℝ)+1) ≤ 1 / (2 : ℝ)^u.1 := by
  have heq : (blockIndex u : ℝ)+1 = (2:ℝ)^u.1 + u.2.val := by
    exact_mod_cast blockIndex_succ u
  rw [heq]
  have hr : (u.2.val : ℝ) ≤ (2 : ℝ)^u.1 := by exact_mod_cast u.2.isLt.le
  constructor <;> apply one_div_le_one_div_of_le <;> nlinarith

private theorem blockWeights (x y : UnitSequences) (n : ℕ) :
    |(roundAt n (x n) : ℝ) - roundAt n (y n)| / (2 * (2 : ℝ)^n) ≤
        ∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩ ∧
      (∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩) ≤
        |(roundAt n (x n) : ℝ) - roundAt n (y n)| / (2 : ℝ)^n := by
  let F (j : Fin (2^n)) : ℝ :=
    if decide (j.val < roundAt n (x n)) = decide (j.val < roundAt n (y n)) then 0 else 1
  have hcount : (∑ j, F j) = |(roundAt n (x n) : ℝ) - roundAt n (y n)| :=
    prefixDiffCount (roundAt_bound n (x n)) (roundAt_bound n (y n))
  rw [← hcount, div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  constructor <;> apply Finset.sum_le_sum <;> intro j _
  · by_cases hj : decide (j.val < roundAt n (x n)) = decide (j.val < roundAt n (y n))
    · simp only [diffWeight, F, if_pos hj, zero_mul, le_refl]
    · simpa only [diffWeight, F, if_neg hj, one_mul, one_div] using (harmonic_le ⟨n,j⟩).1
  · by_cases hj : decide (j.val < roundAt n (x n)) = decide (j.val < roundAt n (y n))
    · simp only [diffWeight, F, if_pos hj, zero_mul, le_refl]
    · simpa only [diffWeight, F, if_neg hj, one_mul, one_div] using (harmonic_le ⟨n,j⟩).2

private theorem rounding_error (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    |(roundAt n x : ℝ) / (2 : ℝ)^n - x.val| ≤ 1 / (2 : ℝ)^n := by
  have hC : 0 < (2 : ℝ)^n := by positivity
  have h₁ := Nat.floor_le (show 0 ≤ (2 : ℝ)^n * x.val from mul_nonneg hC.le x.property.1)
  have h₂ := Nat.lt_floor_add_one ((2 : ℝ)^n * x.val)
  have hl : x.val - 1 / (2 : ℝ)^n ≤ (roundAt n x : ℝ) / (2 : ℝ)^n := by
    apply (le_div_iff₀ hC).mpr
    rw [sub_mul, div_mul_cancel₀ _ hC.ne']
    change _ ≤ (⌊(2 : ℝ)^n * x.val⌋₊ : ℝ)
    nlinarith
  have hu : (roundAt n x : ℝ) / (2 : ℝ)^n ≤ x.val := by
    apply (div_le_iff₀ hC).mpr
    simpa only [roundAt, mul_comm] using h₁
  rw [abs_le]
  have hnon : 0 ≤ 1 / (2 : ℝ)^n := by positivity
  exact ⟨by linarith, by linarith⟩

theorem bench_unitL1_borelReducible_E2 :
    BorelReducible UnitL1 SummableSymmetricDifference := by
  refine ⟨rowsCode, rowsCode_measurable, fun x y => ?_⟩
  rw [block_summable_iff]
  let d (n : ℕ) := |(x n).val - (y n).val|
  let a (n : ℕ) := |(roundAt n (x n) : ℝ) - roundAt n (y n)| / (2 : ℝ)^n
  let b (n : ℕ) := ∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩
  let err (n : ℕ) := 2 * (1 / (2 : ℝ)^n)
  have hErr : Summable err := by
    simpa [err, one_div, inv_pow] using summable_geometric_two.mul_left (2 : ℝ)
  have hA (n : ℕ) : a n ≤ d n + err n ∧ d n ≤ a n + err n := by
    have C : 0 < (2 : ℝ)^n := by positivity
    have h₁ := rounding_error n (x n)
    have h₂ := rounding_error n (y n)
    have hdiff :
        (roundAt n (x n) : ℝ) / (2 : ℝ)^n - roundAt n (y n) / (2 : ℝ)^n =
          ((roundAt n (x n) : ℝ) - roundAt n (y n)) / (2 : ℝ)^n := by ring
    let g := ((roundAt n (x n) : ℝ) / (2 : ℝ)^n - (x n).val) -
        ((roundAt n (y n) : ℝ) / (2 : ℝ)^n - (y n).val)
    have hgap : |g| ≤ err n := by
      have h := abs_add_le ((roundAt n (x n) : ℝ) / (2 : ℝ)^n - (x n).val)
        (-((roundAt n (y n) : ℝ) / (2 : ℝ)^n - (y n).val))
      rw [← sub_eq_add_neg, abs_neg] at h
      exact h.trans (by dsimp [err]; linarith)
    have hEq : a n = |(roundAt n (x n) : ℝ) / (2 : ℝ)^n -
        roundAt n (y n) / (2 : ℝ)^n| := by
      rw [hdiff, abs_div, abs_of_pos C]
    rw [hEq]
    have ha : (roundAt n (x n) : ℝ) / (2 : ℝ)^n - roundAt n (y n) / (2 : ℝ)^n =
        ((x n).val - (y n).val) + g := by dsimp [g]; ring
    rw [ha]
    have hreverse : |(x n).val - (y n).val| ≤
        |(x n).val - (y n).val + g| + |g| := by
      simpa only [add_neg_cancel_right, abs_neg] using
        abs_add_le ((x n).val - (y n).val + g) (-g)
    exact ⟨(abs_add_le _ _).trans (add_le_add_right hgap _),
      hreverse.trans (add_le_add_right hgap _)⟩
  have hB (n : ℕ) : b n ≤ a n ∧ a n / 2 ≤ b n := by
    obtain ⟨h₁,h₂⟩ := blockWeights x y n
    exact ⟨h₂, by simpa only [a, div_div, mul_comm] using h₁⟩
  constructor
  · intro hd
    exact Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun j _ => diffWeight_nonneg x y ⟨n,j⟩))
      (fun n => (hB n).1.trans (hA n).1) (hd.add hErr)
  · intro hb
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      ((hb.mul_left (2 : ℝ)).add hErr)
    have h := (hB n).2
    linarith [(hA n).2]

end HypersmoothCounterexamples.Comparisons
