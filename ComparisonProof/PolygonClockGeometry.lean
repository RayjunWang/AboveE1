import ComparisonProof.PolygonClock

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def polygonScale (r : ℕ) : ℤ := 2 * (r + 2 : ℕ)

def polygonWeight {r : ℕ} (a : Fin (r + 1)) (i : Fin (r + 2)) : ℤ :=
  ((i.val : ℤ) - a.val) * ((i.val : ℤ) - a.val - 1)

def polygonIndicator {d : ℕ} (j i : Fin d) : ℤ :=
  if i = j then 1 else 0

def polygonCoefficient {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (i : Fin (r + 2)) : ℤ :=
  polygonScale r * polygonWeight a i + polygonIndicator j.succ.succ i -
    ((a.val : ℤ) + 1 - i.val) * polygonIndicator j.succ.succ a.castSucc -
    ((i.val : ℤ) - a.val) * polygonIndicator j.succ.succ a.succ

theorem polygonCoefficient_left {r : ℕ} (a : Fin (r + 1)) (j : Fin r) :
    polygonCoefficient a j a.castSucc = 0 := by
  unfold polygonCoefficient polygonWeight
  simp

theorem polygonCoefficient_right {r : ℕ} (a : Fin (r + 1)) (j : Fin r) :
    polygonCoefficient a j a.succ = 0 := by
  unfold polygonCoefficient polygonWeight
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem polygonCoefficient_positive {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (i : Fin (r + 2)) (hiL : i ≠ a.castSucc) (hiR : i ≠ a.succ) :
    0 < polygonCoefficient a j i := by
  have hL : i.val ≠ a.val := fun eq => hiL (Fin.ext eq)
  have hR : i.val ≠ a.val + 1 := fun eq => hiR (Fin.ext eq)
  have hW : 0 < polygonWeight a i := by
    unfold polygonWeight
    by_cases h : i.val < a.val
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)
  have hS : 0 < polygonScale r := by unfold polygonScale; positivity
  have hsized := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ polygonWeight a i by omega) hS.le
  have hIndicator (k : Fin (r + 2)) : 0 ≤ polygonIndicator j.succ.succ k := by
    unfold polygonIndicator
    split <;> omega
  have hLeft : ((a.val : ℤ) + 1 - i.val) * polygonIndicator j.succ.succ a.castSucc ≤ (r : ℤ) + 1 := by
    unfold polygonIndicator
    split <;> simp only [mul_one, mul_zero] <;> omega
  have hRight : ((i.val : ℤ) - a.val) * polygonIndicator j.succ.succ a.succ ≤ (r : ℤ) + 1 := by
    unfold polygonIndicator
    split <;> simp only [mul_one, mul_zero] <;> omega
  unfold polygonCoefficient
  have hi0 := hIndicator i
  rw [mul_one] at hsized
  have hScale : polygonScale r = 2 * ((r : ℤ) + 2) := by simp [polygonScale]
  have hScaleBound : 2 * ((r : ℤ) + 2) ≤ polygonScale r * polygonWeight a i := by rw [← hScale]; exact hsized
  omega

theorem polygonCoefficient_nonneg {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (i : Fin (r + 2)) :
    0 ≤ polygonCoefficient a j i := by
  by_cases h : i = a.castSucc
  · rw [h, polygonCoefficient_left]
  · by_cases h' : i = a.succ
    · rw [h', polygonCoefficient_right]
    · exact (polygonCoefficient_positive a j i h h').le

def polygonMoment {d : ℕ} (k : ℕ) (x : SiteLattice d) : ℤ :=
  ∑ i, (i.val : ℤ) ^ k * x i

theorem polygonMoment_zero {d : ℕ} (k : ℕ) : polygonMoment k (0 : SiteLattice d) = 0 := by
  simp [polygonMoment]

theorem polygonMoment_add {d : ℕ} (k : ℕ) (x y : SiteLattice d) :
    polygonMoment k (x + y) = polygonMoment k x + polygonMoment k y := by
  simp [polygonMoment, mul_add, Finset.sum_add_distrib]

theorem polygonMoment_zsmul {d : ℕ} (k : ℕ) (c : ℤ) (x : SiteLattice d) :
    polygonMoment k (c • x) = c * polygonMoment k x := by
  unfold polygonMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (i.val : ℤ) ^ k * (c * x i) = c * ((i.val : ℤ) ^ k * x i)
  ring

def polygonExtend {r : ℕ} (x : SiteLattice r) : SiteLattice (r + 2) :=
  let a := ∑ j : Fin r, ((j.val : ℤ) + 2) * x j
  let b := ∑ j : Fin r, x j
  Fin.cases (a - b) (Fin.cases (-a) x)

theorem polygonExtend_zero {r : ℕ} : polygonExtend (0 : SiteLattice r) = 0 := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · change (∑ j : Fin r, ((j.val : ℤ) + 2) * (0 : ℤ)) - (∑ _j : Fin r, (0 : ℤ)) = 0
    simp
  · change -(∑ j : Fin r, ((j.val : ℤ) + 2) * (0 : ℤ)) = 0
    simp
  · rfl

theorem polygonExtend_add {r : ℕ} (x y : SiteLattice r) :
    polygonExtend (x + y) = polygonExtend x + polygonExtend y := by
  have h₁ : (∑ j : Fin r, ((j.val : ℤ) + 2) * (x + y) j) =
      (∑ j : Fin r, ((j.val : ℤ) + 2) * x j) + (∑ j : Fin r, ((j.val : ℤ) + 2) * y j) := by
    simp [mul_add, Finset.sum_add_distrib]
  have h₀ : (∑ j : Fin r, (x + y) j) = (∑ j : Fin r, x j) + (∑ j : Fin r, y j) := by
    simp [Finset.sum_add_distrib]
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · simp only [polygonExtend, Fin.cases_zero, Pi.add_apply] at ⊢
    simp only [Pi.add_apply] at h₁ h₀
    rw [h₁, h₀]
    ring
  · change -(∑ j : Fin r, ((j.val : ℤ) + 2) * (x + y) j) =
      -(∑ j : Fin r, ((j.val : ℤ) + 2) * x j) + -(∑ j : Fin r, ((j.val : ℤ) + 2) * y j)
    rw [h₁]
    ring
  · rfl
theorem polygonMoment_extend_zero {r : ℕ} (x : SiteLattice r) :
    polygonMoment 0 (polygonExtend x) = 0 := by
  simp only [polygonMoment, pow_zero, one_mul, Fin.sum_univ_succ, polygonExtend,
    Fin.cases_zero, Fin.cases_succ]
  ring

theorem polygonMoment_extend_one {r : ℕ} (x : SiteLattice r) :
    polygonMoment 1 (polygonExtend x) = 0 := by
  unfold polygonMoment
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [pow_one, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ,
    Nat.cast_add, Nat.cast_one, one_mul, polygonExtend, Fin.cases_succ, Fin.cases_zero]
  have h : (∑ i : Fin r, ((i.val : ℤ) + 1 + 1) * x i) =
      ∑ i : Fin r, ((i.val : ℤ) + 2) * x i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

theorem polygonMoment_extend_two {r : ℕ} (x : SiteLattice r) :
    polygonMoment 2 (polygonExtend x) =
      ∑ i : Fin r, (((i.val : ℤ) + 2) * ((i.val : ℤ) + 1)) * x i := by
  unfold polygonMoment
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one, one_pow, one_mul,
    polygonExtend, Fin.cases_succ, Fin.cases_zero]
  rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polygonIndicator_sum {d : ℕ} (k : Fin d) (x : SiteLattice d) :
    ∑ i, polygonIndicator k i * x i = x k := by
  simp [polygonIndicator, ite_mul]

def polygonForm {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (x : SiteLattice (r + 2)) : ℤ :=
  NormalValue (polygonCoefficient a j) x

theorem polygonForm_on_moments {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x : SiteLattice (r + 2)) (h0 : polygonMoment 0 x = 0) (h1 : polygonMoment 1 x = 0) :
    polygonForm a j x = polygonScale r * polygonMoment 2 x + x j.succ.succ := by
  have h0' : ∑ i, x i = 0 := by simpa [polygonMoment] using h0
  have h1' : ∑ i, (i.val : ℤ) * x i = 0 := by simpa [polygonMoment] using h1
  have hcoeff (i : Fin (r + 2)) :
      polygonCoefficient a j i * x i =
        polygonScale r * ((i.val : ℤ)^2 * x i) + polygonIndicator j.succ.succ i * x i
        + (polygonScale r * ((a.val : ℤ)^2 + a.val)
          - ((a.val : ℤ) + 1) * polygonIndicator j.succ.succ a.castSucc
          + (a.val : ℤ) * polygonIndicator j.succ.succ a.succ) * x i
        + (-polygonScale r * (2 * (a.val : ℤ) + 1)
          + polygonIndicator j.succ.succ a.castSucc
          - polygonIndicator j.succ.succ a.succ) * ((i.val : ℤ) * x i) := by
    unfold polygonCoefficient polygonWeight
    ring
  unfold polygonForm NormalValue
  simp only [hcoeff, Finset.sum_add_distrib, ← Finset.mul_sum, polygonIndicator_sum,
    h0', h1', mul_zero, add_zero, polygonMoment]

end HypersmoothCounterexamples.Comparisons
