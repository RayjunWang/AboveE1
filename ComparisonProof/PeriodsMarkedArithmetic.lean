import ComparisonProof.PeriodsMarkedFinite

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def normalDrop {d : ℕ} (i : Fin (d + 1)) :
    (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun v t := v (i.succAbove t)
  map_zero' := rfl
  map_add' _ _ := rfl

def normalReplace {d : ℕ} (i j : Fin (d + 1)) (L : Fin (d + 1) → ℤ) :
    (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun v t := if i.succAbove t = j then NormalValue L v else v (i.succAbove t)
  map_zero' := by
    funext t
    simp [NormalValue]
  map_add' a b := by
    funext t
    change (if i.succAbove t = j then NormalValue L (a + b) else (a + b) (i.succAbove t)) = _
    by_cases h : i.succAbove t = j
    · simp [h, normalValue_add, Pi.add_apply]
    · simp [h, Pi.add_apply]

theorem siteNormal_le_coordinate {d : ℕ} (L : Fin d → ℤ) (u : Quadrant d) (i : Fin d)
    (h : ∀ j, j ≠ i → L j ≤ 0) :
    siteNormal L u ≤ L i * (u i : ℤ) := by
  classical
  unfold siteNormal NormalValue
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have H : ∑ j ∈ Finset.univ.erase i, L j * integralSite u j ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (h j (Finset.mem_erase.mp hj).1) (show (0 : ℤ) ≤ (u j : ℤ) from Int.natCast_nonneg _)
  change _ + L i * (u i : ℤ) ≤ _
  linarith

theorem siteNormal_neg {d : ℕ} (L : Fin d → ℤ) (u : Quadrant d) :
    siteNormal (-L) u = -siteNormal L u := by
  unfold siteNormal NormalValue
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem siteNormal_add_forms {d : ℕ} (L K : Fin d → ℤ) (u : Quadrant d) :
    siteNormal (L + K) u = siteNormal L u + siteNormal K u := by
  unfold siteNormal NormalValue
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem siteNormal_mul_depth {c : ℤ} (hc : 0 < c) {n u : ℕ}
    (hm : ((c.toNat * n : ℕ) : ℤ) ≤ c * (u : ℤ)) : n ≤ u := by
  push_cast at hm
  rw [Int.toNat_of_nonneg hc.le] at hm
  exact_mod_cast (le_of_mul_le_mul_left hm hc)

def lowerNormal {d : ℕ} (L : Fin d → ℤ) (i j : Fin d) (p : Fin d) : ℤ :=
  if p = j then -L j else if p ≠ i ∧ 0 < L p then -L p else 0

theorem lowerNormal_le_coordinate {d : ℕ} (L : Fin d → ℤ) (i j : Fin d) (u : Quadrant d) :
    siteNormal (lowerNormal L i j) u ≤ (-L j) * (u j : ℤ) := by
  have h := siteNormal_le_coordinate (lowerNormal L i j) u j (fun k hk => by
    simp only [lowerNormal, if_neg hk]
    split <;> omega)
  simpa only [lowerNormal, if_pos rfl] using h

theorem lowerNormal_lt_coordinate {d : ℕ} (L : Fin d → ℤ) (i j : Fin d)
    (hij : i ≠ j) (u : Quadrant d) (hu : 0 < siteNormal L u) :
    siteNormal (lowerNormal L i j) u < L i * (u i : ℤ) := by
  have h := siteNormal_le_coordinate (lowerNormal L i j + L) u i (fun k hk => by
    change lowerNormal L i j k + L k ≤ 0
    by_cases e : k = j
    · subst k
      simp [lowerNormal]
    · simp only [lowerNormal, if_neg e, hk, true_and]
      split <;> omega)
  rw [siteNormal_add_forms] at h
  change _ ≤ (lowerNormal L i j i + L i) * (u i : ℤ) at h
  simp only [lowerNormal, if_neg hij, ne_eq, not_true_eq_false, false_and, if_false,
    zero_add] at h
  omega

theorem positiveNormal_single_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (i j : Fin (d + 1)) (hi : 0 < L i) (hj : L j < 0)
    (hOne : ∀ k, k ≠ i → L k ≤ 0) (hCof : ∀ x : S, IsCofinal (M x.val))
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  have hji : j ≠ i := fun e => by rw [e] at hj; omega
  apply markedSelection_reduces hT S M hM hAgree (normalDrop i)
  · intro x q
    obtain ⟨K, hK⟩ := exists_diagonal_bound q
    obtain ⟨u, hu, hm⟩ := hCof x K
    exact ⟨u, hm, fun t => by
      change (q t : ℤ) ≤ (u (i.succAbove t) : ℤ)
      exact_mod_cast (hK t).trans (hu (i.succAbove t))⟩
  · intro x n
    let m := max n ((L i).toNat * n)
    refine ⟨m, fun u hm hbound k => ?_⟩
    by_cases hki : k = i
    · subst k
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hji
      have hJ := hbound t
      change (m : ℤ) ≤ (u (i.succAbove t) : ℤ) at hJ
      rw [ht] at hJ
      have hProd : (u j : ℤ) ≤ (-L j) * (u j : ℤ) := by
        conv_lhs => rw [← one_mul (u j : ℤ)]
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hRest : ∑ p ∈ Finset.univ.erase i, L p * (u p : ℤ) ≤ L j * (u j : ℤ) := by
        classical
        rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        have hsum : ∑ p ∈ (Finset.univ.erase i).erase j, L p * (u p : ℤ) ≤ 0 :=
          Finset.sum_nonpos fun p hp => mul_nonpos_of_nonpos_of_nonneg
            (hOne p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1) (by positivity)
        linarith
      have hpos := hPos x u hm
      change 0 < ∑ p, L p * (u p : ℤ) at hpos
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hpos
      have hI : (-L j) * (u j : ℤ) < L i * (u i : ℤ) := by
        simp only [neg_mul]
        omega
      apply siteNormal_mul_depth hi
      have hlow : (((L i).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
        exact_mod_cast (le_max_right n ((L i).toNat * n))
      omega
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hki
      have hK := hbound t
      change (m : ℤ) ≤ (u (i.succAbove t) : ℤ) at hK
      rw [ht] at hK
      have hmn : n ≤ m := le_max_left _ _
      omega

theorem positiveNormal_unbounded_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (i j : Fin (d + 1)) (hi : 0 < L i) (hj : L j < 0)
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u)
    (hUnbounded : ∀ (x : S) n, MarksAbove M (lowerNormal L i j) x.val n) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  have hij : i ≠ j := fun e => by rw [e] at hi; omega
  have hji := Ne.symm hij
  apply markedSelection_reduces hT S M hM hAgree (normalReplace i j (lowerNormal L i j))
  · intro x q
    obtain ⟨B, hB⟩ := exists_diagonal_bound q
    obtain ⟨u, hu, hm, hn⟩ := hUnbounded x (B : ℤ) B
    refine ⟨u, hm, fun t => ?_⟩
    change (q t : ℤ) ≤
      (if i.succAbove t = j then siteNormal (lowerNormal L i j) u else (u (i.succAbove t) : ℤ))
    have hcast : (q t : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB t
    split
    · exact hcast.trans hn
    · exact hcast.trans (by exact_mod_cast hu (i.succAbove t))
  · intro x n
    let m := max n (max ((L i).toNat * n) ((-L j).toNat * n))
    refine ⟨m, fun u hm hb k => ?_⟩
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hji
    have hq (s : Fin d) :
        (m : ℤ) ≤ (if i.succAbove s = j then siteNormal (lowerNormal L i j) u
          else (u (i.succAbove s) : ℤ)) := hb s
    have hnormal : (m : ℤ) ≤ siteNormal (lowerNormal L i j) u := by
      simpa only [ht, if_pos rfl] using hq t
    by_cases hki : k = i
    · subst k
      apply siteNormal_mul_depth hi
      have hlow : (((L i).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right n _)
      exact hlow.trans (hnormal.trans (lowerNormal_lt_coordinate L i j hij u (hPos x u hm)).le)
    · by_cases hkj : k = j
      · subst k
        apply siteNormal_mul_depth (neg_pos.mpr hj)
        have hlow : (((-L j).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
          exact_mod_cast (le_max_right _ _).trans (le_max_right n _)
        exact hlow.trans (hnormal.trans (lowerNormal_le_coordinate L i j u))
      · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hki
        have hOrd : (m : ℤ) ≤ (u k : ℤ) := by simpa only [hs, if_neg hkj] using hq s
        have hmn : n ≤ m := le_max_left _ _
        omega

end HypersmoothCounterexamples.Comparisons
