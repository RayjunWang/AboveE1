import ComparisonProof.PolygonClockEmbed

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def polygonTime {r : ℕ} (x : Quadrant (r + 2)) : Quadrant r :=
  fun j => (polygonMin j (natLattice x) / polygonDenom r).toNat

theorem polygonForm_nonnegative {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x : Quadrant (r + 2)) : 0 ≤ polygonForm a j (natLattice x) := by
  unfold polygonForm NormalValue
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (polygonCoefficient_nonneg a j i) (Int.natCast_nonneg (x i))

theorem polygonMin_nonnegative {r : ℕ} (j : Fin r) (x : Quadrant (r + 2)) :
    0 ≤ polygonMin j (natLattice x) :=
  le_polygonMin _ _ fun a => polygonForm_nonnegative a j x

theorem polygonTime_integral {r : ℕ} (x : Quadrant (r + 2)) (j : Fin r) :
    natLattice (polygonTime x) j = polygonMin j (natLattice x) / polygonDenom r :=
  Int.toNat_of_nonneg (Int.ediv_nonneg (polygonMin_nonnegative j x) (polygonDenom_positive r).le)

theorem polygonTime_translates {r : ℕ} (a b : Quadrant (r + 2)) (v : SiteLattice r)
    (h : natLattice a - natLattice b = polygonEmbedding r v) :
    natLattice (polygonTime a) - natLattice (polygonTime b) = v := by
  funext j
  rw [Pi.sub_apply, polygonTime_integral, polygonTime_integral, polygonMin_translation j _ _ v h,
    Int.add_mul_ediv_left _ _ (polygonDenom_positive r).ne']
  omega

theorem polygonTime_grows {r : ℕ} (m : ℕ) :
    ∃ n : ℕ, ∀ x : Quadrant (r + 2), (∀ i, n ≤ x i) → ∀ j, m ≤ polygonTime x j := by
  let n := ((m : ℤ) * polygonDenom r).toNat
  refine ⟨n, fun x hx j => ?_⟩
  have hcast : (n : ℤ) = (m : ℤ) * polygonDenom r :=
    Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg m) (polygonDenom_positive r).le)
  have hMin : (n : ℤ) ≤ polygonMin j (natLattice x) := by
    apply le_polygonMin
    intro a
    have hIndex : ∃ i : Fin (r + 2), i ≠ a.castSucc ∧ i ≠ a.succ := by
      have hr := j.isLt
      by_cases h : a.val = 0
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        all_goals
          intro e
          have ex := congrArg Fin.val e
          first | change 2 = a.val at ex | change 2 = a.val + 1 at ex
          omega
      · refine ⟨0, ?_, ?_⟩
        all_goals
          intro e
          have ex := congrArg Fin.val e
          first | change 0 = a.val at ex | change 0 = a.val + 1 at ex
          omega
    obtain ⟨i, hL, hR⟩ := hIndex
    have hCoeff := polygonCoefficient_positive a j i hL hR
    have h₁ : (n : ℤ) ≤ (x i : ℤ) := by exact_mod_cast hx i
    have h₂ : (x i : ℤ) ≤ polygonCoefficient a j i * (x i : ℤ) := by
      conv_lhs => rw [← one_mul (x i : ℤ)]
      exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have h₃ : polygonCoefficient a j i * (x i : ℤ) ≤ polygonForm a j (natLattice x) := by
      unfold polygonForm NormalValue
      exact Finset.single_le_sum
        (fun k _ => mul_nonneg (polygonCoefficient_nonneg a j k) (Int.natCast_nonneg (x k)))
        (Finset.mem_univ i)
    exact h₁.trans (h₂.trans h₃)
  rw [hcast] at hMin
  have hD := Int.le_ediv_of_mul_le (polygonDenom_positive r) hMin
  rw [← polygonTime_integral x j] at hD
  change (m : ℤ) ≤ (polygonTime x j : ℤ) at hD
  exact_mod_cast hD

theorem polygonForm_axis {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (i : Fin (r + 2)) (n : ℕ) :
    polygonForm a j (natLattice (axisSite i n)) = polygonCoefficient a j i * (n : ℤ) := by
  classical
  unfold polygonForm NormalValue
  rw [Finset.sum_eq_single i]
  · simp [axisSite, natLattice]
  · intro k _ hk
    simp [axisSite, natLattice, hk]
  · simp

def onAdjacentPair {r : ℕ} (a : Fin (r + 1)) (p : Quadrant (r + 2)) : Prop :=
  ∀ i, i ≠ a.castSucc → i ≠ a.succ → p i = 0

theorem polygonForm_vanishes_of_onAdjacentPair {r : ℕ}
    (a : Fin (r + 1)) (p : Quadrant (r + 2)) (h : onAdjacentPair a p) (j : Fin r) :
    polygonForm a j (natLattice p) = 0 := by
  unfold polygonForm NormalValue
  apply Finset.sum_eq_zero
  intro i _
  by_cases hl : i = a.castSucc
  · simp [hl, polygonCoefficient_left]
  · by_cases hr : i = a.succ
    · simp [hr, polygonCoefficient_right]
    · simp [natLattice, h i hl hr]

theorem polygonForm_ray {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x p : Quadrant (r + 2)) (n : ℕ) :
    polygonForm a j (natLattice (x + n • p)) =
      polygonForm a j (natLattice x) + (n : ℤ) * polygonForm a j (natLattice p) := by
  unfold polygonForm
  rw [natLattice_add, normalValue_add]
  congr 1
  have h : natLattice (n • p) = fun i => (n : ℤ) * natLattice p i := by
    funext i
    change ((n * p i : ℕ) : ℤ) = (n : ℤ) * (p i : ℤ)
    exact Nat.cast_mul n (p i)
  rw [h, normalValue_mul]

theorem polygonTime_stable {r : ℕ} (a : Fin (r + 1)) (p : Quadrant (r + 2))
    (hp : onAdjacentPair a p) (x : Quadrant (r + 2)) :
    ∃ (s : Quadrant r) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → polygonTime (x + n • p) = s := by
  let bounds (j : Fin r) : ℕ := (polygonForm a j (natLattice x)).toNat
  let n₀ := Finset.univ.sup bounds
  let minAt (j : Fin r) (n : ℕ) := polygonMin j (natLattice (x + n • p))
  have hmono (m n : ℕ) (hn : n₀ ≤ n) (j : Fin r) : minAt j m ≤ minAt j n := by
    have hfixed : ∀ k : ℕ, polygonForm a j (natLattice (x + k • p)) =
        polygonForm a j (natLattice x) := by
      intro k
      rw [polygonForm_ray, polygonForm_vanishes_of_onAdjacentPair a p hp, mul_zero, add_zero]
    apply le_polygonMin
    intro b
    by_cases h0 : polygonForm b j (natLattice p) = 0
    · have h := polygonMin_le j (natLattice (x + m • p)) b
      rw [polygonForm_ray, h0, mul_zero, add_zero] at h ⊢
      exact h
    · have hSlope : 1 ≤ polygonForm b j (natLattice p) := by
        have := polygonForm_nonnegative b j p
        omega
      have hBound : bounds j ≤ n₀ := Finset.le_sup (f := bounds) (Finset.mem_univ j)
      have hHeight : polygonForm a j (natLattice x) ≤ (n : ℤ) := by
        have hcast : (bounds j : ℤ) = polygonForm a j (natLattice x) :=
          Int.toNat_of_nonneg (polygonForm_nonnegative a j x)
        rw [← hcast]
        exact_mod_cast hBound.trans hn
      have hB := polygonMin_le j (natLattice (x + m • p)) a
      rw [hfixed] at hB
      rw [polygonForm_ray]
      have hProd : (n : ℤ) ≤ (n : ℤ) * polygonForm b j (natLattice p) := by
        conv_lhs => rw [← mul_one (n : ℤ)]
        exact mul_le_mul_of_nonneg_left hSlope (Int.natCast_nonneg n)
      have hBase := polygonForm_nonnegative b j x
      change minAt j m ≤ _
      change minAt j m ≤ _ at hB
      omega
  refine ⟨polygonTime (x + n₀ • p), n₀, fun n hn => ?_⟩
  funext j
  have eq : minAt j n = minAt j n₀ := le_antisymm (hmono n n₀ le_rfl j) (hmono n₀ n hn j)
  exact congrArg (fun z : ℤ => (z / polygonDenom r).toNat) eq

end HypersmoothCounterexamples.Comparisons
