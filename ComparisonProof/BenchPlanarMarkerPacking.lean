import ComparisonProof.BenchPlanarMarkers

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private def packingCoord (r : ℕ) (a u : ℤ) : ℕ :=
  (u - a + (2*r : ℕ)).toNat / (r+1)

private theorem packingCode_lt (r : ℕ) {a u : ℤ}
    (h : |a-u| ≤ ((2*r : ℕ) : ℤ)) : packingCoord r a u < 5 := by
  have hh := abs_le.mp h
  have hBounds : (u - a + (2*r : ℕ)).toNat ≤ 4*r := by
    push_cast
    omega
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
  omega

private theorem packingCoord_eq {r : ℕ} {a u v : ℤ}
    (hu : |a-u| ≤ ((2*r : ℕ) : ℤ)) (hv : |a-v| ≤ ((2*r : ℕ) : ℤ))
    (hEq : packingCoord r a u = packingCoord r a v) : |u-v| ≤ (r : ℤ) := by
  let i := (u - a + (2*r : ℕ)).toNat
  let j := (v - a + (2*r : ℕ)).toNat
  change i / (r + 1) = j / (r + 1) at hEq
  have hi : i % (r+1) + (r+1) * (i / (r+1)) = i := Nat.mod_add_div _ _
  have hj : j % (r+1) + (r+1) * (i / (r+1)) = j := by rw [hEq]; exact Nat.mod_add_div _ _
  have hi' : i % (r+1) ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hj' : j % (r+1) ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hI : (i : ℤ) = u - a + (2*r : ℕ) :=
    Int.toNat_of_nonneg (by obtain ⟨lo,hi⟩ := abs_le.mp hu; push_cast; omega)
  have hJ : (j : ℤ) = v - a + (2*r : ℕ) :=
    Int.toNat_of_nonneg (by obtain ⟨lo,hi⟩ := abs_le.mp hv; push_cast; omega)
  rw [abs_le]
  constructor <;> omega

/-- Among 26 square-lattice points within distance `2r` of one center,
two are at distance at most `r`. -/
theorem bench_pack_rect (r : ℕ) (p : PlaneLattice) (u : Fin 26 → PlaneLattice)
    (hNear : ∀ j, rectDist p (u j) ≤ 2*r) :
    ∃ i j, i ≠ j ∧ rectDist (u i) (u j) ≤ r := by
  classical
  let code (j : Fin 26) (i : Fin 2) : Fin 5 :=
    ⟨packingCoord r (p i) (u j i), packingCode_lt r (rectDist_le.mp (hNear j) i)⟩
  have hNonInj : ¬ Injective code := by
    intro h
    have hcard := Fintype.card_le_of_injective code h
    norm_num [Fintype.card_fun] at hcard
  unfold Injective at hNonInj
  push Not at hNonInj
  obtain ⟨i,j,heq,hne⟩ := hNonInj
  refine ⟨i,j,hne,rectDist_le.mpr (fun k => ?_)⟩
  exact packingCoord_eq (rectDist_le.mp (hNear i) k) (rectDist_le.mp (hNear j) k)
    (congrArg Fin.val (congrFun heq k))

end HypersmoothCounterexamples.Comparisons
