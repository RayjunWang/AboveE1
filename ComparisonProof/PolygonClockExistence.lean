import ComparisonProof.PolygonClockTime

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem polygonRay_escapes {r : ℕ} {p : Quadrant (r + 2)}
    (hp : p ≠ 0) (k : ℤ) (hk : k ≠ 0) :
    k • natLattice p ∉ (polygonEmbedding r).range := by
  intro h
  obtain ⟨v, hv⟩ := h
  have hpos : ∃ i, 0 < p i := by
    by_contra! h
    apply hp
    funext i
    exact Nat.le_zero.mp (h i)
  obtain ⟨i, hi⟩ := hpos
  have hsum : 0 < polygonMoment 0 (natLattice p) := by
    have h : (p i : ℤ) ≤ ∑ j, (p j : ℤ) :=
      Finset.single_le_sum (fun j _ => Int.natCast_nonneg (p j)) (Finset.mem_univ i)
    have hpos' : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast hi
    simpa only [polygonMoment, pow_zero, one_mul, natLattice] using hpos'.trans_le h
  have hz := polygonEmbedding_moment_zero v
  rw [hv, polygonMoment_zsmul] at hz
  exact (mul_ne_zero hk hsum.ne') hz

theorem axis_onAdjacentPair {r : ℕ} (a : Fin (r + 1)) (i : Fin (r + 2))
    (hi : i = a.castSucc ∨ i = a.succ) (n : ℕ) : onAdjacentPair a (axisSite i n) := by
  intro j hjL hjR
  have hji : j ≠ i := by
    rcases hi with hi | hi <;> intro e <;> subst i
    · exact hjL e
    · exact hjR e
  simp [axisSite, hji]

theorem exists_adjacentPair_contains {r : ℕ} (i : Fin (r + 2)) :
    ∃ a : Fin (r + 1), i = a.castSucc ∨ i = a.succ := by
  by_cases h : i.val = 0
  · exact ⟨0, Or.inl (Fin.ext h)⟩
  · let a : Fin (r + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    exact ⟨a, Or.inr (Fin.ext (show i.val = i.val - 1 + 1 by omega))⟩

theorem exists_adjacentPair_opposite {r : ℕ} {L : Fin (r + 2) → ℤ}
    (hL : TwoSidedNormal L) (hzero : ∀ i, L i ≠ 0) :
    ∃ a : Fin (r + 1), (0 < L a.castSucc ∧ L a.succ < 0) ∨
      (L a.castSucc < 0 ∧ 0 < L a.succ) := by
  by_contra h
  have hstep (a : Fin (r + 1)) : 0 < L a.castSucc ↔ 0 < L a.succ := by
    have hz₁ := hzero a.castSucc
    have hz₂ := hzero a.succ
    by_cases hl : 0 < L a.castSucc <;> by_cases hr : 0 < L a.succ
    · exact iff_of_true hl hr
    · exfalso
      exact h ⟨a, Or.inl ⟨hl, by omega⟩⟩
    · exfalso
      exact h ⟨a, Or.inr ⟨by omega, hr⟩⟩
    · exact iff_of_false hl hr
  have hAll (n : ℕ) (hn : n < r + 2) : 0 < L (⟨n, hn⟩ : Fin (r + 2)) ↔ 0 < L 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let a : Fin (r + 1) := ⟨n, by omega⟩
      exact (hstep a).symm.trans (ih (by omega))
  obtain ⟨i, hi⟩ := hL.1
  obtain ⟨j, hj⟩ := hL.2
  exact (not_lt_of_ge hj.le) ((hAll j.val j.isLt).mpr ((hAll i.val i.isLt).mp hi))

theorem normalValue_axisSite {d : ℕ} (L : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    NormalValue L (natLattice (axisSite i n)) = L i * (n : ℤ) := by
  classical
  unfold NormalValue
  rw [Finset.sum_eq_single i]
  · simp [axisSite, natLattice]
  · intro j _ hj
    simp [axisSite, natLattice, hj]
  · simp

theorem exists_polygon_level_ray {r : ℕ} {L : Fin (r + 2) → ℤ} (hL : TwoSidedNormal L) :
    ∃ (a : Fin (r + 1)) (p : Quadrant (r + 2)),
      onAdjacentPair a p ∧ NormalValue L (natLattice p) = 0 ∧ p ≠ 0 := by
  by_cases h : ∃ i, L i = 0
  · obtain ⟨i, hi⟩ := h
    obtain ⟨a, ha⟩ := exists_adjacentPair_contains i
    refine ⟨a, axisSite i 1, axis_onAdjacentPair a i ha 1, ?_, axisSite_ne_zero i one_ne_zero⟩
    rw [normalValue_axisSite, hi, zero_mul]
  have hzero : ∀ i, L i ≠ 0 := fun i hi => h ⟨i, hi⟩
  obtain ⟨a, ha⟩ := exists_adjacentPair_opposite hL hzero
  let l := a.castSucc
  let t := a.succ
  have hlt : l ≠ t := fun e => by
    have he := congrArg Fin.val e
    change a.val = a.val + 1 at he
    omega
  let p := axisSite l (L t).natAbs + axisSite t (L l).natAbs
  refine ⟨a, p, ?_, ?_, ?_⟩
  · intro i h₁ h₂
    simp [p, l, t, axisSite, h₁, h₂]
  · rw [show p = axisSite l (L t).natAbs + axisSite t (L l).natAbs from rfl,
      natLattice_add, normalValue_add, normalValue_axisSite, normalValue_axisSite]
    change (0 < L l ∧ L t < 0) ∨ (L l < 0 ∧ 0 < L t) at ha
    rcases ha with hl | hl
    · rw [Int.ofNat_natAbs_of_nonpos hl.2.le, Int.natAbs_of_nonneg hl.1.le]
      ring
    · rw [Int.natAbs_of_nonneg hl.2.le, Int.ofNat_natAbs_of_nonpos hl.1.le]
      ring
  · intro e
    have h0 := congrFun e l
    have hp : p l = (L t).natAbs := by simp [p, axisSite, hlt]
    change p l = 0 at h0
    exact hzero t (Int.natAbs_eq_zero.mp (hp.symm.trans h0))

theorem polygonAxisLiesOnFirst {r : ℕ} :
    onAdjacentPair (0 : Fin (r + 1)) (axisSite (0 : Fin (r + 2)) 1) :=
  axis_onAdjacentPair 0 0 (Or.inl rfl) 1

theorem polygonTime_axis_zero {r : ℕ} (n : ℕ) :
    polygonTime (n • axisSite (0 : Fin (r + 2)) 1) = 0 := by
  funext j
  have hm : polygonMin j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) = 0 := by
    apply le_antisymm _ (polygonMin_nonnegative _ _)
    have h := polygonMin_le j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) 0
    have hz : polygonForm 0 j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) = 0 := by
      rw [← zero_add (n • axisSite (0 : Fin (r + 2)) 1), polygonForm_ray,
        polygonForm_vanishes_of_onAdjacentPair _ _ polygonAxisLiesOnFirst, mul_zero, add_zero]
      unfold polygonForm NormalValue natLattice
      simp
    exact h.trans_eq hz
  change (polygonMin j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) / polygonDenom r).toNat = 0
  rw [hm, Int.zero_ediv]
  rfl

/-- Integral clocks from the adjacent faces of a finite parabola. -/
noncomputable def concretePolygonClock (r : ℕ) : PolygonClock r where
  embed := polygonEmbedding r
  embed_injective := polygonEmbedding_injective r
  time := polygonTime
  translate := polygonTime_translates
  grows := polygonTime_grows
  axis := 0
  axis_escape := polygonRay_escapes (axisSite_ne_zero 0 one_ne_zero)
  axis_stable := polygonTime_stable 0 _ polygonAxisLiesOnFirst
  axis_zero := polygonTime_axis_zero
  positive_escape L hL := by
    obtain ⟨p, hp, hpL⟩ := twoSidedNormal_positive_ray hL
    have hne : p ≠ 0 := fun e => by simpa only [e, Pi.zero_apply, lt_self_iff_false] using hp 0
    exact ⟨p, hp, hpL, polygonRay_escapes hne⟩
  level_stable L hL := by
    obtain ⟨a, p, hp, hL, hne⟩ := exists_polygon_level_ray hL
    exact ⟨p, hL, polygonRay_escapes hne, polygonTime_stable a p hp⟩

end HypersmoothCounterexamples.Comparisons
