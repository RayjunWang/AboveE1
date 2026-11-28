import ComparisonProof.PolygonResidual
import ComparisonProof.TwoTracks

set_option autoImplicit false
open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def frontNormal {d : ℕ} (L : Fin (d + 1) → ℤ) : Fin d → ℤ := fun i => L i.castSucc

theorem normalValue_joinSite {d : ℕ} (L : Fin (d + 1) → ℤ) (u : Quadrant d) (t : ℕ) :
    NormalValue L (natLattice (joinSite u t)) =
      NormalValue (frontNormal L) (natLattice u) + L (Fin.last d) * (t : ℤ) := by
  rw [NormalValue, Fin.sum_univ_castSucc, NormalValue]
  simp [frontNormal, natLattice, joinSite]

theorem frontNormal_twoSided {d : ℕ} {L : Fin (d + 1) → ℤ}
    (hL : TwoSidedNormal L) (h0 : L (Fin.last d) = 0) : TwoSidedNormal (frontNormal L) := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hL
  refine ⟨?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => omega
    | cast i => exact ⟨i, hi⟩
  · induction j using Fin.lastCases with
    | last => omega
    | cast j => exact ⟨j, hj⟩

theorem exists_tiltedNormal {d : ℕ} (hd : 2 ≤ d) {L : Fin (d + 1) → ℤ}
    (hL : TwoSidedNormal L) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hc : 0 < s * L (Fin.last d)) :
    ∃ G : Fin d → ℤ, (∀ i, 0 < G i) ∧
      TwoSidedNormal (fun i => (2 * s) * frontNormal L i + G i) := by
  classical
  have hneg : ∃ i, s * frontNormal L i < 0 := by
    obtain e | e := hs
    · obtain ⟨i, hi⟩ := hL.2
      induction i using Fin.lastCases with
      | last => simpa [e] using (not_lt_of_ge (le_of_lt hc) (by simpa [e] using hi) : False)
      | cast i => exact ⟨i, by simpa [frontNormal, e] using hi⟩
    · obtain ⟨i, hi⟩ := hL.1
      induction i using Fin.lastCases with
      | last => simp only [e, neg_mul, one_mul] at hc; omega
      | cast i => exact ⟨i, by simpa [frontNormal, e] using hi⟩
  obtain ⟨i, hi⟩ := hneg
  letI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hj⟩ := exists_ne i
  let G (k : Fin d) : ℤ := if k = j then |(2 * s) * frontNormal L k| + 1 else 1
  refine ⟨G, fun k => ?_, ⟨⟨j, ?_⟩, i, ?_⟩⟩
  · by_cases h : k = j
    · have hnonneg := abs_nonneg ((2 * s) * frontNormal L k)
      simp only [G, if_pos h]
      omega
    · simp [G, h]
  · have hle := neg_le_abs ((2 * s) * frontNormal L j)
    simp only [G, if_pos rfl]
    omega
  · have he : (2 * s) * frontNormal L i = 2 * (s * frontNormal L i) := by ring
    simp only [G, if_neg hj.symm, he]
    omega

theorem tiltedLevel_lifts {d : ℕ} (hd : 2 ≤ d) {x : Quadrant d → Bool}
    (hx : HasStrongResidualDisagreements x) (L : Fin (d + 1) → ℤ) (hL : TwoSidedNormal L)
    (v : Fin d → ℤ) (hv : v ≠ 0) :
    ∃ m : ℤ, IsCofinal (fun u : Quadrant (d + 1) =>
      NormalValue L (natLattice u) = m ∧ Disagrees x v (frontSite u)) := by
  classical
  let c := L (Fin.last d)
  by_cases hc : c = 0
  · obtain ⟨m, hm⟩ := hx (frontNormal L) (frontNormal_twoSided hL hc) v hv
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, hlevel, hdis⟩ := hm N
    refine ⟨joinSite u N, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp [joinSite]
      | cast i => simpa [joinSite] using hu i
    · rw [normalValue_joinSite, show L (Fin.last d) = 0 from hc, zero_mul, add_zero]
      exact hlevel
    · simpa only [frontSite_joinSite] using hdis
  let s : ℤ := if 0 < c then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split <;> simp
  have hsc : 0 < s * c := by
    dsimp [s]
    split <;> simp_all <;> omega
  let q := (2 * s) * c
  have hq : 0 < q := by dsimp [q]; rw [mul_assoc]; omega
  obtain ⟨G, hG, hmix⟩ := exists_tiltedNormal hd hL hs hsc
  let M : Fin d → ℤ := fun i => (2 * s) * frontNormal L i + G i
  obtain ⟨m, hm⟩ := hx M hmix v hv
  have grow (N : ℕ) (u : Quadrant d) (hu : ∀ i, N ≤ u i) :
      (N : ℤ) ≤ NormalValue G (natLattice u) := by
    let i : Fin d := ⟨0, by omega⟩
    have hi : (N : ℤ) ≤ (u i : ℤ) := by exact_mod_cast hu i
    have hmul : (u i : ℤ) ≤ G i * (u i : ℤ) := by nlinarith [hG i, Int.natCast_nonneg (u i)]
    exact hi.trans (hmul.trans (Finset.single_le_sum (fun j _ =>
      mul_nonneg (le_of_lt (hG j)) (Int.natCast_nonneg _)) (Finset.mem_univ i)))
  let good (b : Fin q.toNat) (u : Quadrant d) :=
    NormalValue M (natLattice u) = m ∧ Disagrees x v u ∧ NormalValue G (natLattice u) % q = b.val
  have hgood : IsCofinal (fun u => ∃ b, good b u) := by
    intro N
    obtain ⟨u, hu, hl, he⟩ := hm N
    let z := NormalValue G (natLattice u) % q
    have hz0 : 0 ≤ z := Int.emod_nonneg _ (ne_of_gt hq)
    have hzq : z < q := Int.emod_lt_of_pos _ hq
    let b : Fin q.toNat := ⟨z.toNat, by omega⟩
    exact ⟨u, hu, b, hl, he, (Int.toNat_of_nonneg hz0).symm⟩
  obtain ⟨b, hb⟩ := cofinal_finite_disjunction hgood
  let k : ℤ := (m - b.val) / (2 * s)
  refine ⟨k, fun N => ?_⟩
  obtain ⟨u, hu, hl, hdis, hr⟩ := hb (N * q.toNat)
  let z := NormalValue G (natLattice u)
  let t := (z / q).toNat
  have hz : (N : ℤ) * q ≤ z := by
    have h := grow (N * q.toNat) u hu
    simpa [Int.natCast_mul, Int.toNat_of_nonneg (le_of_lt hq)] using h
  have ht : N ≤ t := by
    have h := (Int.le_ediv_iff_mul_le hq).mpr hz
    omega
  have hu' (i : Fin d) : N ≤ u i :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (hu i)
  refine ⟨joinSite u t, ?_, ?_, by simpa only [frontSite_joinSite] using hdis⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [joinSite] using ht
    | cast i => simpa [joinSite] using hu' i
  · have hz0 : 0 ≤ z / q := Int.ediv_nonneg (by nlinarith [Int.natCast_nonneg N]) (le_of_lt hq)
    have htz : (t : ℤ) = z / q := Int.toNat_of_nonneg hz0
    have hdiv : q * (t : ℤ) + b.val = z := by
      rw [htz, ← hr]
      exact Int.ediv_add_emod z q
    have hsum : (2 * s) * NormalValue (frontNormal L) (natLattice u) + z = m := by
      rw [← hl]
      simp only [NormalValue, M, add_mul, Finset.sum_add_distrib, Finset.mul_sum, z]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [normalValue_joinSite]
    change NormalValue (frontNormal L) (natLattice u) + c * (t : ℤ) = k
    have e : (NormalValue (frontNormal L) (natLattice u) + c * (t : ℤ)) * (2 * s) = m - b.val := by
      calc
        _ = (2 * s) * NormalValue (frontNormal L) (natLattice u) + q * (t : ℤ) := by dsimp [q]; ring
        _ = _ := by omega
    dsimp [k]
    rw [← e, Int.mul_ediv_cancel _ (by rcases hs with he | he <;> simp [he])]

end HypersmoothCounterexamples.Comparisons
