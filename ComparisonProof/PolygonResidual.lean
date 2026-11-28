import ComparisonProof.PolygonCode
import ComparisonProof.MarkerResidual

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem normalValue_rayZero {D : ℕ} (L : Fin D → ℤ) {p : Quadrant D}
    (hp : NormalValue L (natLattice p) = 0) (n : ℕ) :
    NormalValue L (natLattice (n • p)) = 0 := by
  rw [natLattice_nsmul]
  change NormalValue L (fun i => n • natLattice p i) = 0
  simp only [nsmul_eq_mul, normalValue_mul, hp, mul_zero]

theorem polygonCode_strongResidual {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Function.Injective code)
    (hr : ∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j)
    (hm : ∀ g q, InfiniteRay q → ∀ t, t ≠ 0 → ∀ lower : ℕ,
      ∃ n ≥ lower, marker (g + n • q) ≠ marker (g + n • q + t))
    (x : FreeArray r Cantor) : HasStrongResidualDisagreements (polygonCode C read marker code x.val) := by
  intro L hL h hh
  obtain ⟨p, hp, hp0, hesc⟩ := C.positive_escape L hL
  let a := positivePart h
  let b := positivePart (-h)
  have diff : natLattice a - natLattice b = h := positivePart_sub_negativePart h
  refine ⟨0, fun N => ?_⟩
  by_cases pr : C.project a = C.project b
  · obtain ⟨v, hv⟩ := (C.project_eq_iff _ _).mp pr
    have hv' : C.embed v = h := hv.trans diff
    have hnz : v ≠ 0 := by
      rintro rfl
      exact hh (hv'.symm.trans C.embed.map_zero)
    obtain ⟨w, hw0, hwesc, hwstable⟩ := C.level_stable L hL
    let u := N • p
    obtain ⟨s, ns, hs⟩ := hwstable (u + a)
    obtain ⟨t, nt, ht⟩ := hwstable (u + b)
    let bound := max ns nt
    have hd (k : ℕ) : natLattice (u + a + k • w) - natLattice (u + b + k • w) = C.embed v := by
      rw [hv]
      simp only [natLattice_add]
      abel
    have hst : natLattice s - natLattice t = v := by
      have he := C.translate _ _ v (hd bound)
      rw [hs bound (le_max_left _ _), ht bound (le_max_right _ _)] at he
      exact he
    have hdiff : s ≠ t := fun eq => hnz (by simpa only [eq, sub_self] using hst.symm)
    have ne : code (forward s x.val) ≠ code (forward t x.val) := fun eq => hdiff (x.property (hc eq))
    obtain ⟨j, hj⟩ : ∃ j, code (forward s x.val) j ≠ code (forward t x.val) j := by
      by_contra! eq
      exact ne (funext eq)
    obtain ⟨k, hk, hread⟩ := hr (C.project (u + a)) (C.project w) (C.infiniteRay _ hwesc) j bound
    refine ⟨u + k • w, fun i => ?_, ?_, ?_⟩
    · have h := rayDepth hp (le_refl N) (0 : Quadrant (r + 2)) i
      have hu : N ≤ u i := by simpa only [zero_add] using h
      exact hu.trans (Nat.le_add_right _ _)
    · change NormalValue L (natLattice (u + k • w)) = 0
      rw [natLattice_add, normalValue_add, normalValue_rayZero L hp0, normalValue_rayZero L hw0, add_zero]
    · change polygonCode C read marker code x.val (u + k • w + a) ≠
        polygonCode C read marker code x.val (u + k • w + b)
      intro eq
      have he := congrArg Prod.snd eq
      rw [show u + k • w + a = u + a + k • w by abel,
        show u + k • w + b = u + b + k • w by abel] at he
      simp only [polygonCode, hs k ((le_max_left _ _).trans hk), ht k ((le_max_right _ _).trans hk),
        C.project_add, C.project_nsmul, ← pr] at he
      simp only [C.project_add] at hread
      exact hj (by rwa [hread] at he)
  · let δ := C.project b - C.project a
    have hδ : δ ≠ 0 := sub_ne_zero.mpr fun he => pr he.symm
    obtain ⟨n, hn, hmarker⟩ := hm (C.project a) (C.project p) (C.infiniteRay _ hesc) δ hδ N
    refine ⟨n • p, fun i => ?_, normalValue_rayZero L hp0 n, ?_⟩
    · simpa only [zero_add] using rayDepth hp hn (0 : Quadrant (r + 2)) i
    · change polygonCode C read marker code x.val (n • p + a) ≠
        polygonCode C read marker code x.val (n • p + b)
      intro eq
      have he := congrArg Prod.fst eq
      change marker (C.project (n • p + a)) = marker (C.project (n • p + b)) at he
      rw [C.project_add, C.project_add, C.project_nsmul] at he
      apply hmarker
      calc
        _ = marker (n • C.project p + C.project a) := by rw [add_comm]
        _ = marker (n • C.project p + C.project b) := he
        _ = _ := congrArg marker (by dsimp [δ]; abel)

end HypersmoothCounterexamples.Comparisons
