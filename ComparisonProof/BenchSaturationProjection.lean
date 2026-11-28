import ComparisonProof.BenchObservationStrata

set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

/-- The projection to the free part of a period quotient has the saturated kernel. -/
theorem periodLattice_fst_kernel_saturation {d r : ℕ} {P : AddSubgroup (Fin d → ℤ)}
    (L : PeriodLatticeModel d r P) (z : Fin d → ℤ) :
    (L.map z).1 = 0 ↔ z ∈ periodRationalSaturation P := by
  constructor
  · intro hf
    letI : Fintype L.Torsion := Fintype.ofFinite _
    let N := Fintype.card L.Torsion
    have hn : 0 < N := Fintype.card_pos
    have h : N • z ∈ P := by
      apply (L.mem_ker _).mp
      rw [map_nsmul]
      apply Prod.ext
      · change N • (L.map z).1 = 0
        rw [hf, nsmul_zero]
      · exact card_nsmul_eq_zero
    exact (periodRationalSpan_mem_iff P).mpr ⟨N, hn, h⟩
  · intro h
    obtain ⟨n,hn,hP⟩ := (periodRationalSpan_mem_iff P).mp
      (show rationalSite z ∈ periodRationalSpan P from h)
    have hz := (L.mem_ker _).mpr hP
    rw [map_nsmul] at hz
    have first := congrArg Prod.fst hz
    change n • (L.map z).1 = 0 at first
    funext i
    have hzero := congrFun first i
    change (n : ℤ) * (L.map z).1 i = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hn.ne')

theorem exists_periodSaturationSection {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    let r := periodQuotientRank d P
    ∃ (q : (Fin d → ℤ) →+ (Fin r → ℤ)) (s : (Fin r → ℤ) →+ (Fin d → ℤ)),
      (∀ z, q z = 0 ↔ z ∈ periodRationalSaturation P) ∧
      Function.RightInverse s q := by
  classical
  let r := periodQuotientRank d P
  obtain ⟨L⟩ := exists_periodLatticeModel d P
  let q : (Fin d → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨v,hv⟩ := L.surjective (z,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  choose b hb using fun j : Fin r => hq (Pi.single j 1)
  let s : (Fin r → ℤ) →+ (Fin d → ℤ) :=
    { toFun := fun v => ∑ j, v j • b j
      map_zero' := by simp
      map_add' := by intro x y; simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  refine ⟨q, s, periodLattice_fst_kernel_saturation L, ?_⟩
  intro x
  change q (∑ j, x j • b j) = x
  rw [map_sum]
  simp only [map_zsmul, hb]
  have he (j : Fin r) : x j • (Pi.single j (1 : ℤ) : Fin r → ℤ) = Pi.single j (x j) := by
    funext i
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  simp only [he]
  exact Finset.univ_sum_single x

theorem exists_periodSaturationProjection {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    ∃ proj : (Fin d → ℤ) →+ (Fin d → ℤ),
      (∀ z, proj z = 0 ↔ z ∈ periodRationalSaturation P) ∧
      ∀ z, z - proj z ∈ periodRationalSaturation P := by
  obtain ⟨q,s,hKer,hSection⟩ := exists_periodSaturationSection P
  refine ⟨s.comp q, ?_, ?_⟩
  · intro z
    have hInj := hSection.injective
    change s (q z) = 0 ↔ z ∈ periodRationalSaturation P
    rw [← s.map_zero, hInj.eq_iff]
    exact hKer z
  · intro z
    apply (hKer _).mp
    change q (z - s (q z)) = 0
    rw [map_sub, hSection _, sub_self]

end HypersmoothCounterexamples.Comparisons
