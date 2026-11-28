import HypersmoothProof.Foundations
import HypersmoothProof.PlanarFusion
import HypersmoothProof.PlanarParity

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples

/-- The common-future relation on increasing antidiagonal arrays is not hypersmooth. -/
theorem not_hypersmooth_increasingRelation : ¬ Hypersmooth IncreasingRelation := by
  classical
  rintro ⟨F, hF, hmono, hunion⟩
  choose q hq hclass using hF
  obtain ⟨M, _, hM, hqc⟩ :=
    exists_continuousOn_ramseyCone q hq univ infinite_univ
  have hsub (n : ℕ) (x y : RamseyCone M) (h : q n x.val = q n y.val) :
      IncreasingRelation x.val y.val := (hunion x.val y.val).mpr
    ⟨n, (hclass n x.val y.val).mpr h⟩
  have hExhaust (x y : RamseyCone M) (h : IncreasingRelation x.val y.val) :
      ∃ N, ∀ k ≥ N, q k x.val = q k y.val := by
    obtain ⟨N,hN⟩ := (hunion x.val y.val).mp h
    refine ⟨N, fun k hk => (hclass k x.val y.val).mp ?_⟩
    have hinc : Monotone (fun n => F n x.val y.val) :=
      monotone_nat_of_le_succ (fun n => hmono n x.val y.val)
    exact hinc hk hN
  obtain ⟨h, hh, hparity⟩ := exists_eventual_displacement_bits
    (isClosed_ramseyCone M) (fun n x => q n x.val) hqc hsub hExhaust
  have hEven : EvenTailAgreement h := by
    intro x y hh
    obtain ⟨n,hn⟩ := hh
    obtain ⟨N,hN⟩ := hparity x y (n,0) (n,0) (increasing_equal_translation_of_tail hn)
    exact ⟨N, fun k hk => (hN k hk).mpr rfl⟩
  obtain ⟨x,y,hOverlap,hAgree⟩ := planar_fusion hM h hh hEven
  obtain ⟨N,hN⟩ := hparity x y (0,1) (1,0) (increasing_overlap_translation hOverlap)
  obtain ⟨k,hk,heq⟩ := hAgree N
  have hcontr := (hN k hk).mp heq
  simp at hcontr

end HypersmoothCounterexamples
