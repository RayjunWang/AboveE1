import ComparisonProof.PeriodsExpansion
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def integralNormalMap {d : ℕ} (L : Fin d → ℤ) : (Fin d → ℤ) →ₗ[ℤ] ℤ where
  toFun := NormalValue L
  map_add' := normalValue_add L
  map_smul' k x := normalValue_mul L x k

theorem integralNormalMap_single {d : ℕ} (L : Fin d → ℤ) (i : Fin d) :
    integralNormalMap L (Pi.single i 1) = L i := by
  classical
  change ∑ j, L j * (Pi.single i (1 : ℤ) : Fin d → ℤ) j = L i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem integralNormal_ker_finrank {d : ℕ} {L : Fin d → ℤ} (hL : TwoSidedNormal L) :
    Module.finrank ℤ (integralNormalMap L).ker = d - 1 := by
  let f := integralNormalMap L
  letI : Module.Finite ℤ (Fin d → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin d))
  letI : Module.Finite ℤ f.ker := Module.Finite.of_fg (IsNoetherian.noetherian f.ker)
  letI : Module.Finite ℤ f.range := Module.Finite.of_surjective f.rangeRestrict (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  have hnontr : f.range ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hL.1
    intro h
    have hmem : f (Pi.single i 1) ∈ f.range := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    rw [show f (Pi.single i 1) = L i from integralNormalMap_single L i] at hmem
    omega
  letI : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr hnontr
  have hrPos : 0 < Module.finrank ℤ f.range := Module.finrank_pos
  have hrLe : Module.finrank ℤ f.range ≤ 1 := by
    rw [← Module.finrank_self ℤ]
    exact LinearMap.finrank_le_finrank_of_injective (f := f.range.subtype) Subtype.val_injective
  have eq := congrArg Cardinal.toNat f.rank_range_add_rank_ker
  rw [Cardinal.toNat_add (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)] at eq
  change Module.finrank ℤ f.range + Module.finrank ℤ f.ker =
    Module.finrank ℤ (Fin d → ℤ) at eq
  rw [Module.finrank_fin_fun] at eq
  change Module.finrank ℤ f.ker = d - 1
  omega

theorem additiveMap_integralSite_sum {r : ℕ} {G : Type*} [AddCommMonoid G]
    (e : (Fin r → ℤ) →+ G) (q : Quadrant r) :
    e (integralSite q) = ∑ j, q j • e (Pi.single j 1) := by
  classical
  have he : integralSite q = ∑ j : Fin r, q j • Pi.single j (1 : ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single (integralSite q)]
    congr 1
    funext j v
    by_cases hv : v = j
    · subst v
      simp [integralSite]
    · simp [hv]
  conv_lhs => rw [he]
  rw [map_sum]
  simp only [map_nsmul]

/-- The positive orthant in the kernel of a mixed-sign form contains a full integral basis. -/
theorem exists_positive_hyperplane_basis {d : ℕ} {L : Fin d → ℤ} (hL : TwoSidedNormal L) :
    ∃ e : (Fin (d - 1) → ℤ) ≃+ (integralNormalMap L).ker,
      ∀ j i, 0 < (e (Pi.single j 1)).val i := by
  classical
  let K := (integralNormalMap L).ker
  obtain ⟨r, b⟩ := K.basisOfPid (Pi.basisFun ℤ (Fin d))
  have hr : r = d - 1 := by
    have h := Module.finrank_eq_card_basis b
    change Module.finrank ℤ (integralNormalMap L).ker = Fintype.card (Fin r) at h
    rw [integralNormal_ker_finrank hL, Fintype.card_fin] at h
    exact h.symm
  subst r
  let b₀ : (Fin (d - 1) → ℤ) ≃+ K := b.equivFun.symm.toAddEquiv
  obtain ⟨p, hp, hpKer⟩ := twoSidedNormal_positive_ray hL
  let w : K := ⟨integralSite p, hpKer⟩
  have hw : b₀.symm w ≠ 0 := by
    intro h
    have hwzero : w = 0 := b₀.symm.injective (h.trans b₀.symm.map_zero.symm)
    obtain ⟨i, _⟩ := hL.1
    have hi := congrArg (fun z : K => z.val i) hwzero
    change (p i : ℤ) = 0 at hi
    have := hp i
    omega
  obtain ⟨e, j₀, k, hk, he⟩ := exists_lattice_basis_axis (b₀.symm w) hw
  let e₀ := e.trans b₀
  have hew : w = k • e₀ (Pi.single j₀ 1) := by
    have h := congrArg b₀ he
    simpa only [AddEquiv.apply_symm_apply, map_nsmul, e₀, AddEquiv.trans_apply] using h
  have hpos (i : Fin d) : 0 < (e₀ (Pi.single j₀ 1)).val i := by
    have h := congrArg (fun z : K => z.val i) hew
    change (p i : ℤ) = (k : ℤ) * (e₀ (Pi.single j₀ 1)).val i at h
    have hpi : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast hp i
    have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    by_contra! hi
    have := mul_nonpos_of_nonneg_of_nonpos hk'.le hi
    omega
  let sizes (ji : Fin (d - 1) × Fin d) : ℕ := ((e₀ (Pi.single ji.1 1)).val ji.2).natAbs
  let C := Finset.univ.sup sizes + 1
  let f := (latticeShearEquiv j₀ C).trans e₀
  refine ⟨f, ?_⟩
  intro j i
  by_cases h : j = j₀
  · subst j
    simpa only [f, AddEquiv.trans_apply, latticeShearEquiv_single_same] using hpos i
  · change 0 < (e₀ (latticeShearEquiv j₀ C (Pi.single j 1))).val i
    rw [latticeShearEquiv_single_other _ _ _ h, map_add, map_zsmul]
    change 0 < (e₀ (Pi.single j 1)).val i + (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i
    have hsize : sizes (j, i) ≤ (Finset.univ : Finset (Fin (d - 1) × Fin d)).sup sizes :=
      Finset.le_sup (f := sizes) (Finset.mem_univ (j, i))
    have ha : ((e₀ (Pi.single j 1)).val i).natAbs < C := Nat.lt_succ_of_le hsize
    have hterm : (C : ℤ) ≤ (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i := by
      have hi := hpos i
      calc
        (C : ℤ) = (C : ℤ) * 1 := (mul_one _).symm
        _ ≤ (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega

end HypersmoothCounterexamples.Comparisons
