import ComparisonProof.PeriodsLatticeBasis

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def integralSiteHom (d : ℕ) : Quadrant d →+ (Fin d → ℤ) where
  toFun := integralSite
  map_zero' := integralSite_zero
  map_add' := integralSite_add

def PeriodLatticeModel.site {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) × L.Torsion :=
  L.map.comp (integralSiteHom D)

def PeriodLatticeModel.proj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) :=
  (AddMonoidHom.fst _ _).comp L.site

theorem periodSite_eq_iff {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (a b : Quadrant D) :
    L.site a = L.site b ↔ cropDifference a b ∈ P := by
  rw [← sub_eq_zero, signedCrop_eq_sub, ← L.mem_ker, map_sub]
  rfl

theorem periodSite_difference_surj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (v : (Fin r → ℤ) × L.Torsion) :
    ∃ a b : Quadrant D, L.site a - L.site b = v := by
  obtain ⟨x, hx⟩ := L.surjective v
  refine ⟨periodPositivePart x, periodNegativePart x, ?_⟩
  change L.map (integralSite (periodPositivePart x)) -
    L.map (integralSite (periodNegativePart x)) = v
  rw [← map_sub, integralSite_positivePart_sub_negativePart, hx]

def periodBasisMap {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) : Quadrant r →+ (Fin r → ℤ) :=
  e.toAddMonoidHom.comp (integralSiteHom r)

theorem periodBasisMap_injective {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) :
    Function.Injective (periodBasisMap e) :=
  e.injective.comp (integralSite_injective r)

theorem integralSite_single {r : ℕ} (i : Fin r) :
    integralSite (Pi.single i (1 : ℕ)) = Pi.single i (1 : ℤ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [integralSite]
  · simp [integralSite, hj]

theorem periodBasisMap_sum {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (q : Quadrant r) :
    periodBasisMap e q = ∑ j, q j • e (Pi.single j 1) := by
  classical
  have he : q = ∑ j : Fin r, q j • Pi.single j (1 : ℕ) := by
    conv_lhs => rw [← Finset.univ_sum_single q]
    congr 1
    funext j v
    by_cases hv : v = j
    · subst v
      simp
    · simp [hv]
  calc
    periodBasisMap e q = periodBasisMap e (∑ j : Fin r, q j • Pi.single j (1 : ℕ)) := congrArg _ he
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_nsmul]
      change q j • e (integralSite (Pi.single j 1)) = _
      rw [integralSite_single]

/-- Enlarge the image monoid by the nonnegative basis vectors. -/
def periodExpansionMonoid {D r : ℕ} (f : Quadrant D →+ (Fin r → ℤ))
    (b : Quadrant r →+ (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {v | ∃ a q, v = f a + b q}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b', q, rfl⟩
    refine ⟨a + b', p + q, ?_⟩
    rw [map_add, map_add]
    abel

/-- Finite residues provide one conductor for all enlarged sites and torsion values. -/
theorem periodExpansion_conductor {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (e : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (k : ℕ) (hk : 0 < k) (column : Fin r → Quadrant D)
    (hcol : ∀ j, L.proj (column j) = k • e (Pi.single j 1)) :
    ∃ c : Quadrant D,
      ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
        ∃ v : Quadrant D, L.site v = L.site c + (w, f) := by
  classical
  letI : Fintype L.Torsion := Fintype.ofFinite _
  let R := (Fin r → Fin k) × L.Torsion
  let vec (z : R) : (Fin r → ℤ) × L.Torsion :=
    (periodBasisMap e (fun j => (z.1 j).val), z.2)
  choose pos neg hdecomp using fun z : R => periodSite_difference_surj L (vec z)
  let c : Quadrant D := ∑ z : R, neg z
  have coversRem (z : R) : ∃ v : Quadrant D, L.site v = L.site c + vec z := by
    have cle : neg z ≤ c := by
      intro i
      change neg z i ≤ (∑ y : R, neg y) i
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) => Nat.zero_le (neg y i))
        (Finset.mem_univ z)
    have hc : neg z + (c - neg z) = c := quadrant_add_sub_of_le cle
    refine ⟨(c - neg z) + pos z, ?_⟩
    rw [map_add, ← hdecomp]
    have ht : L.site (neg z) + L.site (c - neg z) = L.site c := by
      rw [← map_add, hc]
    rw [← ht]
    abel
  refine ⟨c, ?_⟩
  intro w hw f
  change ∃ a q : _, w = L.proj a + periodBasisMap e q at hw
  obtain ⟨a, q, rfl⟩ := hw
  let p : Quadrant D := ∑ j, (q j / k) • column j
  let whole : Quadrant r := fun j => k * (q j / k)
  let rem : Fin r → Fin k := fun j => ⟨q j % k, Nat.mod_lt _ hk⟩
  have hq : q = whole + fun j => (rem j).val := by
    funext j
    change q j = k * (q j / k) + q j % k
    exact (Nat.div_add_mod (q j) k).symm
  have hp : L.proj p = periodBasisMap e whole := by
    change L.proj (∑ j, (q j / k) • column j) = periodBasisMap e whole
    rw [map_sum, periodBasisMap_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul, hcol, smul_smul]
    change ((q j / k) * k) • e (Pi.single j 1) = (k * (q j / k)) • e (Pi.single j 1)
    rw [mul_comm]
  let z : R := (rem, f - (L.site (a + p)).2)
  have hsum : L.site (a + p) + vec z =
      (L.proj a + periodBasisMap e q, f) := by
    apply Prod.ext
    · change L.proj (a + p) + periodBasisMap e (fun j => (rem j).val) =
        L.proj a + periodBasisMap e q
      rw [map_add, hp, hq, map_add, add_assoc]
    · change (L.site (a + p)).2 + (f - (L.site (a + p)).2) = f
      abel
  obtain ⟨v, hv⟩ := coversRem z
  refine ⟨(a + p) + v, ?_⟩
  rw [map_add, hv, ← hsum]
  abel

/-- The enlarged monoid with its conductor and enough padding to align two given sites. -/
structure PeriodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) where
  e : (Fin r → ℤ) ≃+ (Fin r → ℤ)
  conductor : Quadrant D
  cover : ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
    ∃ v : Quadrant D, L.site v = L.site conductor + (w, f)
  align : ∀ s t : Quadrant D, ∃ a b : Quadrant r,
    periodBasisMap e a - periodBasisMap e b = L.proj s - L.proj t ∧
    periodBasisMap e b - L.proj t ∈ periodExpansionMonoid L.proj (periodBasisMap e)

theorem exists_periodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Nonempty (PeriodExpansion L) := by
  classical
  by_cases hr : 0 < r
  · let f : (Fin D → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨y, hy⟩ := L.surjective (z, 0)
      exact ⟨y, congrArg Prod.fst hy⟩
    obtain ⟨e, i, k, p, hk, hp, hpi, hcols⟩ := exists_positive_lattice_basis hr f hf
    choose column hcol using hcols
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e k hk column hcol
    refine ⟨⟨e, c, hc, ?_⟩⟩
    intro s t
    let prep := e.symm (L.proj s - L.proj t)
    let a₀ := periodPositivePart prep
    let b₀ := periodNegativePart prep
    have h₀ : periodBasisMap e a₀ - periodBasisMap e b₀ = L.proj s - L.proj t := by
      change e (integralSite a₀) - e (integralSite b₀) = _
      rw [← map_sub, integralSite_positivePart_sub_negativePart]
      exact e.apply_symm_apply _
    obtain ⟨n, hn⟩ := exists_diagonal_bound t
    have ht : t ≤ n • p := fun j => by
      change t j ≤ n * p j
      exact (hn j).trans (Nat.le_mul_of_pos_right n (hp j))
    let q : Quadrant r := n • (k • Pi.single i 1)
    have hpad : periodBasisMap e q = L.proj (n • p) := by
      change periodBasisMap e (n • (k • Pi.single i 1)) = L.proj (n • p)
      simp only [map_nsmul]
      change n • k • e (integralSite (Pi.single i 1)) = n • f (integralSite p)
      rw [integralSite_single, hpi]
    refine ⟨a₀ + q, b₀ + q, ?_, ?_⟩
    · rw [map_add, map_add, add_sub_add_right_eq_sub, h₀]
    · refine ⟨n • p - t, b₀, ?_⟩
      rw [map_add, hpad]
      have hw : L.proj t + L.proj (n • p - t) = L.proj (n • p) := by
        rw [← map_add, quadrant_add_sub_of_le ht]
      rw [← hw]
      abel
  · replace hr : r = 0 := by omega
    subst r
    let e := AddEquiv.refl (Fin 0 → ℤ)
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e 1 (by decide)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    refine ⟨⟨e, c, hc, fun _ _ => ⟨0, 0, Subsingleton.elim _ _, ?_⟩⟩⟩
    rw [show periodBasisMap e 0 - L.proj _ = 0 by exact Subsingleton.elim _ _]
    exact (periodExpansionMonoid L.proj (periodBasisMap e)).zero_mem

end HypersmoothCounterexamples.Comparisons
