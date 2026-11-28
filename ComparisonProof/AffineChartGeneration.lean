import ComparisonProof.AffineChartRational

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

open Set Submodule

noncomputable def orthantSupport {D : ℕ} (x : Fin D → ℝ) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

@[simp] theorem mem_orthantSupport {D : ℕ} {x : Fin D → ℝ} {i : Fin D} :
    i ∈ orthantSupport x ↔ 0 < x i := by
  classical
  simp [orthantSupport]

theorem orthantSupport_zero_of_nonneg {D : ℕ} {x : Fin D → ℝ} {i : Fin D}
    (h : ∀ j, 0 ≤ x j) (hi : i ∉ orthantSupport x) : x i = 0 :=
  le_antisymm (le_of_not_gt (fun h' => hi (mem_orthantSupport.mpr h'))) (h i)

structure RationalSupportRays {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) where
  ray : Finset (Fin D) → Fin D → ℚ
  mem : ∀ s, ray s ∈ H
  nonnegative : ∀ s i, 0 ≤ ray s i
  vanishes : ∀ s i, i ∉ s → ray s i = 0
  positive_of_feasible :
    ∀ s, (∃ x ∈ realSpan H, (∀ i ∈ s, 0 < x i) ∧ ∀ i ∉ s, x i = 0) →
      ∀ i ∈ s, 0 < ray s i

noncomputable def makeRationalSupportRays {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) :
    RationalSupportRays H := by
  classical
  have possible (s : Finset (Fin D)) : ∃ q ∈ H, (∀ i, 0 ≤ q i) ∧
      (∀ i ∉ s, q i = 0) ∧ ((∃ x ∈ realSpan H, (∀ i ∈ s, 0 < x i) ∧ ∀ i ∉ s, x i = 0) →
        ∀ i ∈ s, 0 < q i) := by
    by_cases h : ∃ x ∈ realSpan H, (∀ i ∈ s, 0 < x i) ∧ ∀ i ∉ s, x i = 0
    · obtain ⟨x, hx, hPos, hZero⟩ := h
      obtain ⟨q, hq, hqPos, hqZero⟩ := rationalPoint_same_support H s x hx hPos hZero
      refine ⟨q, hq, ?_, hqZero, fun _ => hqPos⟩
      intro i
      by_cases hi : i ∈ s
      · exact (hqPos i hi).le
      · rw [hqZero i hi]
    · exact ⟨0, H.zero_mem, fun _ => le_rfl, fun _ _ => rfl, fun h' => False.elim (h h')⟩
  choose q hq hnon hvan hpos using possible
  exact ⟨q, hq, hnon, hvan, hpos⟩

abbrev RationalSupportRays.realRay {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (s : Finset (Fin D)) : Fin D → ℝ :=
  castRatVector (R.ray s)

theorem RationalSupportRays.realMem {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (s : Finset (Fin D)) : R.realRay s ∈ realSpan H :=
  Submodule.subset_span ⟨R.ray s, R.mem s, rfl⟩

theorem RationalSupportRays.realVanishes {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) {s : Finset (Fin D)} {i : Fin D} (hi : i ∉ s) :
    R.realRay s i = 0 := by simp [castRatVector, R.vanishes s i hi]

theorem RationalSupportRays.realNonnegative {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (s : Finset (Fin D)) (i : Fin D) : 0 ≤ R.realRay s i := by
  change (0 : ℝ) ≤ (R.ray s i : ℝ)
  exact_mod_cast R.nonnegative s i

theorem rayOutsideSpanAtCoordinate {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) {s : Finset (Fin D)} {A : Finset (Finset (Fin D))}
    {i : Fin D} (hp : 0 < R.realRay s i) (hOff : ∀ t ∈ A, i ∉ t) :
    R.realRay s ∉ Submodule.span ℝ (R.realRay '' (A : Set (Finset (Fin D)))) := by
  intro h
  let eval : (Fin D → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have leKer : Submodule.span ℝ (R.realRay '' (A : Set (Finset (Fin D)))) ≤ eval.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    exact LinearMap.mem_ker.mpr (R.realVanishes (hOff t ht))
  exact hp.ne' (LinearMap.mem_ker.mp (leKer h))

/-- Subtract as much of the ray as possible while staying in the coordinate face. -/
theorem peelOrthantRay {D : ℕ} (x p : Fin D → ℝ) (s : Finset (Fin D)) (hs : s.Nonempty)
    (hx : ∀ i, 0 ≤ x i) (hxOff : ∀ i ∉ s, x i = 0)
    (hp : ∀ i ∈ s, 0 < p i) (hpOff : ∀ i ∉ s, p i = 0) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ i, 0 ≤ (x - a • p) i) ∧ orthantSupport (x - a • p) ⊂ s := by
  classical
  let f (i : Fin D) := x i / p i
  let a := s.inf' hs f
  obtain ⟨i, hi, hai⟩ := Finset.exists_mem_eq_inf' hs f
  have ha : 0 ≤ a := Finset.le_inf' _ _ fun j hj => div_nonneg (hx j) (hp j hj).le
  have hnon (j : Fin D) : 0 ≤ (x - a • p) j := by
    by_cases hj : j ∈ s
    · have hle : a ≤ x j / p j := Finset.inf'_le f hj
      exact sub_nonneg.mpr ((le_div_iff₀ (hp j hj)).mp hle)
    · simp [hxOff j hj, hpOff j hj]
  have sub : orthantSupport (x - a • p) ⊆ s := by
    intro j hj
    by_contra hj'
    simp only [mem_orthantSupport, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hxOff j hj', hpOff j hj', mul_zero, sub_zero, lt_self_iff_false] at hj
  have gone : i ∉ orthantSupport (x - a • p) := by
    have hmul : a * p i = x i := (eq_div_iff (hp i hi).ne').mp hai
    simp [mem_orthantSupport, hmul]
  refine ⟨a, ha, hnon, Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩⟩
  intro e
  exact gone (e.symm ▸ hi)

/-- Nested supports give a nonnegative independent expansion in the finite rays. -/
theorem RationalSupportRays.expandOrthant {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (x : Fin D → ℝ) (hx : x ∈ realSpan H) (hxNonneg : ∀ i, 0 ≤ x i) :
    ∃ A : Finset (Finset (Fin D)),
      (∀ t ∈ A, t ⊆ orthantSupport x) ∧ LinearIndepOn ℝ R.realRay (A : Set (Finset (Fin D))) ∧
      ∃ c : Finset (Fin D) → ℝ, (∀ t ∈ A, 0 ≤ c t) ∧ ∑ t ∈ A, c t • R.realRay t = x := by
  classical
  generalize hcard : (orthantSupport x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    let s := orthantSupport x
    by_cases hn : s.Nonempty
    · have hPos (i : Fin D) (hi : i ∈ s) : 0 < R.realRay s i := by
        change (0 : ℝ) < (R.ray s i : ℝ)
        exact_mod_cast R.positive_of_feasible s ⟨x, hx, fun j hj => mem_orthantSupport.mp hj,
          fun j hj => orthantSupport_zero_of_nonneg hxNonneg hj⟩ i hi
      obtain ⟨a, ha, hyNonneg, hySub⟩ := peelOrthantRay x (R.realRay s) s hn hxNonneg
        (fun i hi => orthantSupport_zero_of_nonneg hxNonneg hi) hPos (fun _ => R.realVanishes)
      let y := x - a • R.realRay s
      have hyMem : y ∈ realSpan H := (realSpan H).sub_mem hx
        ((realSpan H).smul_mem _ (R.realMem s))
      have hyCard : (orthantSupport y).card < n := hcard ▸ Finset.card_lt_card hySub
      obtain ⟨A, hA, hInd, c, hc, hsum⟩ := ih _ hyCard y hyMem hyNonneg rfl
      obtain ⟨i, hi, hyi⟩ := Finset.exists_of_ssubset hySub
      have hsi (t : Finset (Fin D)) (ht : t ∈ A) : i ∉ t := fun hit => hyi (hA t ht hit)
      have hsOff : s ∉ A := fun h => hsi s h hi
      let coeff (t : Finset (Fin D)) := if t = s then a else c t
      refine ⟨insert s A, ?_, ?_, coeff, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Finset.Subset.refl _
        · exact (hA t ht).trans hySub.1
      · rw [Finset.coe_insert]
        exact hInd.insert (rayOutsideSpanAtCoordinate R (hPos i hi) hsi)
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simpa [coeff] using ha
        · have hts : t ≠ s := fun e => hsOff (e ▸ ht)
          simpa [coeff, hts] using hc t ht
      · rw [Finset.sum_insert hsOff]
        have hh : ∑ t ∈ A, coeff t • R.realRay t = ∑ t ∈ A, c t • R.realRay t := by
          apply Finset.sum_congr rfl
          intro t ht
          have hts : t ≠ s := fun e => hsOff (e ▸ ht)
          simp [coeff, hts]
        rw [hh, hsum]
        simp only [coeff, if_pos rfl, y]
        abel
    · have hx0 : x = 0 := by
        funext i
        exact orthantSupport_zero_of_nonneg hxNonneg (fun h => hn ⟨_, h⟩)
      refine ⟨∅, by simp, by simp, 0, by simp, ?_⟩
      simp [hx0]

end HypersmoothCounterexamples.Comparisons
