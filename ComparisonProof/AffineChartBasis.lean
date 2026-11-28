import ComparisonProof.AffineChartGeneration

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem RationalSupportRays.span_eq {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (hP : ∀ i, 0 < R.realRay Finset.univ i) :
    Submodule.span ℝ (Set.range R.realRay) = realSpan H := by
  classical
  let V := Submodule.span ℝ (Set.range R.realRay)
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr R.realMem)
  · intro x hx
    have extract (y : Fin D → ℝ) (hy : y ∈ realSpan H) (hyNonneg : ∀ i, 0 ≤ y i) : y ∈ V := by
      obtain ⟨A, _, _, c, _, hsum⟩ := R.expandOrthant y hy hyNonneg
      rw [← hsum]
      apply V.sum_mem
      intro t _
      exact V.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
    have chooseBound (i : Fin D) : ∃ n : ℕ, -x i ≤ (n : ℝ) * R.realRay Finset.univ i := by
      obtain ⟨n, hn⟩ := exists_nat_ge ((-x i) / R.realRay Finset.univ i)
      exact ⟨n, (div_le_iff₀ (hP i)).mp hn⟩
    choose k hk using chooseBound
    let n := Finset.univ.sup k
    have hnon (i : Fin D) : 0 ≤ (x + (n : ℝ) • R.realRay Finset.univ) i := by
      have hkN : k i ≤ n := Finset.le_sup (f := k) (Finset.mem_univ i)
      have cast : (k i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkN
      have h := (hk i).trans (mul_le_mul_of_nonneg_right cast (hP i).le)
      change 0 ≤ x i + (n : ℝ) * R.realRay Finset.univ i
      linarith
    have hpV : R.realRay Finset.univ ∈ V := Submodule.subset_span ⟨_, rfl⟩
    have hyV := extract _ ((realSpan H).add_mem hx ((realSpan H).smul_mem _ (R.realMem _))) hnon
    have h := V.sub_mem hyV (V.smul_mem (n : ℝ) hpV)
    simpa only [add_sub_cancel_right] using h

def rationalConeBlend {D r : ℕ} (v : Fin r → Fin D → ℝ) (c : Fin r → ℝ) : Fin D → ℝ :=
  ∑ j, c j • v j

/-- Extend the nested-support cone through the positive ray to a full basis of rational rays. -/
theorem RationalSupportRays.basisCone {D r : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    [Nonempty (Fin D)] (R : RationalSupportRays H)
    (hrank : Module.finrank ℝ (realSpan H) = r) (hP : ∀ i, 0 < R.realRay Finset.univ i)
    (x : Fin D → ℝ) (hx : x ∈ realSpan H) (hxNonneg : ∀ i, 0 ≤ x i) :
    ∃ (f : Fin r → Finset (Fin D)) (j₀ : Fin r),
      f j₀ = Finset.univ ∧ LinearIndependent ℝ (R.realRay ∘ f) ∧
      Submodule.span ℝ (Set.range (R.realRay ∘ f)) = realSpan H ∧
      ∃ c : Fin r → ℝ, (∀ j, 0 ≤ c j) ∧ rationalConeBlend (R.realRay ∘ f) c = x := by
  classical
  obtain ⟨a, ha, hyNonneg, hs⟩ := peelOrthantRay x (R.realRay Finset.univ) Finset.univ
    Finset.univ_nonempty hxNonneg (by simp) (fun i _ => hP i) (by simp)
  let y := x - a • R.realRay Finset.univ
  have hy : y ∈ realSpan H := (realSpan H).sub_mem hx ((realSpan H).smul_mem _ (R.realMem _))
  obtain ⟨A, hA, hInd, c, hc, hsum⟩ := R.expandOrthant y hy hyNonneg
  obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset hs
  have hOff (t : Finset (Fin D)) (ht : t ∈ A) : i ∉ t := fun hit => hi (hA t ht hit)
  have hUniv : Finset.univ ∉ A := fun h => hOff _ h (Finset.mem_univ i)
  let B₀ := insert Finset.univ A
  have ind₀ : LinearIndepOn ℝ R.realRay (B₀ : Set (Finset (Fin D))) := by
    rw [show B₀ = insert Finset.univ A from rfl, Finset.coe_insert]
    exact hInd.insert (rayOutsideSpanAtCoordinate R (hP i) hOff)
  obtain ⟨B, _, hB₀B, hBspan, hBInd⟩ :=
    exists_linearIndepOn_extension (t := Set.univ) ind₀ (Set.subset_univ _)
  have hRange : Set.range (fun t : B => R.realRay t.val) = R.realRay '' B := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hSpan : Submodule.span ℝ (Set.range (fun t : B => R.realRay t.val)) = realSpan H := by
    rw [hRange, ← R.span_eq hP]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr
      simpa only [Set.image_univ] using hBspan
  letI : Fintype B := Fintype.ofFinite _
  have hCard : Fintype.card B = r := by
    have he := finrank_span_eq_card (show LinearIndependent ℝ (fun t : B => R.realRay t.val) from hBInd)
    rw [hSpan, hrank] at he
    exact he.symm
  let e : Fin r ≃ B := (Fintype.equivFinOfCardEq hCard).symm
  let f (j : Fin r) := (e j).val
  let j₀ := e.symm ⟨Finset.univ, hB₀B (Finset.mem_insert_self _ _)⟩
  have hF : Set.range (R.realRay ∘ f) = Set.range (fun t : B => R.realRay t.val) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨e.symm t, ?_⟩
      change R.realRay (e (e.symm t)).val = R.realRay t.val
      rw [e.apply_symm_apply]
  refine ⟨f, j₀, ?_, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply _)
  · exact hBInd.comp e e.injective
  · rwa [hF]
  let d (t : Finset (Fin D)) : ℝ := if t = Finset.univ then a else if t ∈ A then c t else 0
  have hd (t : Finset (Fin D)) : 0 ≤ d t := by
    by_cases ht : t = Finset.univ
    · simpa [d, ht] using ha
    · by_cases ht' : t ∈ A
      · simpa [d, ht, ht'] using hc t ht'
      · simp [d, ht, ht']
  have hdA (t : Finset (Fin D)) (ht : t ∈ A) : d t = c t := by
    have ht' : t ≠ Finset.univ := fun e => hUniv (e ▸ ht)
    simp [d, ht', ht]
  refine ⟨d ∘ f, fun j => hd (f j), ?_⟩
  let Bs := B.toFinite.toFinset
  have sub : B₀ ⊆ Bs := fun t ht => B.toFinite.mem_toFinset.mpr (hB₀B ht)
  change (∑ j, d (f j) • R.realRay (f j)) = x
  calc
    (∑ j, d (f j) • R.realRay (f j)) = ∑ t ∈ Bs, d t • R.realRay t := by
      apply Finset.sum_bij (fun j _ => f j)
      · intro j _
        exact B.toFinite.mem_toFinset.mpr (e j).property
      · intro i _ j _ hij
        exact e.injective (Subtype.val_injective hij)
      · intro t ht
        let b : B := ⟨t, B.toFinite.mem_toFinset.mp ht⟩
        refine ⟨e.symm b, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply b)
      · intro j _
        rfl
    _ = ∑ t ∈ B₀, d t • R.realRay t := by
      symm
      apply Finset.sum_subset sub
      intro t _ ht
      have htu : t ≠ Finset.univ := fun e => ht (e.symm ▸ Finset.mem_insert_self _ _)
      have htA : t ∉ A := fun h => ht (Finset.mem_insert_of_mem h)
      simp [d, htu, htA]
    _ = x := by
      rw [show B₀ = insert Finset.univ A from rfl, Finset.sum_insert hUniv]
      have htail : ∑ t ∈ A, d t • R.realRay t = ∑ t ∈ A, c t • R.realRay t :=
        Finset.sum_congr rfl fun t ht => congrArg (fun c => c • R.realRay t) (hdA t ht)
      rw [htail, hsum]
      simp only [d, if_pos rfl, y]
      abel

end HypersmoothCounterexamples.Comparisons
