import ComparisonProof.SlidesChartReal

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

theorem exists_commonDenominator {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ, ∀ j, (m : ℚ) * x j = (z j : ℚ) := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨m,hm,z,hz⟩ := exists_clearRationalSite (x ∘ e.symm)
  refine ⟨m,hm,z ∘ e,fun j => ?_⟩
  have h := congrFun hz (e j)
  simpa [Function.comp_def,rationalSite] using h

def chartRows {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1)) :
    Fin D → (Fin k ⊕ Fin (k+1)) → ℚ :=
  fun h => Sum.elim (rationalRows T h) (fun j => -rationalRows W h j)

theorem chartRows_dot {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (z : Fin k ⊕ Fin (k+1) → ℚ) (h : Fin D) :
    dotFinite (chartRows T W h) z =
      dotFinite (rationalRows T h) (z ∘ Sum.inl) -
      dotFinite (rationalRows W h) (z ∘ Sum.inr) := by
  simp [dotFinite,chartRows,Fintype.sum_sum_type,Function.comp_def,neg_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem chartRows_dot_real {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (z : Fin k ⊕ Fin (k+1) → ℝ) (h : Fin D) :
    dotFinite (castRatVector (chartRows T W h)) z =
      slideMatReal T (z ∘ Sum.inl) h - slideMatReal W (z ∘ Sum.inr) h := by
  simp [dotFinite,castRatVector,chartRows,rationalRows,Fintype.sum_sum_type,slideMatReal,
    Function.comp_def,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem exists_integer_signedChart {D k : ℕ} (hk : 0 < k) (T : SlideMatrix D k)
    (hT : Function.Injective (slideMatReal T))
    (hOrthant : ∀ x ∈ range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0)
    (W : SlideMatrix D (k+1)) (hW : Function.Injective (slideMatReal W))
    (hWNonneg : ∀ i j, 0 ≤ W i j)
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W))
    (i : Fin (k+1)) (j : Fin k) :
    ∃ (c : IntSite k) (w : IntSite (k+1)), slideMatInt T c = slideMatInt W w ∧
      c j ≠ 0 ∧ w i < 0 ∧ (∀ h, h ≠ i → 0 < w h) := by
  classical
  obtain ⟨c,w,hEq,hcj,hwi,hwh⟩ := exists_real_signedChart hk T hT hOrthant W hW hWNonneg hSub i j
  let x : Fin k ⊕ Fin (k+1) → ℝ := Sum.elim c w
  let U : Set (Fin k ⊕ Fin (k+1) → ℝ) :=
    ({z | z (Sum.inl j) ≠ 0} ∩ {z | z (Sum.inr i) < 0}) ∩
      ⋂ h ∈ Finset.univ.erase i, {z | 0 < z (Sum.inr h)}
  have hU : IsOpen U := ((isOpen_ne_fun (continuous_apply _) continuous_const).inter
      (isOpen_lt (continuous_apply _) continuous_const)).inter <|
    isOpen_biInter_finset (fun h _ => isOpen_lt continuous_const (continuous_apply _))
  have hxU : x ∈ U := ⟨⟨hcj,hwi⟩,
    mem_iInter₂.mpr fun h hh => hwh h (Finset.ne_of_mem_erase hh)⟩
  have hxEq (h : Fin D) (_ : h ∈ Finset.univ) :
      dotFinite (castRatVector (chartRows T W h)) x = 0 := by
    rw [chartRows_dot_real]
    exact sub_eq_zero.mpr (congrFun hEq h)
  obtain ⟨y,hy,hyU⟩ := exists_rationalSolution_in_open (chartRows T W) Finset.univ hU hxEq hxU
  obtain ⟨m,hm,z,hz⟩ := exists_commonDenominator y
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  let c₀ := z ∘ Sum.inl
  let w₀ := z ∘ Sum.inr
  have hLeft : (m : ℚ) • (y ∘ Sum.inl) = rationalSite c₀ := funext fun h => hz (Sum.inl h)
  have hRight : (m : ℚ) • (y ∘ Sum.inr) = rationalSite w₀ := funext fun h => hz (Sum.inr h)
  have hEqZ : slideMatInt T c₀ = slideMatInt W w₀ := by
    funext h
    have hRow := hy h (Finset.mem_univ h)
    rw [chartRows_dot,sub_eq_zero] at hRow
    have hQ : (slideMatInt T c₀ h : ℚ) = (slideMatInt W w₀ h : ℚ) := by
      rw [slideMatInt_cast_of_scale T _ m c₀ hLeft,slideMatInt_cast_of_scale W _ m w₀ hRight,hRow]
    exact_mod_cast hQ
  refine ⟨c₀,w₀,hEqZ,?_,?_,?_⟩
  · intro hj
    have hQ : y (Sum.inl j) ≠ 0 := by
      intro he
      exact hyU.1.1 (by simp [castRatVector,he])
    have hScale := hz (Sum.inl j)
    change (m : ℚ) * y (Sum.inl j) = (c₀ j : ℚ) at hScale
    rw [hj,Int.cast_zero] at hScale
    exact (mul_ne_zero hmQ.ne' hQ) hScale
  · have hi : castRatVector y (Sum.inr i) < 0 := hyU.1.2
    change ((y (Sum.inr i) : ℚ) : ℝ) < 0 at hi
    have hiQ : y (Sum.inr i) < 0 := by exact_mod_cast hi
    have hScale := hz (Sum.inr i)
    change (m : ℚ) * y (Sum.inr i) = (w₀ i : ℚ) at hScale
    have hQ : (w₀ i : ℚ) < 0 := hScale ▸ mul_neg_of_pos_of_neg hmQ hiQ
    exact_mod_cast hQ
  · intro h hh
    have hi : 0 < castRatVector y (Sum.inr h) := mem_iInter₂.mp hyU.2 h (by simp [hh])
    change 0 < ((y (Sum.inr h) : ℚ) : ℝ) at hi
    have hiQ : 0 < y (Sum.inr h) := by exact_mod_cast hi
    have hScale := hz (Sum.inr h)
    change (m : ℚ) * y (Sum.inr h) = (w₀ h : ℚ) at hScale
    have hQ : 0 < (w₀ h : ℚ) := hScale ▸ mul_pos hmQ hiQ
    exact_mod_cast hQ

theorem integer_displacement_geometry_proof (D k : ℕ) (hk : 0 < k) (T : SlideMatrix D k) :
    (badSlideMatrix T → ∃ c : IntSite k, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T c i) ∧
    ((Function.Injective (slideMatReal T) ∧
      ∀ v ∈ range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) →
      ∀ W : SlideMatrix D (k+1), Function.Injective (slideMatReal W) →
        (∀ i j, 0 ≤ W i j) → range (slideMatReal T) ⊆ range (slideMatReal W) →
        ∀ i : Fin (k+1), ∃ (c : IntSite k) (w : IntSite (k+1)),
          slideMatInt T c = slideMatInt W w ∧ c ⟨0,hk⟩ ≠ 0 ∧
          w i < 0 ∧ (∀ h, h ≠ i → 0 < w h)) := by
  refine ⟨exists_integer_nonnegativeCoefficients,fun h W hW hWNonneg hSub i => ?_⟩
  exact exists_integer_signedChart hk T h.1 h.2 W hW hWNonneg hSub i ⟨0,hk⟩

end HypersmoothCounterexamples.Comparisons
