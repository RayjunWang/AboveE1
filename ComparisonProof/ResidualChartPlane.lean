import ComparisonProof.AffineChartRational
import ComparisonProof.SlidesBoundary
import ComparisonProof.PeriodsRational

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def slidePlaneColumns {k : ℕ} (T : SlideMatrix (k + 2) k) : Fin (k + 1) → Fin (k + 2) → ℚ :=
  Fin.cases (fun _ => 1) (fun j i => (T i j : ℚ))

def slidePlane {k : ℕ} (T : SlideMatrix (k + 2) k) : Submodule ℚ (Fin (k + 2) → ℚ) :=
  Submodule.span ℚ (Set.range (slidePlaneColumns T))

theorem slidePlane_hasPositive {k : ℕ} (T : SlideMatrix (k + 2) k) :
    ∃ q : Fin (k + 2) → ℚ, q ∈ slidePlane T ∧ ∀ i, 0 < q i :=
  ⟨fun _ => 1, Submodule.subset_span ⟨0, rfl⟩, fun _ => zero_lt_one⟩

theorem slidePlane_contains_image {k : ℕ} (T : SlideMatrix (k + 2) k) :
    Set.range (slideMatReal T) ⊆ (realSpan (slidePlane T) : Set (Fin (k + 2) → ℝ)) := by
  rw [realSpan_eq_span_rationalGenerators (slidePlaneColumns T) (H := slidePlane T) rfl]
  rintro _ ⟨c, rfl⟩
  have eq : slideMatReal T c = ∑ j, c j • castRatVector (slidePlaneColumns T j.succ) := by
    funext i
    simp [slideMatReal, slidePlaneColumns, castRatVector, Finset.sum_apply, mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)

theorem slidePlaneColumns_independent {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    LinearIndependent ℝ (fun j => castRatVector (slidePlaneColumns T j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [Fin.sum_univ_succ] at hc
  have he : c 0 • (fun _ : Fin (k + 2) => (1 : ℝ)) + slideMatReal T (fun l => c l.succ) = 0 := by
    convert hc using 1
    funext i
    simp [slideMatReal, slidePlaneColumns, castRatVector, Finset.sum_apply, mul_comm]
  have h0 : c 0 = 0 := by
    by_contra hneq
    let u : Fin (k + 2) → ℝ := fun _ => 1
    let M := slideLinearMap T
    have hm : M (fun l => c l.succ) = -(c 0 • u) := by
      change c 0 • u + M (fun l => c l.succ) = 0 at he
      exact eq_neg_of_add_eq_zero_right he
    have hs : (-(c 0)) • u ∈ M.range := by
      refine ⟨fun l => c l.succ, ?_⟩
      rw [hm, neg_smul]
    have hu : u ∈ M.range := (Submodule.smul_mem_iff M.range (neg_ne_zero.mpr hneq)).mp hs
    have hzero := hT.2 u hu (fun _ => zero_le_one)
    have hbad : (1 : ℝ) = 0 := congrFun hzero 0
    norm_num at hbad
  have hz : slideMatReal T (fun l => c l.succ) = slideMatReal T 0 := by
    rw [show slideMatReal T 0 = 0 by funext i; simp [slideMatReal]]
    simpa [h0] using he
  have eq := hT.1 hz
  exact Fin.cases h0 (fun l => congrFun eq l) j

theorem slidePlane_finrank {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    Module.finrank ℚ (slidePlane T) = k + 1 := by
  rw [← realSpan_finrank, realSpan_eq_span_rationalGenerators (slidePlaneColumns T) (H := slidePlane T) rfl,
    finrank_span_eq_card (slidePlaneColumns_independent T hT), Fintype.card_fin]

def realIntegralNormal {D : ℕ} (L : Fin D → ℤ) : (Fin D → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (L i : ℝ) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem realIntegralNormal_intSite {D : ℕ} (L x : Fin D → ℤ) :
    realIntegralNormal L (fun i => (x i : ℝ)) = (NormalValue L x : ℝ) := by
  simp [realIntegralNormal, NormalValue, Int.cast_sum, Int.cast_mul]

theorem realIntegralNormal_site {D : ℕ} (L : Fin D → ℤ) (x : Quadrant D) :
    realIntegralNormal L (realSite x) = (NormalValue L (fun i => (x i : ℤ)) : ℝ) :=
  realIntegralNormal_intSite L _

theorem linearFunctional_sum_slots {K : Type*} [Field K] {D : ℕ}
    (f : (Fin D → K) →ₗ[K] K) (x : Fin D → K) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Fin D → K) by
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]]
  simp [mul_comm]

theorem rationalPlane_integralNormal {D : ℕ} (H : Submodule ℚ (Fin (D + 1) → ℚ))
    (hDim : Module.finrank ℚ H = D)
    (hP : ∃ q ∈ H, ∀ i, 0 < q i) :
    ∃ L : Fin (D + 1) → ℤ, TwoSidedNormal L ∧ realSpan H = (realIntegralNormal L).ker := by
  classical
  have hProper : H < ⊤ := by
    refine lt_of_le_of_ne le_top fun eq => ?_
    rw [eq, finrank_top, Module.finrank_fin_fun] at hDim
    omega
  obtain ⟨f, hf, hKernel⟩ := H.exists_le_ker_of_lt_top hProper
  let coeff (i : Fin (D + 1)) := f (Pi.single i 1)
  obtain ⟨N, hN, L, hL⟩ := exists_clearRationalSite coeff
  have eqQ (i : Fin (D + 1)) : (N : ℚ) * coeff i = (L i : ℚ) := congrFun hL i
  have liftQ (x : Fin (D + 1) → ℚ) : ∑ i, (L i : ℚ) * x i = (N : ℚ) * f x := by
    rw [linearFunctional_sum_slots f x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← eqQ]
    dsimp only [coeff]
    ring
  have hNonzero : ∃ i, L i ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro x
    change f x = 0
    have hz : (N : ℚ) * f x = 0 := by
      rw [← liftQ]
      simp [h]
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hN.ne')
  obtain ⟨j, hj⟩ := hNonzero
  have hNonzeroReal : realIntegralNormal L ≠ 0 := by
    intro e
    have he := DFunLike.congr_fun e (Pi.single j 1)
    have hval : (L j : ℝ) = 0 := by
      change (∑ i, (L i : ℝ) * (Pi.single j (1 : ℝ) : Fin (D + 1) → ℝ) i) = 0 at he
      rw [Finset.sum_eq_single j] at he
      · simpa using he
      · intro i _ hi
        simp [hi]
      · simp
    exact hj (by exact_mod_cast hval)
  obtain ⟨p, hp, hpPos⟩ := hP
  have hZero : (∑ i, (L i : ℚ) * p i) = 0 := by
    rw [liftQ, LinearMap.mem_ker.mp (hKernel hp), mul_zero]
  have signs : TwoSidedNormal L := by
    constructor
    · by_contra! h
      have term (i : Fin (D + 1)) : 0 ≤ -((L i : ℚ) * p i) := by
        have h' : (L i : ℚ) ≤ 0 := by exact_mod_cast h i
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h' (hpPos i).le)
      have hs : (∑ i, -((L i : ℚ) * p i)) = 0 := by simp [Finset.sum_neg_distrib, hZero]
      have hj' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term i)).mp hs j (Finset.mem_univ j)
      have hz : (L j : ℚ) * p j = 0 := by linarith
      have hz' := (mul_eq_zero.mp hz).resolve_right (hpPos j).ne'
      exact hj (by exact_mod_cast hz')
    · by_contra! h
      have term (i : Fin (D + 1)) : 0 ≤ (L i : ℚ) * p i :=
        mul_nonneg (by exact_mod_cast h i) (hpPos i).le
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term i)).mp hZero j (Finset.mem_univ j)
      have hz' := (mul_eq_zero.mp hz).resolve_right (hpPos j).ne'
      exact hj (by exact_mod_cast hz')
  have sub : realSpan H ≤ (realIntegralNormal L).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    apply LinearMap.mem_ker.mpr
    have h := (liftQ q).trans (by rw [LinearMap.mem_ker.mp (hKernel hq), mul_zero])
    change ∑ i, (L i : ℝ) * (q i : ℝ) = 0
    exact_mod_cast h
  refine ⟨L, signs, Submodule.eq_of_le_of_finrank_eq sub ?_⟩
  rw [realSpan_finrank, hDim]
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hNonzeroReal
  rw [Module.finrank_fin_fun] at hr
  omega

end HypersmoothCounterexamples.Comparisons
