import ComparisonProof.SlidesIntegerCone
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

noncomputable def liftSlideChart {D k : ℕ}
    (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (hW : Function.Injective (slideMatReal W))
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ) :=
  (LinearEquiv.ofInjective (slideLinearMap W) hW).symm.toLinearMap.comp
    ((slideLinearMap T).codRestrict (slideLinearMap W).range (fun c => hSub ⟨c,rfl⟩))

theorem liftSlideChart_displacement {D k : ℕ}
    (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (hW : Function.Injective (slideMatReal W))
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W)) (c : Fin k → ℝ) :
    slideMatReal W (liftSlideChart T W hW hSub c) = slideMatReal T c := by
  let e := LinearEquiv.ofInjective (slideLinearMap W) hW
  let x : (slideLinearMap W).range := ⟨slideMatReal T c,hSub ⟨c,rfl⟩⟩
  change (e (e.symm x)).val = x.val
  rw [e.apply_symm_apply]

theorem slideMatReal_nonnegative {D k : ℕ} (T : SlideMatrix D k)
    (hT : ∀ i j, 0 ≤ T i j) {x : Fin k → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∀ i, 0 ≤ slideMatReal T x i := fun i =>
  Finset.sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast hT i j) (hx j))

theorem exists_kernel_normal_of_injective {k : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L) :
    ∃ a : (Fin (k+1) → ℝ) →ₗ[ℝ] ℝ, L.range = a.ker := by
  have hR : Module.finrank ℝ L.range = k := by
    rw [LinearMap.finrank_range_of_inj hL,Module.finrank_fin_fun]
  have htop : L.range < ⊤ := by
    refine lt_of_le_of_ne le_top (fun h => ?_)
    rw [h,finrank_top,Module.finrank_fin_fun] at hR
    omega
  obtain ⟨a,ha,hle⟩ := L.range.exists_le_ker_of_lt_top htop
  refine ⟨a,Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have hK := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  rw [Module.finrank_fin_fun] at hK
  omega

theorem chart_signed_point {k : ℕ} (hk : 0 < k)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L)
    (hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w = 0)
    (i : Fin (k+1)) :
    ∃ c : Fin k → ℝ, L c i < 0 ∧ ∀ h, h ≠ i → 0 < L c h := by
  classical
  obtain ⟨a,ha⟩ := exists_kernel_normal_of_injective L hL
  let e : Fin (k+1) → ℝ := Pi.single i 1
  let v : Fin (k+1) → ℝ := fun h => if h=i then 0 else 1
  have he : a e ≠ 0 := by
    intro hz
    have heRange : e ∈ L.range := ha.symm ▸ LinearMap.mem_ker.mpr hz
    have : e = 0 := hNo e heRange (fun h => by by_cases hi : h=i <;> simp [e,Pi.single_apply,hi])
    have hvalue : (1:ℝ) = 0 := by simpa [e] using congrFun this i
    norm_num at hvalue
  let r := -(a v) / a e
  let w := r • e + v
  have hw_i : w i = r := by simp [w,e,v]
  have hw_h (h : Fin (k+1)) (hh : h ≠ i) : w h = 1 := by
    simp [w,e,v,Pi.single_apply,hh]
  have hwRange : w ∈ L.range := by
    rw [ha,LinearMap.mem_ker,map_add,map_smul,smul_eq_mul]
    dsimp only [w,r]
    rw [div_mul_cancel₀ _ he,neg_add_cancel]
  have hwSign : w i < 0 := by
    by_contra hn
    push Not at hn
    have hwo : ∀ h, 0 ≤ w h := fun h => by
      by_cases hh : h=i
      · simpa [hh] using hn
      · rw [hw_h h hh]
        norm_num
    have h₀ : w = 0 := hNo w hwRange hwo
    let h : Fin (k+1) := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hne : h ≠ i := by
      intro H
      have hn := congrArg Fin.val H
      by_cases hi : i.val=0 <;> simp [h,hi] at hn <;> omega
    have hzero : (1 : ℝ) = 0 := (hw_h h hne).symm.trans (congrFun h₀ h)
    norm_num at hzero
  obtain ⟨c,hc⟩ := hwRange
  exact ⟨c,by rwa [hc],fun h hh => by rw [hc,hw_h h hh]; norm_num⟩

theorem chart_signed_point_marked {k : ℕ} (hk : 0 < k)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L)
    (hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w = 0)
    (i : Fin (k+1)) (j : Fin k) :
    ∃ c : Fin k → ℝ, c j ≠ 0 ∧ L c i < 0 ∧ ∀ h, h ≠ i → 0 < L c h := by
  classical
  obtain ⟨c,hci,hch⟩ := chart_signed_point hk L hL hNo i
  by_cases hC : c j = 0
  · let p : ℝ → Fin k → ℝ := fun α => c + α • Pi.single j 1
    let S : Set ℝ := {α | L (p α) i < 0} ∩
      ⋂ h ∈ Finset.univ.erase i, {α | 0 < L (p α) h}
    have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
    have hLcont := L.continuous_of_finiteDimensional.comp hp
    have hcont (h : Fin (k+1)) : Continuous (fun α => L (p α) h) :=
      (continuous_apply h).comp hLcont
    have hS : IsOpen S := (isOpen_lt (hcont i) continuous_const).inter <|
      isOpen_biInter_finset (fun h _ => isOpen_lt continuous_const (hcont h))
    have h0 : (0:ℝ) ∈ S := by
      refine ⟨?_,mem_iInter₂.mpr fun h hh => ?_⟩
      · simpa [p] using hci
      · simpa [p] using hch h (Finset.ne_of_mem_erase hh)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds h0)
    have hInside : ε/2 ∈ S := hsub <| by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
      linarith
    refine ⟨p (ε/2),?_,hInside.1,fun h hh => mem_iInter₂.mp hInside.2 h (by simp [hh])⟩
    have hεne : ε/2 ≠ 0 := by positivity
    simpa [p,hC] using hεne
  · exact ⟨c,hC,hci,hch⟩

theorem exists_real_signedChart {D k : ℕ} (hk : 0 < k) (T : SlideMatrix D k)
    (hT : Function.Injective (slideMatReal T))
    (hOrthant : ∀ x ∈ range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0)
    (W : SlideMatrix D (k+1)) (hW : Function.Injective (slideMatReal W))
    (hWNonneg : ∀ i j, 0 ≤ W i j)
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W))
    (i : Fin (k+1)) (j : Fin k) :
    ∃ (c : Fin k → ℝ) (w : Fin (k+1) → ℝ), slideMatReal T c = slideMatReal W w ∧
      c j ≠ 0 ∧ w i < 0 ∧ (∀ h, h ≠ i → 0 < w h) := by
  let L := liftSlideChart T W hW hSub
  have hEq (c : Fin k → ℝ) : slideMatReal W (L c) = slideMatReal T c :=
    liftSlideChart_displacement T W hW hSub c
  have hL : Function.Injective L := fun x y h => hT ((hEq x).symm.trans ((congrArg _ h).trans (hEq y)))
  have hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w=0 := by
    rintro _ ⟨x,rfl⟩ hx
    apply hW
    rw [hEq,show slideMatReal W 0 = 0 by exact (slideLinearMap W).map_zero]
    exact hOrthant _ ⟨x,rfl⟩ (by rw [← hEq]; exact slideMatReal_nonnegative W hWNonneg hx)
  obtain ⟨c,hcj,hci,hch⟩ := chart_signed_point_marked hk L hL hNo i j
  exact ⟨c,L c,(hEq c).symm,hcj,hci,hch⟩

end HypersmoothCounterexamples.Comparisons
