import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

def dotFinite {ι K : Type*} [Fintype ι] [CommRing K] (a x : ι → K) : K :=
  ∑ i, a i * x i

def castRatVector {ι : Type*} (a : ι → ℚ) : ι → ℝ := fun i => a i

theorem dotFinite_sub_smul {ι K : Type*} [Fintype ι] [CommRing K]
    (a x z : ι → K) (t : K) :
    dotFinite a (x - t • z) = dotFinite a x - t * dotFinite a z := by
  simp [dotFinite,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_left_comm]

theorem cast_dotFinite {ι : Type*} [Fintype ι] (a x : ι → ℚ) :
    ((dotFinite a x : ℚ) : ℝ) = dotFinite (castRatVector a) (castRatVector x) := by
  simp [dotFinite,castRatVector,Rat.cast_sum,Rat.cast_mul]

theorem continuous_dotFinite {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Continuous (dotFinite a) := by
  unfold dotFinite
  fun_prop

/-- Rational solutions are dense in the real solution space of finitely many
homogeneous equations over the rationals. The induction adds one equation
at a time and projects along a rational solution on which its row is nonzero. -/
theorem rationalSolutions_dense {ι ρ : Type*} [Fintype ι]
    (R : ρ → ι → ℚ) (rows : Finset ρ) {x : ι → ℝ}
    (hx : ∀ r ∈ rows, dotFinite (castRatVector (R r)) x = 0) :
    x ∈ closure (castRatVector '' {z | ∀ r ∈ rows, dotFinite (R r) z = 0}) := by
  classical
  induction rows using Finset.induction with
  | empty =>
    have hDense : DenseRange (castRatVector (ι := ι)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    simpa using hDense x
  | insert a s ha ih =>
    have hxOld : ∀ r ∈ s, dotFinite (castRatVector (R r)) x = 0 :=
      fun r hr => hx r (Finset.mem_insert_of_mem hr)
    have hxA := hx a (Finset.mem_insert_self a s)
    have hxClose := ih hxOld
    by_cases hPivot : ∃ z : ι → ℚ, (∀ r ∈ s, dotFinite (R r) z = 0) ∧ dotFinite (R a) z ≠ 0
    · obtain ⟨z,hz,hzA⟩ := hPivot
      let p (u : ι → ℚ) := u - (dotFinite (R a) u / dotFinite (R a) z) • z
      let q (u : ι → ℝ) :=
        u - (dotFinite (castRatVector (R a)) u / dotFinite (castRatVector (R a)) (castRatVector z)) •
          castRatVector z
      have hq : Continuous q := by
        exact continuous_id.sub (((continuous_dotFinite _).div_const _).smul continuous_const)
      have hFix : q x = x := by
        simp [q,hxA]
      have hCast (u : ι → ℚ) : castRatVector (p u) = q (castRatVector u) := by
        funext i
        simp only [p,q,castRatVector,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
          Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
        rw [cast_dotFinite,cast_dotFinite]
      have hImage : q '' (castRatVector '' {u | ∀ r ∈ s, dotFinite (R r) u = 0}) ⊆
          castRatVector '' {u | ∀ r ∈ insert a s, dotFinite (R r) u = 0} := by
        rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
        refine ⟨p u,?_,hCast u⟩
        intro r hra
        rw [show p u = u - (dotFinite (R a) u / dotFinite (R a) z) • z from rfl,dotFinite_sub_smul]
        rcases Finset.mem_insert.mp hra with rfl | hr
        · rw [div_mul_cancel₀ _ hzA,sub_self]
        · rw [hu r hr,hz r hr,mul_zero,sub_zero]
      rw [← hFix]
      exact closure_mono hImage (mem_closure_image hq.continuousAt hxClose)
    · refine closure_mono ?_ hxClose
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨u,?_,rfl⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · by_contra hn
        exact hPivot ⟨u,hu,hn⟩
      · exact hu r hr

theorem exists_rationalSolution_in_open {ι ρ : Type*} [Fintype ι]
    (R : ρ → ι → ℚ) (rows : Finset ρ) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ}
    (hx : ∀ r ∈ rows, dotFinite (castRatVector (R r)) x = 0) (hxU : x ∈ U) :
    ∃ z : ι → ℚ, (∀ r ∈ rows, dotFinite (R r) z = 0) ∧ castRatVector z ∈ U := by
  obtain ⟨_,⟨hmem,z,hz,rfl⟩⟩ :=
    (mem_closure_iff_nhds.mp (rationalSolutions_dense R rows hx)) U (hU.mem_nhds hxU)
  exact ⟨z,hz,hmem⟩

end HypersmoothCounterexamples.Comparisons
