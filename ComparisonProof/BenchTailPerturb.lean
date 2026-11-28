import ComparisonProof.BenchCube
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Instances.Rat

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

def rationalVector (s : ℕ →₀ ℚ) : RealSeq := fun i => s i

theorem rationalVector_zero : rationalVector 0 = 0 := by
  ext i
  simp [rationalVector]

theorem rationalVector_add (t s : ℕ →₀ ℚ) :
    rationalVector (t + s) = rationalVector t + rationalVector s := by
  funext i
  simp [rationalVector]

def VanishesOn (I : Finset ℕ) (s : ℕ →₀ ℚ) : Prop := ∀ i ∈ I, s i = 0

theorem vanishesOn_nsmul {I : Finset ℕ} {s : ℕ →₀ ℚ} (hs : VanishesOn I s) (n : ℕ) :
    VanishesOn I (n • s) := by
  intro i hi
  simp [hs i hi]

theorem bench_rational_small_steps {I : Finset ℕ} {q : ℕ →₀ ℚ} (hq : VanishesOn I q) :
    ∃ (s : ℕ →₀ ℚ) (n : ℕ), VanishesOn I s ∧
      (∀ i, |rationalVector s i| ≤ 1) ∧ n • s = q := by
  classical
  have hqBound (i : ℕ) : ∃ n : ℕ, |(q i : ℝ)| ≤ n := exists_nat_ge _
  choose M hM using hqBound
  let N := q.support.sup M + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let s : ℕ →₀ ℚ := (N : ℚ)⁻¹ • q
  refine ⟨s, N, ?_, ?_, ?_⟩
  · intro i hi
    simp [s, hq i hi]
  · intro i
    by_cases hi : i ∈ q.support
    · have hb : |(q i : ℝ)| ≤ N := (hM i).trans (by
        exact_mod_cast (Finset.le_sup (f := M) hi).trans (Nat.le_succ _))
      have heq : rationalVector s i = (q i : ℝ) / N := by
        simp [s, rationalVector, div_eq_mul_inv, mul_comm]
      rw [heq, abs_div, abs_of_pos hNR]
      exact (div_le_one hNR).mpr hb
    · have hq0 : q i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [s, rationalVector, hq0]
  · ext i
    simp [s, nsmul_eq_mul, hNQ]

/-- Retain the finitely many selected coordinates of the first sequence. -/
def spliceTail (I : Finset ℕ) (x y : RealSeq) : RealSeq := I.piecewise x y

theorem continuous_spliceTail (I : Finset ℕ) :
    Continuous (fun p : RealSeq × RealSeq => spliceTail I p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ I
  · simpa [spliceTail, Finset.piecewise, h] using (continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : RealSeq × RealSeq → RealSeq))
  · simpa [spliceTail, Finset.piecewise, h] using (continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : RealSeq × RealSeq → RealSeq))

private def spliceHomeo (I : Finset ℕ) : (RealSeq × RealSeq) ≃ₜ (RealSeq × RealSeq) where
  toFun p := (spliceTail I p.1 p.2, spliceTail I p.2 p.1)
  invFun p := (spliceTail I p.1 p.2, spliceTail I p.2 p.1)
  left_inv p := Prod.ext
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
  right_inv p := Prod.ext
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
  continuous_toFun := (continuous_spliceTail I).prodMk
    ((continuous_spliceTail I).comp (continuous_snd.prodMk continuous_fst))
  continuous_invFun := (continuous_spliceTail I).prodMk
    ((continuous_spliceTail I).comp (continuous_snd.prodMk continuous_fst))

theorem isOpenMap_spliceTail (I : Finset ℕ) :
    IsOpenMap (fun p : RealSeq × RealSeq => spliceTail I p.1 p.2) :=
  isOpenMap_fst.comp (spliceHomeo I).isOpenMap

theorem bench_tail_generically_unbounded (I : Finset ℕ) (x : RealSeq) :
    ∀ᶠ y in residual RealSeq, ¬ BoundedDifference x (spliceTail I x y) := by
  classical
  have step (m : ℕ) : ∀ᶠ y in residual RealSeq,
      ∃ i, (m : ℝ) < |x i - spliceTail I x y i| := by
    let U : Set RealSeq := {y | ∃ i, (m : ℝ) < |x i - spliceTail I x y i|}
    change U ∈ residual RealSeq
    apply residual_of_dense_open
    · have heq : U = ⋃ i : ℕ, {y | (m : ℝ) < |x i - spliceTail I x y i|} := by
        ext y
        simp [U]
      rw [heq]
      exact isOpen_iUnion fun i =>
        isOpen_lt continuous_const ((continuous_const.sub
          ((continuous_apply i).comp
            ((continuous_spliceTail I).comp (continuous_const.prodMk continuous_id)))).abs)
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hy⟩ := hVn
      let z : RealSeq := fun i => x i + m + 1
      obtain ⟨J, hJ⟩ := exists_finset_piecewise_mem_of_mem_nhds (hVo.mem_nhds hy) z
      let i := (I ∪ J).sup id + 1
      have hi : i ∉ I ∪ J := fun h => by
        have hle : i ≤ (I ∪ J).sup id := Finset.le_sup (f := id) h
        omega
      have hI : i ∉ I := fun h => hi (Finset.mem_union_left J h)
      have hJ' : i ∉ J := fun h => hi (Finset.mem_union_right I h)
      refine ⟨J.piecewise y z, hJ, i, ?_⟩
      simp only [spliceTail, Finset.piecewise, if_neg hI, if_neg hJ', z]
      have hsub : x i - (x i + (m : ℝ) + 1) = -(m + 1 : ℝ) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      linarith
  filter_upwards [eventually_countable_forall.mpr step] with y hy
  intro h
  obtain ⟨M, hM⟩ := h
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge M
  obtain ⟨i, hi⟩ := hy m
  exact (lt_irrefl _) ((hM i).trans_lt (hm.trans_lt hi))

theorem bench_rational_tail_closure (I : Finset ℕ) (x y : RealSeq)
    (hy : ∀ i ∈ I, y i = x i) :
    y ∈ closure {z | ∃ q : ℕ →₀ ℚ, VanishesOn I q ∧ z = x + rationalVector q} := by
  classical
  rw [mem_closure_iff]
  intro U hUo hyU
  obtain ⟨J, W, hWo, hWy, hWU⟩ := bench_open_cylinder hUo hyU
  have fields (i : ℕ) : ∃ r : ℚ, x i + (r : ℝ) ∈ W i := by
    let V := (fun a : ℝ => x i + a) ⁻¹' W i
    have hVo : IsOpen V := (hWo i).preimage (continuous_const.add continuous_id)
    have hn : V.Nonempty := ⟨y i - x i, by
      change x i + (y i - x i) ∈ W i
      simpa [add_comm] using hWy i⟩
    obtain ⟨_, hv, ⟨r, rfl⟩⟩ :=
      (show Dense (Set.range (fun q : ℚ => (q : ℝ))) from Rat.denseRange_cast).inter_open_nonempty
        V hVo hn
    exact ⟨r, hv⟩
  choose q hq using fields
  let t := J \ I
  let s : ℕ →₀ ℚ := Finsupp.onFinset t (fun i => if i ∈ t then q i else 0)
    (by intro a h; by_contra! hn; exact h (if_neg hn))
  have hs_apply (i : ℕ) : s i = if i ∈ t then q i else 0 := rfl
  have hsI : VanishesOn I s := by
    intro i hi
    rw [hs_apply, if_neg]
    exact fun ht => (Finset.mem_sdiff.mp ht).2 hi
  refine ⟨x + rationalVector s, hWU ?_, s, hsI, rfl⟩
  intro i hi
  by_cases hI : i ∈ I
  · have hsi := hsI i hI
    simpa [rationalVector, hsi, hy i hI] using hWy i
  · have ht : i ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hi, hI⟩
    simpa only [Pi.add_apply, rationalVector, hs_apply, if_pos ht] using hq i

end HypersmoothCounterexamples.Comparisons
