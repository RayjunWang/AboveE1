import ComparisonProof.BenchAdditiveWitnesses
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.Rat

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped ZeroAtInfty

namespace HypersmoothCounterexamples.Comparisons

private abbrev Czero := C₀(ℕ, ℝ)

private theorem nat_cocompact : cocompact ℕ = atTop := by
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

private def ofNull (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 0)) : Czero :=
  ⟨⟨z, continuous_of_discreteTopology⟩, nat_cocompact.symm ▸ hz⟩

private abbrev RationalPrefix := Σ n : ℕ, Fin n → ℚ

private def rPrefix (s : RationalPrefix) : Czero :=
  ofNull (fun i => if hi : i < s.1 then (s.2 ⟨i,hi⟩ : ℝ) else 0)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨s.1, fun j hj => by simp [not_lt_of_ge hj]⟩))

private theorem c0_separable : SeparableSpace Czero := by
  apply SeparableSpace.of_denseRange rPrefix
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hT : Tendsto (fun i => f i) atTop (𝓝 0) := nat_cocompact ▸ f.zero_at_infty'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hT (ε/2) (by positivity))
  have hq (i : Fin N) : ∃ q : ℚ, dist (f i.val) (q : ℝ) < ε/2 := by
    obtain ⟨z,hz,⟨q,rfl⟩⟩ := Rat.denseRange_cast.inter_open_nonempty (Metric.ball (f i.val) (ε/2))
      Metric.isOpen_ball ⟨f i.val, Metric.mem_ball_self (by positivity)⟩
    exact ⟨q, by simpa only [Metric.mem_ball, dist_comm] using hz⟩
  choose q hq' using hq
  let s : RationalPrefix := ⟨N,q⟩
  refine ⟨rPrefix s, ⟨s,rfl⟩, ?_⟩
  have hNorm : dist f (rPrefix s) ≤ ε/2 := by
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro i
    change dist (f i) (if h : i < N then (q ⟨i,h⟩ : ℝ) else 0) ≤ ε/2
    by_cases hi : i < N
    · simpa only [dif_pos hi] using (hq' ⟨i, hi⟩).le
    · simpa only [dif_neg hi] using (hN i (le_of_not_gt hi)).le
  exact lt_of_le_of_lt hNorm (by linarith)

private def c0Coe : Czero →+ (ℕ → ℝ) where
  toFun f i := f i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem bench_E1_not_borelReducible_ModC0 : ¬ BorelReducible E1 ModC0 := by
  letI : SeparableSpace Czero := c0_separable
  letI : PolishSpace Czero := ⟨⟩
  letI : MeasurableSpace Czero := borel Czero
  letI : BorelSpace Czero := ⟨rfl⟩
  have hm : Continuous c0Coe := continuous_pi fun i => by
    apply LipschitzWith.continuous (K := 1)
    intro a b
    simp only [ENNReal.coe_one, one_mul]
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    exact @BoundedContinuousFunction.dist_coe_le_dist ℕ ℝ _ _ a.toBCF b.toBCF i
  apply bench_E1_not_borelReducible_cosets c0Coe hm (fun _ _ h =>
    ZeroAtInftyContinuousMap.ext (fun i => congrFun h i))
  intro x y
  constructor
  · intro h
    have hn : Tendsto (fun i => y i - x i) atTop (𝓝 0) := by
      simpa only [neg_sub, neg_zero] using h.neg
    exact ⟨ofNull _ hn, funext (fun i => sub_add_cancel (y i) (x i))⟩
  · rintro ⟨a, ha⟩
    have hdiff : (fun i => x i - y i) = fun i => -(a i) := by
      funext i
      have h := congrFun ha i
      change a i + x i = y i at h
      linarith
    have hd : Tendsto (fun i => a i) atTop (𝓝 0) := nat_cocompact ▸ a.zero_at_infty'
    simpa only [ModC0, hdiff, neg_zero] using hd.neg

end HypersmoothCounterexamples.Comparisons
