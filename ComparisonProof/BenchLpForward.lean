import ComparisonProof.BenchAdditiveWitnesses
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Instances.Rat

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal

namespace HypersmoothCounterexamples.Comparisons

private abbrev RealLp (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

private abbrev RationalPattern := Σ s : Finset ℕ, s → ℚ

private noncomputable def lpApprox (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (r : RationalPattern) : RealLp p :=
  ∑ i ∈ r.1.attach, lp.single p i.val (r.2 i : ℝ)

private theorem realLp_separable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SeparableSpace (RealLp p) := by
  classical
  apply SeparableSpace.of_denseRange (lpApprox p)
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hSum := lp.hasSum_single hp f
  have hEv : ∀ᶠ s : Finset ℕ in atTop,
      dist (∑ i ∈ s, lp.single p i (f i)) f < ε/2 :=
    Metric.tendsto_nhds.mp hSum (ε/2) (by positivity)
  obtain ⟨s, hs⟩ := hEv.exists
  let δ := ε / (2 * (s.card + 1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hq (i : s) : ∃ q : ℚ, dist (f i.val) (q : ℝ) < δ := by
    obtain ⟨z,hz,⟨q,rfl⟩⟩ := Rat.denseRange_cast.inter_open_nonempty (Metric.ball (f i.val) δ)
      Metric.isOpen_ball ⟨f i.val, Metric.mem_ball_self hδ⟩
    exact ⟨q, by simpa only [Metric.mem_ball, dist_comm] using hz⟩
  choose q hq' using hq
  let r : RationalPattern := ⟨s, q⟩
  refine ⟨lpApprox p r, ⟨r, rfl⟩, ?_⟩
  have hA : dist f (∑ i ∈ s.attach, lp.single p i.val (f i.val)) < ε/2 := by
    rw [Finset.sum_attach s (fun i => lp.single p i (f i))]
    rw [dist_comm f]
    exact hs
  have hp₀ : 0 < p := zero_lt_one.trans_le Fact.out
  have hB : dist (∑ i ∈ s.attach, lp.single p i.val (f i.val)) (lpApprox p r) ≤
      (s.card : ℝ) * δ := by
    change dist (∑ i ∈ s.attach, lp.single p i.val (f i.val))
      (∑ i ∈ s.attach, lp.single (E := fun _ : ℕ => ℝ) p i.val (q i : ℝ)) ≤
        (s.card : ℝ) * δ
    calc
      _ ≤ ∑ _ ∈ s.attach, δ := by
        apply dist_sum_sum_le_of_le
        intro i _
        have ht := (hq' i).le
        simpa only [dist_eq_norm, ← lp.single_sub, lp.norm_single hp₀] using ht
      _ = _ := by simp
  have hBound : (s.card : ℝ) * δ ≤ ε/2 := by
    have h₁ : (s.card : ℝ) * δ ≤ (s.card + 1 : ℝ) * δ := by gcongr; linarith
    have h₂ : (s.card + 1 : ℝ) * δ = ε/2 := by
      dsimp [δ]
      field_simp
    exact h₁.trans h₂.le
  exact (dist_triangle _ _ _).trans_lt (by linarith [hA, hB, hBound])

private def lpCoe (p : ℝ≥0∞) [Fact (1 ≤ p)] : RealLp p →+ (ℕ → ℝ) where
  toFun f i := f i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem bench_E1_not_borelReducible_ModLp (p : ℝ) (hp : 1 ≤ p) :
    ¬ BorelReducible E1 (ModLp p) := by
  let q := ENNReal.ofReal p
  have hp₀ : 0 ≤ p := by linarith
  have hReal : q.toReal = p := ENNReal.toReal_ofReal hp₀
  letI : Fact (1 ≤ q) := ⟨by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  letI : SeparableSpace (RealLp q) := realLp_separable q ENNReal.ofReal_ne_top
  letI : PolishSpace (RealLp q) := ⟨⟩
  letI : MeasurableSpace (RealLp q) := borel _
  letI : BorelSpace (RealLp q) := ⟨rfl⟩
  have hm : Continuous (lpCoe q) := continuous_pi fun i =>
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) q i).continuous
  apply bench_E1_not_borelReducible_cosets (lpCoe q) hm (fun _ _ h => Subtype.ext h)
  intro x y
  have hpos : 0 < q.toReal := by rw [hReal]; linarith
  constructor
  · intro h
    have ha : Memℓp (fun i => y i - x i) q := by
      apply (memℓp_gen_iff hpos).mpr
      simpa only [Real.norm_eq_abs, hReal, abs_sub_comm] using h
    exact ⟨⟨_, ha⟩, funext (fun i => sub_add_cancel (y i) (x i))⟩
  · rintro ⟨a, ha⟩
    have hdiff : (fun i => x i - y i) = fun i => -(a i) := by
      funext i
      have h := congrFun ha i
      change a i + x i = y i at h
      linarith
    have hs := (memℓp_gen_iff hpos).mp (lp.memℓp a)
    have hs' : Summable (fun i => |a i| ^ p) := by
      simpa only [Real.norm_eq_abs, hReal] using hs
    change Summable (fun i => |x i - y i| ^ p)
    convert hs' using 1
    funext i
    rw [congrFun hdiff i, abs_neg]

end HypersmoothCounterexamples.Comparisons
