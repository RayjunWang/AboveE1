import ComparisonProof.BenchConditionalCrops
import ComparisonProof.BenchQuadrantAverage
import ComparisonProof.Core
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace HypersmoothCounterexamples.Comparisons

def orbitTargets {G X : Type*} [Group G] [MulAction G X] (A : Set G) (x : X) : Set X :=
  {z | ∃ g ∈ A, z = g⁻¹ • x}

theorem orbitTargets_graph_measurable {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableEq X] (h : ∀ g : G, Measurable (fun x : X => g • x)) (A : Set G) :
    MeasurableSet {p : X × X | p.2 ∈ orbitTargets A p.1} := by
  rw [show {p : X × X | p.2 ∈ orbitTargets A p.1} =
      ⋃ g : G, ⋃ _ : g ∈ A, {p : X × X | p.2 = g⁻¹ • p.1} by ext p; simp [orbitTargets]]
  exact MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun measurable_snd ((h g⁻¹).comp measurable_fst)

theorem orbitTargets_mapLeft {G X : Type*} [Group G] [MulAction G X] (A : Set G) (h : G) (x : X) :
    orbitTargets ((fun g => h * g) ⁻¹' A) x = orbitTargets A (h • x) := by
  ext z
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨h * g, hg, by simp [mul_smul]⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨h⁻¹ * g, ?_, by simp [mul_smul]⟩
    simpa using hg

theorem orbitTargets_disjoint {G X : Type*} [Group G] [MulAction G X]
    (hfree : ∀ x : X, Function.Injective (fun g : G => g • x)) {A B : Set G} (h : Disjoint A B) (x : X) :
    Disjoint (orbitTargets A x) (orbitTargets B x) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨g, hg, rfl⟩ ⟨t, ht, he⟩
  have e : g = t := inv_injective (hfree x he)
  exact Set.disjoint_left.mp h hg (e.symm ▸ ht)

theorem orbitTargets_union {G X : Type*} [Group G] [MulAction G X] (A B : Set G) (x : X) :
    orbitTargets (A ∪ B) x = orbitTargets A x ∪ orbitTargets B x := by
  ext z
  simp only [orbitTargets, mem_setOf_eq, mem_union]
  aesop

theorem exists_approximate_invariant_masses {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (acts : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hfree : ∀ x : X, Function.Injective (fun g : G => g • x)) (d : ℕ)
    (f : X → Quadrant d → Cantor) (hf : Measurable f)
    (hred : ∀ x y, (∃ g : G, g • x = y) ↔ ShiftRel d Cantor (f x) (f y)) :
    ∃ p : ℕ → Set G → ℝ, (∀ n A, 0 ≤ p n A) ∧ (∀ n, p n univ = 1) ∧
      (∀ n A B, Disjoint A B → p n (A ∪ B) = p n A + p n B) ∧
      ∀ h A, Tendsto (fun n => p n ((fun g => h * g) ⁻¹' A) - p n A) atTop (𝓝 0) := by
  let F (a : Quadrant d) (x : X) := forward a (f x)
  have hF (a : Quadrant d) : Measurable (F a) := (forward_measurable a).comp hf
  obtain ⟨κ, hk, supports⟩ := exists_conditional_cropKernel μ F hF
  letI : IsMarkovKernel κ := hk
  let weight (a : Quadrant d) (A : Set G) (x y : X) : ℝ := (κ (F a x)).real (orbitTargets A y)
  have weightMeas (a : Quadrant d) (A : Set G) : Measurable (fun p : X × X => weight a A p.1 p.2) := by
    let η : Kernel (X × X) X := κ.comap (fun p : X × X => F a p.1) ((hF a).comp measurable_fst)
    let S : Set ((X × X) × X) := {p | p.2 ∈ orbitTargets A p.1.2}
    have hs : MeasurableSet S := (orbitTargets_graph_measurable (fun g => (acts g).measurable) A).preimage
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hm := (Kernel.measurable_kernel_prodMk_left (κ := η) hs).ennreal_toReal
    simpa only [weight, Measure.real, η, Kernel.comap_apply, S] using hm
  have weightBound (a : Quadrant d) (A : Set G) (x y : X) : weight a A x y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact measureReal_le_one
  let ave (n : ℕ) (A : Set G) (x y : X) := quadrantAverage (fun a => weight a A x y) n
  have aveBound (n : ℕ) (A : Set G) (x y : X) : ave n A x y ∈ Icc (0 : ℝ) 1 :=
    ⟨quadrantAverage_nonneg (fun a => (weightBound a A x y).1) _,
      quadrantAverage_le_one (fun a => (weightBound a A x y).2) _⟩
  have aveMeas (n : ℕ) (A : Set G) : Measurable (fun p : X × X => ave n A p.1 p.2) := by
    exact (Finset.measurable_sum _ fun u _ => weightMeas (averageBoxSite u) A).div_const _
  let p (n : ℕ) (A : Set G) := ∫ x, ave n A x x ∂μ
  have integrableAve (n : ℕ) (A : Set G) (h : G) :
      Integrable (fun x => ave n A x (h • x)) μ := by
    apply Integrable.of_bound ((aveMeas n A).comp (measurable_id.prodMk (acts h).measurable)).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      change ‖ave n A x (h • x)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (aveBound n A x (h • x)).1]
      exact (aveBound n A x (h • x)).2
  have idInt (n : ℕ) (A : Set G) : Integrable (fun x => ave n A x x) μ := by
    simpa only [one_smul] using integrableAve n A 1
  refine ⟨p, fun n A => integral_nonneg (fun x => (aveBound n A x x).1), ?_, ?_, ?_⟩
  · intro n
    have good : ∀ᵐ x ∂μ, ∀ a, weight a univ x x = 1 := supports.mono fun x hx a => by
      have hmem : ∀ᵐ z ∂κ (F a x), z ∈ orbitTargets (univ : Set G) x := (hx a).mono fun z hz => by
        obtain ⟨b, hab⟩ := hz
        obtain ⟨g, hg⟩ := (hred x z).mpr ⟨a, b, hab.symm⟩
        exact ⟨g⁻¹, mem_univ _, by simpa using hg.symm⟩
      change ((κ (F a x)) (orbitTargets univ x)).toReal = 1
      have aeUniv : orbitTargets (univ : Set G) x =ᵐ[κ (F a x)] (univ : Set X) :=
        hmem.mono fun z hz => propext (iff_true_intro hz)
      rw [measure_congr aeUniv, measure_univ, ENNReal.toReal_one]
    have c : (fun x => ave n (univ : Set G) x x) =ᵐ[μ] fun _ => 1 := good.mono fun x hx => by
      have hp : (0 : ℝ) < Fintype.card (AverageBox d n) := by
        exact_mod_cast Fintype.card_pos (α := AverageBox d n)
      change ave n (univ : Set G) x x = 1
      simp only [ave, quadrantAverage, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self hp.ne'
    dsimp [p]
    rw [integral_congr_ae c]
    simp
  · intro n A B hd
    have disj (x : X) := orbitTargets_disjoint hfree hd x
    have measB (x : X) : MeasurableSet (orbitTargets B x) :=
      measurable_prodMk_left ((orbitTargets_graph_measurable (fun g => (acts g).measurable) B))
    have add (a : Quadrant d) (x : X) : weight a (A ∪ B) x x = weight a A x x + weight a B x x := by
      simp only [weight, orbitTargets_union]
      exact measureReal_union (disj x) (measB x)
    have hdv (x : X) : ave n (A ∪ B) x x = ave n A x x + ave n B x x := by
      simp only [ave, quadrantAverage, add, Finset.sum_add_distrib, add_div]
    simp only [p, hdv, integral_add (idInt n A) (idInt n B)]
  · intro h A
    let move : X ≃ᵐ X := ⟨MulAction.toPerm h, (acts h).measurable, (acts h⁻¹).measurable⟩
    have movedInt (n : ℕ) : Integrable (fun x => ave n A (h • x) (h • x)) μ := by
      apply Integrable.of_bound ((aveMeas n A).comp ((acts h).measurable.prodMk (acts h).measurable)).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun x => by
        change ‖ave n A (h • x) (h • x)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (aveBound n A _ _).1]
        exact (aveBound n A _ _).2
    have pointLimit (x : X) : Tendsto (fun n => ave n A x (h • x) - ave n A (h • x) (h • x)) atTop (𝓝 0) := by
      obtain ⟨b, c, eq⟩ := (hred x (h • x)).mp ⟨h, rfl⟩
      have translated (a : Quadrant d) : F (a + b) x = F (a + c) (h • x) := by
        simpa only [F, forward_add_eq] using congrArg (forward a) eq
      let g₁ (a : Quadrant d) := weight a A x (h • x)
      let g₂ (a : Quadrant d) := weight a A (h • x) (h • x)
      have matchAvg (n : ℕ) : quadrantAverage (fun a => g₁ (a+b)) n = quadrantAverage (fun a => g₂ (a+c)) n := by
        congr 1
        funext a
        simp only [g₁, g₂, weight, translated]
      have bd (n : ℕ) : |ave n A x (h • x) - ave n A (h • x) (h • x)| ≤
          ((∑ i, (b i : ℝ)) + ∑ i, (c i : ℝ)) / ((n : ℝ) + 1) := by
        change |quadrantAverage g₁ n - quadrantAverage g₂ n| ≤ _
        rw [add_div]
        have hb := quadrantAverage_shiftBound g₁ (fun a => weightBound a A x (h • x)) b n
        rw [abs_sub_comm, matchAvg n] at hb
        exact (abs_sub_le _ (quadrantAverage (fun a => g₂ (a + c)) n) _).trans
          (add_le_add hb (quadrantAverage_shiftBound g₂ (fun a => weightBound a A (h • x) (h • x)) c n))
      exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using bd n)
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have translatedInt (n : ℕ) :
        p n ((fun g => h * g) ⁻¹' A) - p n A = ∫ x, ave n A x (h • x) - ave n A (h • x) (h • x) ∂μ := by
      calc
        _ = (∫ x, ave n A x (h • x) ∂μ) - ∫ x, ave n A x x ∂μ := by
          simp only [p, ave, quadrantAverage, weight, orbitTargets_mapLeft]
        _ = (∫ x, ave n A x (h • x) ∂μ) - ∫ x, ave n A (h • x) (h • x) ∂μ := by
          rw [(acts h).integral_comp move.measurableEmbedding (fun x => ave n A x x)]
        _ = _ := (integral_sub (integrableAve n A h) (movedInt n)).symm
    simp_rw [translatedInt]
    have hm (n : ℕ) : AEStronglyMeasurable (fun x => ave n A x (h • x) - ave n A (h • x) (h • x)) μ :=
      ((integrableAve n A h).sub (movedInt n)).aestronglyMeasurable
    have normBound (n : ℕ) : ∀ᵐ x ∂μ, ‖ave n A x (h • x) - ave n A (h • x) (h • x)‖ ≤ 1 :=
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(aveBound n A x (h • x)).1, (aveBound n A x (h • x)).2,
          (aveBound n A (h • x) (h • x)).1, (aveBound n A (h • x) (h • x)).2]
    simpa using tendsto_integral_of_dominated_convergence (bound := fun _ : X => 1)
      hm (integrable_const 1) normBound (Filter.Eventually.of_forall pointLimit)

end HypersmoothCounterexamples.Comparisons
