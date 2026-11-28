import Definitions.Def_QuadrantBenchmarks20261127
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Set Filter Function Topology MeasureTheory
open scoped Topology ENNReal

namespace HypersmoothCounterexamples.Comparisons.BernoulliWitness

abbrev Group := FreeGroup (Fin 2)
abbrev Ambient := Group → Cantor
abbrev Letter := Fin 2 × Bool

instance : Countable Group := by unfold Group FreeGroup; infer_instance

def letterGroup (a : Letter) : Group := if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹

def reverseLetter (a : Letter) : Letter := (a.1, !a.2)

theorem letterGroup_reverse (a : Letter) : letterGroup (reverseLetter a) = (letterGroup a)⁻¹ := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [reverseLetter, letterGroup]

def shift (g : Group) (x : Ambient) : Ambient := fun h => x (g⁻¹ * h)

@[simp] theorem shift_one (x : Ambient) : shift 1 x = x := by ext h; simp [shift]

theorem shift_mul (g h : Group) (x : Ambient) : shift g (shift h x) = shift (g*h) x := by
  ext k; simp [shift, mul_inv_rev, mul_assoc]

theorem shift_continuous (g : Group) : Continuous (shift g) :=
  continuous_pi fun _ => continuous_apply _

def Free (x : Ambient) : Prop := ∀ g : Group, shift g x = x → g = 1

abbrev X := Subtype Free

theorem free_measurable : MeasurableSet (setOf Free) := by
  change MeasurableSet {x : Ambient | ∀ g : Group, shift g x = x → g = 1}
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro g
  by_cases hg : g = 1
  · simp [hg]
  · simp only [hg, imp_false]
    exact (measurableSet_eq_fun (shift_continuous g).measurable measurable_id).compl

instance : StandardBorelSpace X := free_measurable.standardBorel

theorem free_shift (g : Group) {x : Ambient} (hx : Free x) : Free (shift g x) := by
  intro h hh
  have he : shift (g⁻¹*h*g) x = x := by
    calc
      _ = shift g⁻¹ (shift h (shift g x)) := by simp only [shift_mul, mul_assoc]
      _ = x := by rw [hh,shift_mul,inv_mul_cancel,shift_one]
  have hg := hx _ he
  have hmul := congrArg (fun z => g*z*g⁻¹) hg
  simpa [mul_assoc] using hmul

instance : MulAction Group X where
  smul g x := ⟨shift g x.val, free_shift g x.property⟩
  one_smul x := Subtype.ext (shift_one x.val)
  mul_smul g h x := Subtype.ext (shift_mul g h x.val).symm

theorem smul_free (g : Group) (x : X) (h : g • x = x) : g = 1 :=
  x.property g (congrArg Subtype.val h)

theorem smul_measurable (g : Group) : Measurable (fun x : X => g • x) :=
  ((shift_continuous g).measurable.comp measurable_subtype_coe).subtype_mk

def Orbit (x y : X) : Prop := ∃ g : Group, g • x = y

theorem orbit_equivalence : Equivalence Orbit := by
  refine ⟨fun x => ⟨1,one_smul _ _⟩, ?_, ?_⟩
  · rintro _ _ ⟨g,rfl⟩
    exact ⟨g⁻¹, inv_smul_smul _ _⟩
  · rintro _ _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h*g, mul_smul _ _ _⟩

theorem orbit_countableBorel : IsCountableBorelRel Orbit := by
  refine ⟨orbit_equivalence, ?_, ?_⟩
  · change MeasurableSet {p : X × X | ∃ g : Group, g • p.1 = p.2}
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun g =>
      measurableSet_eq_fun ((smul_measurable g).comp measurable_fst) measurable_snd
  · intro x
    exact countable_range (fun g : Group => g • x)

noncomputable section

def bitLaw : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac true + (1/2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure bitLaw := by
  constructor
  norm_num [bitLaw, ENNReal.inv_two_add_inv_two]

private theorem bitLaw_singleton (b : Bool) : bitLaw {b} = (1/2 : ℝ≥0∞) := by
  cases b <;> norm_num [bitLaw, Measure.dirac_apply]

private theorem halfPow_tendsto : Tendsto (fun n : ℕ => (1/2 : ℝ≥0∞)^n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2), ENNReal.ofReal_zero,
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] using ENNReal.tendsto_ofReal hr

def cantorLaw : Measure Cantor := Measure.infinitePi (fun _ : ℕ => bitLaw)

instance : IsProbabilityMeasure cantorLaw := by unfold cantorLaw; infer_instance

private theorem cantorLaw_singleton (x : Cantor) : cantorLaw {x} = 0 := by
  have step (n : ℕ) : cantorLaw {x} ≤ (1/2 : ℝ≥0∞)^n := by
    let s := Finset.range n
    have hsub : ({x} : Set Cantor) ⊆ Set.pi (s : Set ℕ) (fun i => {x i}) := by
      rintro y rfl
      simp
    calc
      cantorLaw {x} ≤ cantorLaw (Set.pi (s : Set ℕ) (fun i => {x i})) := measure_mono hsub
      _ = ∏ i ∈ s, bitLaw {x i} := Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)
      _ = _ := by simp [s,bitLaw_singleton]
  exact le_antisymm (ge_of_tendsto halfPow_tendsto (Eventually.of_forall step)) bot_le

instance : NoAtoms cantorLaw := ⟨cantorLaw_singleton⟩

def ambientLaw : Measure Ambient := Measure.infinitePi (fun _ : Group => cantorLaw)

instance : IsProbabilityMeasure ambientLaw := by unfold ambientLaw; infer_instance

theorem ambient_preserving (g : Group) : MeasurePreserving (shift g) ambientLaw ambientLaw := by
  refine ⟨(shift_continuous g).measurable, ?_⟩
  have hmap := Measure.infinitePi_map_piCongrLeft (fun _ : Group => cantorLaw) (Equiv.mulLeft g)
  have hfun : shift g = (MeasurableEquiv.piCongrLeft (fun _ : Group => Cantor) (Equiv.mulLeft g)) := by
    funext x h
    obtain ⟨k,rfl⟩ := (Equiv.mulLeft g).surjective h
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [shift]
  simpa only [← hfun, ambientLaw] using hmap

theorem pair_map (g h : Group) (hgh : g ≠ h) :
    ambientLaw.map (fun x => (x g,x h)) = cantorLaw.prod cantorLaw := by
  classical
  apply Eq.symm
  apply Measure.prod_eq
  intro A B hA hB
  let s : Finset Group := {g,h}
  let V (i : Group) : Set Cantor := if i = g then A else B
  have hv (i : Group) : MeasurableSet (V i) := by
    by_cases hi : i = g <;> simp [V,hi,hA,hB]
  have heq : (fun x : Ambient => (x g,x h)) ⁻¹' (A ×ˢ B) = Set.pi (s : Set Group) V := by
    ext x
    simp [s,V,hgh.symm]
  rw [Measure.map_apply ((measurable_pi_apply g).prodMk (measurable_pi_apply h)) (hA.prod hB),
    heq]
  change ambientLaw (Set.pi (s : Set Group) V) = cantorLaw A * cantorLaw B
  rw [show ambientLaw (Set.pi (s : Set Group) V) = ∏ i ∈ s, cantorLaw (V i) from
    Measure.infinitePi_pi _ (fun i _ => hv i)]
  simp [V,s,hgh,hgh.symm]

theorem fixed_null (g : Group) (hg : g ≠ 1) :
    ambientLaw {x : Ambient | shift g x = x} = 0 := by
  let T : Set (Cantor × Cantor) := {p | p.1 = p.2}
  have hT : MeasurableSet T := measurableSet_eq_fun measurable_fst measurable_snd
  have hNull : (cantorLaw.prod cantorLaw) T = 0 := by
    apply Measure.measure_prod_null_of_ae_null hT
    apply Filter.Eventually.of_forall
    intro z
    convert cantorLaw_singleton z using 2
    ext t
    simp [T,eq_comm]
  let e (x : Ambient) := (x g, x 1)
  have he : Measurable e := (measurable_pi_apply g).prodMk (measurable_pi_apply 1)
  have hsub : {x : Ambient | shift g x = x} ⊆ e ⁻¹' T := by
    intro x hx
    change x g = x 1
    have hv := congrFun hx g
    simpa [shift] using hv.symm
  have hZero : ambientLaw (e ⁻¹' T) = 0 := by
    rw [← Measure.map_apply he hT]
    exact pair_map g 1 hg ▸ hNull
  exact le_antisymm ((measure_mono hsub).trans hZero.le) bot_le

theorem free_full : ∀ᵐ x ∂ambientLaw, Free x := by
  apply ae_all_iff.mpr
  intro g
  by_cases hg : g = 1
  · exact Eventually.of_forall fun _ _ => hg
  · rw [ae_iff]
    simpa [hg] using fixed_null g hg

def μ : Measure X := Measure.comap (Subtype.val : X → Ambient) ambientLaw

instance : IsProbabilityMeasure μ := by
  constructor
  have hfull : ambientLaw.restrict (setOf Free) = ambientLaw :=
    Measure.restrict_eq_self_of_ae_mem free_full
  have hu := congrArg (fun m : Measure Ambient => m univ) hfull
  change ambientLaw.restrict (setOf Free) univ = ambientLaw univ at hu
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ] at hu
  calc
    μ univ = ambientLaw ((Subtype.val : X → Ambient) '' (univ : Set X)) :=
      comap_subtype_coe_apply (s := setOf Free) free_measurable ambientLaw univ
    _ = ambientLaw (setOf Free) := by
      apply congrArg ambientLaw
      ext x
      constructor
      · rintro ⟨y,_,rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    _ = 1 := hu

theorem smul_preserving (g : Group) :
    MeasurePreserving (fun x : X => g • x) μ μ := by
  refine ⟨smul_measurable g, ?_⟩
  have hEmb := MeasurableEmbedding.subtype_coe free_measurable
  have hMap : μ.map (Subtype.val : X → Ambient) = ambientLaw :=
    (map_comap_subtype_coe (s := setOf Free) free_measurable ambientLaw).trans
      (Measure.restrict_eq_self_of_ae_mem free_full)
  apply hEmb.map_injective
  calc
    _ = Measure.map (shift g ∘ (Subtype.val : X → Ambient)) μ :=
      Measure.map_map (g := (Subtype.val : X → Ambient)) measurable_subtype_coe (smul_measurable g)
    _ = ambientLaw.map (shift g) := by
      rw [← Measure.map_map (shift_continuous g).measurable measurable_subtype_coe, hMap]
    _ = _ := (ambient_preserving g).map_eq.trans hMap.symm

end

end HypersmoothCounterexamples.Comparisons.BernoulliWitness
