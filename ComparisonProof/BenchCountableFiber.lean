import ComparisonProof.BenchRowFusion

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchCountableFiberRows := ℕ → Cantor

private theorem residual_sections_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace X] [BaireSpace Y]
    [SecondCountableTopology Y] {P : Set (X × Y)} (hP : BaireMeasurableSet P) :
    P ∈ residual (X × Y) ↔ ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x,y) ∈ P := by
  constructor
  · exact bench_residual_sections
  · intro h
    obtain ⟨U, hU, hEq⟩ := hP.residualEq_isOpen
    have hS := bench_residual_sections (Filter.eventuallyEq_set.mp hEq)
    have hKU : ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x,y) ∈ U := by
      filter_upwards [h,hS] with x hx hx'
      filter_upwards [hx,hx'] with y hy he
      exact he.mp hy
    have hDense : Dense U := dense_iff_inter_open.mpr (fun V hVo hVn => by
      obtain ⟨⟨x,y⟩, hxy⟩ := hVn
      obtain ⟨A,B,hA,ha,hB,hb,hAB⟩ := mem_nhds_prod_iff'.mp (hVo.mem_nhds hxy)
      obtain ⟨a,haA,haU⟩ := (dense_of_mem_residual hKU).inter_open_nonempty A hA ⟨x,ha⟩
      obtain ⟨b,hbB,hbU⟩ := (dense_of_mem_residual haU).inter_open_nonempty B hB ⟨y,hb⟩
      exact ⟨(a,b), hAB ⟨haA,hbB⟩, hbU⟩)
    filter_upwards [residual_of_dense_open hU hDense, Filter.eventuallyEq_set.mp hEq]
      with p hp he
    exact he.mpr hp

private theorem residual_of_openSurj {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace X]
    {K : Set Y} (hK : BaireMeasurableSet K) {f : X → Y}
    (hf : Continuous f) (ho : IsOpenMap f) (hs : Surjective f)
    (hpre : f ⁻¹' K ∈ residual X) : K ∈ residual Y := by
  obtain ⟨U,hU,hEq⟩ := hK.residualEq_isOpen
  have hB : ∀ᶠ x in residual X, f x ∈ U := by
    filter_upwards [hpre, bench_preimage_residual hf ho (Filter.eventuallyEq_set.mp hEq)]
      with x hx he
    exact he.mp hx
  have hDense : Dense U := by
    apply dense_iff_inter_open.mpr
    intro V hV hv
    obtain ⟨v,hv⟩ := hv
    obtain ⟨x,rfl⟩ := hs v
    obtain ⟨y,hyV,hyU⟩ := (dense_of_mem_residual hB).inter_open_nonempty
      (f ⁻¹' V) (hV.preimage hf) ⟨x,hv⟩
    exact ⟨f y, hyV, hyU⟩
  filter_upwards [residual_of_dense_open hU hDense, Filter.eventuallyEq_set.mp hEq]
    with p hp he
  exact he.mpr hp

private theorem open_projection {U : Set (BenchCountableFiberRows × Cantor)} (ho : IsOpen U)
    {V : Set Cantor} (hv : IsOpen V) :
    IsOpen {x | ∃ r ∈ V, (x,r) ∈ U} := by
  have heq : {x | ∃ r ∈ V, (x,r) ∈ U} = Prod.fst '' (U ∩ Prod.snd ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨r,hr,hxr⟩
      exact ⟨(x,r),⟨hxr,hr⟩,rfl⟩
    · rintro ⟨⟨x,r⟩,⟨hxr,hr⟩,rfl⟩
      exact ⟨r,hr,hxr⟩
  rw [heq]
  exact isOpenMap_fst _ (ho.inter (hv.preimage continuous_snd))

/-- Countable measurable covers of the single-row slices can be localized
relative to the ambient Borel structure. The covers may depend arbitrarily
on the fixed coordinates. -/
theorem bench_localizeRowCover (P : Set (BenchCountableFiberRows × Cantor)) (hP : MeasurableSet P) (n : ℕ)
    (cover : ∀ x : BenchCountableFiberRows, ∃ V : ℕ → Set Cantor, (∀ i, MeasurableSet (V i)) ∧
      (∀ r : Cantor, ∃ i, r ∈ V i) ∧ ∀ i r t, r ∈ V i → t ∈ V i →
        (Function.update x n r, t) ∈ P) :
    ∀ᶠ x in residual BenchCountableFiberRows, ∃ W : Set Cantor, IsOpen W ∧ x n ∈ W ∧
      ∀ᶠ r in residual Cantor, r ∈ W → (x,r) ∈ P := by
  classical
  let upd : BenchCountableFiberRows × Cantor → BenchCountableFiberRows := fun p => Function.update p.1 n p.2
  have hUpC : Continuous upd := continuous_update n
  have hUpO : IsOpenMap upd := bench_isOpenMap_replaceRow n
  have hUpS : Surjective upd := fun x => ⟨(x,x n), Function.update_eq_self _ _⟩
  obtain ⟨O,hO,hEq⟩ := hP.baireMeasurableSet.residualEq_isOpen
  let U (x : BenchCountableFiberRows) : Set Cantor := {r | (x,r) ∈ O}
  have hU (x : BenchCountableFiberRows) : IsOpen (U x) := hO.preimage (continuous_const.prodMk continuous_id)
  let Good (x : BenchCountableFiberRows) : Prop := ∃ B : countableBasis Cantor, x n ∈ (B : Set Cantor) ∧
    ∀ C : countableBasis Cantor, (C : Set Cantor) ⊆ (B : Set Cantor) →
      ∃ r ∈ (C : Set Cantor), r ∈ U x
  have hGoodMeas : MeasurableSet (setOf Good) := by
    have heq : setOf Good = (⋃ B : countableBasis Cantor,
        {x : BenchCountableFiberRows | x n ∈ (B : Set Cantor)} ∩
      ⋂ C : countableBasis Cantor, ⋂ _ : (C : Set Cantor) ⊆ (B : Set Cantor),
        {x | ∃ r ∈ (C : Set Cantor), (x,r) ∈ O}) := by
      ext x
      simp [Good, U]
    rw [heq]
    refine MeasurableSet.iUnion fun B => (MeasurableSet.preimage
      (isOpen_of_mem_countableBasis B.property).measurableSet (measurable_pi_apply n)).inter ?_
    exact MeasurableSet.iInter fun C => MeasurableSet.iInter fun _ =>
      (open_projection hO (isOpen_of_mem_countableBasis C.property)).measurableSet
  have hGoodPair : ∀ᶠ x in residual BenchCountableFiberRows, ∀ᶠ r in residual Cantor, Good (upd (x,r)) := by
    have hPull := bench_preimage_residual (hUpC.prodMap continuous_id)
      (hUpO.prodMap IsOpenMap.id) (Filter.eventuallyEq_set.mp hEq)
    have hParts := bench_residual_sections (bench_residual_sections hPull)
    filter_upwards [hParts] with x hx
    obtain ⟨A, hAm, hAC, hAP⟩ := cover x
    choose V hVo hVEq using fun i => (hAm i).baireMeasurableSet.residualEq_isOpen
    have hV : ∀ᶠ r in residual Cantor, ∀ i : ℕ, (r ∈ A i ↔ r ∈ V i) :=
      eventually_countable_forall.mpr fun i => Filter.eventuallyEq_set.mp (hVEq i)
    filter_upwards [hV,hx] with r hr hxr
    obtain ⟨y,hy⟩ := hAC r
    have hrV : r ∈ V y := (hr y).mp hy
    obtain ⟨B,hB,hrB,hBV⟩ := (isBasis_countableBasis Cantor).exists_subset_of_mem_open hrV (hVo y)
    refine ⟨⟨B,hB⟩, ?_, ?_⟩
    · simpa [upd] using hrB
    · intro C hCB
      have hEqV : ∀ᶠ t in residual Cantor, t ∈ V y → t ∈ U (upd (x,r)) := by
        filter_upwards [hV,hxr] with t ht ht'
        exact fun h => ht'.mp (hAP y r t hy ((ht y).mpr h))
      obtain ⟨t, htC, ht⟩ := (dense_of_mem_residual hEqV).inter_open_nonempty
        (C : Set Cantor) (isOpen_of_mem_countableBasis C.property)
          (nonempty_of_mem_countableBasis C.property)
      exact ⟨t,htC,ht (hBV (hCB htC))⟩
  have hGood : ∀ᶠ x in residual BenchCountableFiberRows, Good x :=
    residual_of_openSurj hGoodMeas.baireMeasurableSet hUpC hUpO hUpS
      ((residual_sections_iff (hGoodMeas.preimage hUpC.measurable).baireMeasurableSet).mpr hGoodPair)
  have hSections := bench_residual_sections (Filter.eventuallyEq_set.mp hEq)
  filter_upwards [hGood,hSections] with x hx hx'
  obtain ⟨B,hBx,hBx'⟩ := hx
  have hBClose : (B : Set Cantor) ⊆ closure (U x) := by
    intro r hr
    rw [mem_closure_iff]
    intro V hVo hrV
    obtain ⟨C, hC, _, hCsub⟩ := (isBasis_countableBasis Cantor).exists_subset_of_mem_open
      (show r ∈ V ∩ (B : Set Cantor) from ⟨hrV,hr⟩)
      (hVo.inter (isOpen_of_mem_countableBasis B.property))
    obtain ⟨t,htC,htU⟩ := hBx' ⟨C,hC⟩ (hCsub.trans inter_subset_right)
    exact ⟨t,(hCsub htC).1,htU⟩
  have hDense : Dense (interior ((B : Set Cantor)ᶜ) ∪ U x) := by
    apply dense_iff_inter_open.mpr
    intro V hVo hn
    by_cases hVB : (V ∩ (B : Set Cantor)).Nonempty
    · obtain ⟨r,hrV,hrB⟩ := hVB
      have hr := mem_closure_iff.mp (hBClose hrB) V hVo hrV
      obtain ⟨t,htV,htU⟩ := hr
      exact ⟨t,htV,Or.inr htU⟩
    · obtain ⟨r,hr⟩ := hn
      have hsub : V ⊆ (B : Set Cantor)ᶜ := fun t ht hh => hVB ⟨t,ht,hh⟩
      exact ⟨r,hr,Or.inl ((interior_maximal hsub hVo) hr)⟩
  refine ⟨B,isOpen_of_mem_countableBasis B.property,hBx,?_⟩
  filter_upwards [hx',residual_of_dense_open (isOpen_interior.union (hU x)) hDense] with r hr ht
  intro hB
  exact hr.mpr (ht.resolve_left (fun h => interior_subset h hB))

/-- For a map with countable image on every single-row slice, generically
the row can be changed locally while preserving the map's value. -/
theorem bench_countableFiber_rowLocallyConstant
    {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y]
    (g : BenchCountableFiberRows → Y) (hg : Measurable g) (n : ℕ)
    (hc : ∀ x : BenchCountableFiberRows, (range (fun r : Cantor => g (Function.update x n r))).Countable) :
    ∀ᶠ x in residual BenchCountableFiberRows, ∃ W : Set Cantor, IsOpen W ∧ x n ∈ W ∧
      ∀ᶠ r in residual Cantor, r ∈ W → g (Function.update x n r) = g x := by
  let P : Set (BenchCountableFiberRows × Cantor) := {p | g (Function.update p.1 n p.2) = g p.1}
  have hP : MeasurableSet P :=
    measurableSet_eq_fun (hg.comp (continuous_update n).measurable) (hg.comp measurable_fst)
  apply bench_localizeRowCover P hP n
  intro x
  let k (r : Cantor) := g (Function.update x n r)
  letI : Countable (range k) := (hc x).to_subtype
  letI : Nonempty (range k) := ⟨⟨k (fun _ => false), mem_range_self _⟩⟩
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (range k)
  have hk : Measurable k := hg.comp (continuous_const.update n continuous_id).measurable
  refine ⟨fun i => {r | k r = (enum i).val},
    fun i => measurableSet_eq_fun hk measurable_const, ?_, ?_⟩
  · intro r
    obtain ⟨i,hi⟩ := hEnum ⟨k r, mem_range_self r⟩
    exact ⟨i,(congrArg Subtype.val hi).symm⟩
  · intro i r t hr ht
    change g (Function.update (Function.update x n r) n t) = g (Function.update x n r)
    rw [Function.update_idem]
    exact ht.trans hr.symm

end HypersmoothCounterexamples.Comparisons
