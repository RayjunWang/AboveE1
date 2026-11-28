import ComparisonProof.BenchE3

set_option autoImplicit false

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

theorem bench_open_cylinder {α : ℕ → Type*} [∀ i, TopologicalSpace (α i)]
    {U : Set (∀ i, α i)} {x : ∀ i, α i} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (I : Finset ℕ) (W : ∀ i, Set (α i)),
      (∀ i, IsOpen (W i)) ∧ (∀ i, x i ∈ W i) ∧ Set.pi (↑I) W ⊆ U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I, V, hv, hVU⟩ := h
  choose W hWV hWo hWx using fun i => mem_nhds_iff.mp (hv i)
  exact ⟨I, W, hWo, hWx, fun y hy => hVU (fun i hi => hWV i (hy i hi))⟩

private theorem open_exists_mem_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (hU : IsOpen U) {V : Set Y} (hV : IsOpen V) :
    IsOpen {x | ∃ y ∈ V, (x, y) ∈ U} := by
  have heq : {x | ∃ y ∈ V, (x, y) ∈ U} = Prod.fst '' (U ∩ Prod.snd ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(x, y), ⟨hxy, hy⟩, rfl⟩
    · rintro ⟨⟨z, y⟩, ⟨hzy, hy⟩, rfl⟩
      exact ⟨y, hy, hzy⟩
  rw [heq]
  exact isOpenMap_fst _ (hU.inter (hV.preimage continuous_snd))

private theorem dense_exists_mem_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (hU : Dense U) {V : Set Y} (hVo : IsOpen V) (hV : V.Nonempty) :
    Dense {x | ∃ y ∈ V, (x, y) ∈ U} := by
  refine dense_iff_inter_open.mpr ?_
  intro W hWo hW
  obtain ⟨x, hx⟩ := hW
  obtain ⟨y, hy⟩ := hV
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ :=
    hU.inter_open_nonempty (W ×ˢ V) (hWo.prod hVo) ⟨(x, y), hx, hy⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Kuratowski–Ulam in the direction used for sections of a residual set. -/
theorem bench_residual_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {P : X × Y → Prop} (hP : ∀ᶠ p in residual (X × Y), P p) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P (x, y) := by
  classical
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp hP
  letI : Countable S := hSc.to_subtype
  have hAll : ∀ᶠ x in residual X, ∀ U : S, ∀ B : countableBasis Y,
      ∃ y ∈ (B : Set Y), (x, y) ∈ (U : Set (X × Y)) := by
    apply eventually_countable_forall.mpr
    intro U
    apply eventually_countable_forall.mpr
    intro B
    exact residual_of_dense_open
      (open_exists_mem_pair (hSo U U.property)
        (isOpen_of_mem_countableBasis B.property))
      (dense_exists_mem_pair (hSd U U.property)
        (isOpen_of_mem_countableBasis B.property)
        (nonempty_of_mem_countableBasis B.property))
  filter_upwards [hAll] with x hx
  have hFiber (U : S) : {y : Y | (x, y) ∈ (U : Set (X × Y))} ∈ residual Y := by
    apply residual_of_dense_open
    · exact (hSo U U.property).preimage (continuous_const.prodMk continuous_id)
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hyV⟩ := hVn
      obtain ⟨B, hB, _hyB, hBV⟩ :=
        (isBasis_countableBasis Y).exists_subset_of_mem_open hyV hVo
      obtain ⟨z, hzB, hzx⟩ := hx U ⟨B, hB⟩
      exact ⟨z, hBV hzB, hzx⟩
  have hAllFiber : ∀ᶠ y in residual Y, ∀ U : S, (x, y) ∈ (U : Set (X × Y)) :=
    eventually_countable_forall.mpr hFiber
  filter_upwards [hAllFiber] with y hy
  exact hS (by intro U hU; exact hy ⟨U, hU⟩)

theorem bench_preimage_residual {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hOpen : IsOpenMap f)
    {P : Y → Prop} (hP : ∀ᶠ y in residual Y, P y) :
    ∀ᶠ x in residual X, P (f x) := by
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp hP
  letI : Countable S := hSc.to_subtype
  have hAll : ∀ᶠ x in residual X, ∀ U : S, f x ∈ (U : Set Y) :=
    eventually_countable_forall.mpr fun U =>
      residual_of_dense_open ((hSo U U.property).preimage hf)
        ((hSd U U.property).preimage hOpen)
  exact hAll.mono fun x hx => hS (by intro U hU; exact hx ⟨U, hU⟩)

end HypersmoothCounterexamples.Comparisons
