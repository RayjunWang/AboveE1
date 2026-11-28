import ComparisonProof.BenchFoundations
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable

set_option autoImplicit false

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

/-! The product of countably many binary eventual-equality relations cannot be
covered by countably many closed relations after restriction to a dense Gdelta. -/

theorem bench_measurable_continuousOn_denseGdelta
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (f : X → Y) (hf : Measurable f) :
    ∃ D : Set X, IsGδ D ∧ Dense D ∧ ContinuousOn f D := by
  classical
  have hB (B : countableBasis Y) :
      BaireMeasurableSet (f ⁻¹' (B : Set Y)) :=
    (hf (isOpen_of_mem_countableBasis B.property).measurableSet).baireMeasurableSet
  choose U hU hEq using fun B : countableBasis Y => (hB B).residualEq_isOpen
  have hAll : ∀ᶠ x in residual X, ∀ B : countableBasis Y,
      f x ∈ (B : Set Y) ↔ x ∈ U B :=
    eventually_countable_forall.2 fun B => Filter.eventuallyEq_set.mp (hEq B)
  obtain ⟨D, hDG, hDd, hD⟩ := eventually_residual.mp hAll
  refine ⟨D, hDG, hDd, (isBasis_countableBasis Y).continuousOn_iff.mpr ?_⟩
  intro B hB
  refine ⟨U ⟨B, hB⟩, hU _, ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hxD⟩
    exact ⟨(hD x hxD ⟨B, hB⟩).mp hxB, hxD⟩
  · rintro ⟨hxU, hxD⟩
    exact ⟨(hD x hxD ⟨B, hB⟩).mpr hxU, hxD⟩

private abbrev BinaryRows := ℕ → Cantor

private def finiteFlip (n : ℕ) : Cantor :=
  fun j => decide (j ∈ (Encodable.decode (α := Finset ℕ) n).getD ∅)

private theorem denseRange_finiteFlip : DenseRange finiteFlip := by
  classical
  intro b
  rw [mem_closure_iff]
  intro U hU hb
  obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (hU.mem_nhds hb)
    (fun _ : ℕ => false)
  let S : Finset ℕ := I.filter (fun j => b j = true)
  have hh : finiteFlip (Encodable.encode S) = I.piecewise b (fun _ => false) := by
    funext j
    unfold finiteFlip
    rw [Encodable.encodek]
    by_cases hj : j ∈ I
    · simp [Finset.piecewise, hj, S]
    · simp [Finset.piecewise, hj, S]
  exact ⟨finiteFlip (Encodable.encode S), hh ▸ hI, ⟨_, rfl⟩⟩

private def finiteFlips (c : ℕ → ℕ) : BinaryRows := fun i => finiteFlip (c i)

private theorem continuous_finiteFlips : Continuous finiteFlips :=
  continuous_pi (fun i => (continuous_of_discreteTopology (f := finiteFlip)).comp
    (continuous_apply i))

private def flipRows (b x : BinaryRows) : BinaryRows :=
  fun i j => (b i j).xor (x i j)

private theorem continuous_flipRows : Continuous (fun p : BinaryRows × BinaryRows =>
    flipRows p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have ha : Continuous (fun p : BinaryRows × BinaryRows => p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hb : Continuous (fun p : BinaryRows × BinaryRows => p.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1.xor p.2)).comp
    (ha.prodMk hb)

private theorem flipRows_flipRows (b x : BinaryRows) : flipRows b (flipRows b x) = x := by
  funext i j
  change (b i j).xor ((b i j).xor (x i j)) = x i j
  cases b i j <;> cases x i j <;> rfl

private theorem flipRows_eq_iff (b x : BinaryRows) (i j : ℕ) :
    x i j = flipRows b x i j ↔ b i j = false := by
  unfold flipRows
  cases b i j <;> cases x i j <;> decide

private def flipPair (c x : BinaryRows) : BinaryRows × BinaryRows := (x, flipRows c x)

private theorem continuous_flipPair : Continuous (fun p : BinaryRows × BinaryRows =>
    flipPair p.1 p.2) :=
  continuous_snd.prodMk continuous_flipRows

private def flipPairHomeomorph {H : Type*} [TopologicalSpace H]
    (c : H → BinaryRows) (hc : Continuous c) : (H × BinaryRows) ≃ₜ (H × BinaryRows) where
  toFun p := (p.1, flipRows (c p.1) p.2)
  invFun p := (p.1, flipRows (c p.1) p.2)
  left_inv p := Prod.ext rfl (flipRows_flipRows (c p.1) p.2)
  right_inv p := Prod.ext rfl (flipRows_flipRows (c p.1) p.2)
  continuous_toFun := continuous_fst.prodMk
    (continuous_flipRows.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_flipRows.comp ((hc.comp continuous_fst).prodMk continuous_snd))

private def flipHomeomorph (b : BinaryRows) : BinaryRows ≃ₜ BinaryRows where
  toFun := flipRows b
  invFun := flipRows b
  left_inv := flipRows_flipRows b
  right_inv := flipRows_flipRows b
  continuous_toFun := continuous_flipRows.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_flipRows.comp (continuous_const.prodMk continuous_id)

private theorem e3_flipPair (c : ℕ → ℕ) (x : BinaryRows) :
    E3 x (flipRows (finiteFlips c) x) := by
  intro i
  let S := (Encodable.decode (α := Finset ℕ) (c i)).getD ∅
  refine ⟨S.sup id + 1, fun j hj => (flipRows_eq_iff _ _ _ _).mpr ?_⟩
  change decide (j ∈ S) = false
  have hn : j ∉ S := fun hmem => by
    have hj' : j ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  simp [hn]

private theorem finiteFlips_boundary {U : Set (ℕ → ℕ)} {c : ℕ → ℕ}
    (hU : U ∈ 𝓝 c) :
    ∃ b ∈ closure (finiteFlips '' U), ∀ x, ¬ E3 x (flipRows b x) := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, W, hW, hWU⟩ := hU
  let b : BinaryRows := I.piecewise (finiteFlips c) (fun _ _ => true)
  refine ⟨b, ?_, ?_⟩
  · rw [mem_closure_iff]
    intro V hVo hbV
    have hx := hVo.mem_nhds hbV
    rw [nhds_pi, Filter.mem_pi'] at hx
    obtain ⟨J, Z, hZ, hZV⟩ := hx
    have hrow (i : ℕ) : ∃ n : ℕ, i ∈ J → finiteFlip n ∈ Z i := by
      by_cases hi : i ∈ J
      · obtain ⟨V', hV'Z, hV'o, hV'b⟩ := mem_nhds_iff.mp (hZ i)
        obtain ⟨y, hy, ⟨n, hny⟩⟩ :=
          (show Dense (Set.range finiteFlip) from denseRange_finiteFlip).inter_open_nonempty
            V' hV'o ⟨b i, hV'b⟩
        exact ⟨n, fun _ => by simpa [hny] using hV'Z hy⟩
      · exact ⟨0, fun h => False.elim (hi h)⟩
    choose g hg using hrow
    let z := I.piecewise c g
    have hzU : z ∈ U := hWU (by
      intro i hi
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      simpa [z, Finset.piecewise, hi'] using mem_of_mem_nhds (hW i))
    have hzV : finiteFlips z ∈ V := hZV (by
      intro i hi
      by_cases hI : i ∈ I
      · simpa [b, z, finiteFlips, Finset.piecewise, hI] using mem_of_mem_nhds (hZ i)
      · simpa [z, finiteFlips, Finset.piecewise, hI] using hg i hi)
    exact ⟨_, hzV, ⟨z, hzU, rfl⟩⟩
  · intro x h
    let i := I.sup id + 1
    have hi : i ∉ I := fun hmem => by
      have hh : i ≤ I.sup id := Finset.le_sup (f := id) hmem
      omega
    obtain ⟨k, hk⟩ := h i
    have hh := (flipRows_eq_iff b x i k).mp (hk k le_rfl)
    simp [b, hi] at hh

theorem bench_e3_no_denseGdelta_closed_cover {D : Set BinaryRows}
    (hDG : IsGδ D) (hDd : Dense D) {ι : Type*} [Countable ι]
    (C : ι → Set (BinaryRows × BinaryRows)) (hC : ∀ i, IsClosed (C i))
    (hcover : ∀ x ∈ D, ∀ y ∈ D, E3 x y ↔ ∃ i, (x, y) ∈ C i) : False := by
  let A := ℕ → ℕ
  let e := flipPairHomeomorph finiteFlips continuous_finiteFlips
  let D' : Set (A × BinaryRows) := Prod.snd ⁻¹' D ∩ e ⁻¹' (Prod.snd ⁻¹' D)
  have hDG₀ : IsGδ ((Prod.snd : A × BinaryRows → BinaryRows) ⁻¹' D) :=
    isGδ_induced continuous_snd hDG
  have hDG' : IsGδ D' := hDG₀.inter (isGδ_induced e.continuous hDG₀)
  have hDd₀ : Dense ((Prod.snd : A × BinaryRows → BinaryRows) ⁻¹' D) :=
    hDd.preimage isOpenMap_snd
  have hDd' : Dense D' :=
    Dense.inter_of_Gδ hDG₀ (isGδ_induced e.continuous hDG₀)
      hDd₀ (hDd₀.preimage e.isOpenMap)
  let pullback : A × BinaryRows → BinaryRows × BinaryRows :=
    fun p => flipPair (finiteFlips p.1) p.2
  have hPullback : Continuous pullback := continuous_flipPair.comp
    ((continuous_finiteFlips.comp continuous_fst).prodMk continuous_snd)
  have hCover' : D' ⊆ ⋃ i, pullback ⁻¹' C i := by
    intro p hp
    obtain ⟨i, hi⟩ := (hcover p.2 hp.1 _ hp.2).mp (e3_flipPair p.1 p.2)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨p, hp⟩ := (hDG'.dense_iUnion_interior_of_closed hDd'
    (fun i => (hC i).preimage hPullback) hCover').nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨U, V, hUo, hpU, hVo, hpV, hUV⟩ :=
    mem_nhds_prod_iff'.mp (isOpen_interior.mem_nhds hi)
  obtain ⟨b, hb, hbBad⟩ := finiteFlips_boundary (hUo.mem_nhds hpU)
  have hxDense : Dense (D ∩ (flipHomeomorph b) ⁻¹' D) :=
    Dense.inter_of_Gδ hDG (isGδ_induced (flipHomeomorph b).continuous hDG) hDd
      (hDd.preimage (flipHomeomorph b).isOpenMap)
  obtain ⟨x, hxV, hx⟩ := hxDense.inter_open_nonempty V hVo ⟨p.2, hpV⟩
  have hClosed : IsClosed ((fun c => flipPair c x) ⁻¹' C i) :=
    (hC i).preimage (continuous_flipPair.comp (continuous_id.prodMk continuous_const))
  have hSub : finiteFlips '' U ⊆ (fun c => flipPair c x) ⁻¹' C i := by
    rintro _ ⟨c, hc, rfl⟩
    have hInside : (c, x) ∈ interior (pullback ⁻¹' C i) :=
      hUV (show (c, x) ∈ U ×ˢ V from ⟨hc, hxV⟩)
    exact (interior_subset hInside : (c, x) ∈ pullback ⁻¹' C i)
  have hMem : (x, flipRows b x) ∈ C i :=
    (closure_minimal hSub hClosed) hb
  exact hbBad x ((hcover x hx.1 _ hx.2).mpr ⟨i, hMem⟩)

/-- No commuting finite family of Borel maps can have a common-future relation
above the countable power of binary eventual equality. -/
theorem bench_e3_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible E3 (ShiftRel d Cantor) := by
  rintro ⟨f, hf, hred⟩
  obtain ⟨D, hDG, hDd, hDc⟩ := bench_measurable_continuousOn_denseGdelta f hf
  let fD : D → Quadrant d → Cantor := fun x => f x.val
  have hfD : Continuous fD := continuousOn_iff_continuous_restrict.mp hDc
  let W := Quadrant d × Quadrant d
  let κ : D × D → BinaryRows × BinaryRows := Prod.map Subtype.val Subtype.val
  have hκ : Topology.IsInducing κ :=
    IsInducing.prodMap IsInducing.subtypeVal IsInducing.subtypeVal
  have closedKernel (a b : Quadrant d) : IsClosed
      {p : D × D | forward a (fD p.1) = forward b (fD p.2)} := by
    have hc (v : Quadrant d) : Continuous (forward (A := Cantor) v) :=
      continuous_pi (fun i => continuous_apply (i + v))
    exact isClosed_eq ((hc a).comp (hfD.comp continuous_fst))
      ((hc b).comp (hfD.comp continuous_snd))
  choose C hC hCeq using fun w : W => hκ.isClosed_iff.mp (closedKernel w.1 w.2)
  apply bench_e3_no_denseGdelta_closed_cover hDG hDd C hC
  intro x hx y hy
  have hmem (a b : Quadrant d) :
      (x, y) ∈ C (a, b) ↔ forward a (f x) = forward b (f y) :=
    Set.ext_iff.mp (hCeq (a, b)) (⟨x, hx⟩, ⟨y, hy⟩)
  exact (hred x y).trans ⟨fun ⟨a, b, h⟩ => ⟨(a, b), (hmem a b).mpr h⟩,
    fun ⟨⟨a, b⟩, h⟩ => ⟨a, b, (hmem a b).mp h⟩⟩

theorem bench_e3_not_borelReducible_action {d : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    ¬ BorelReducible E3 (ActionRel (d := d) (X := X)) :=
  fun h => bench_e3_not_borelReducible_shift d (h.trans (bench_actionRel_cantor hT))

end HypersmoothCounterexamples.Comparisons
