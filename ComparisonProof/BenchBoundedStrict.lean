import ComparisonProof.BenchTailPerturb
import ComparisonProof.BenchBoundedShift
import ComparisonProof.BenchActionJumps

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private def SmallTail (I : Finset ℕ) (s : ℕ →₀ ℚ) : Prop :=
  VanishesOn I s ∧ ∀ i, |rationalVector s i| ≤ 1

private theorem overlap_open {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i)
    {s : ℕ →₀ ℚ} (hs : SmallTail I s) :
    ∃ V : Set UnitCube, IsOpen V ∧ V.Nonempty ∧
      ∀ h ∈ V, ∃ h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          cubeVector h = rationalVector s + cubeVector h' := by
  classical
  let V : Set UnitCube := Set.pi (↑I) W ∩
    ⋂ i ∈ s.support, {h | (h i).val - rationalVector s i ∈ Set.Ioo (-1 : ℝ) 1}
  have hVo : IsOpen V := (isOpen_set_pi I.finite_toSet (fun i _ => hW i)).inter
    (isOpen_biInter_finset fun i _ =>
      isOpen_Ioo.preimage (((continuous_apply i).comp continuous_cubeVector).sub continuous_const))
  have hS (i : ℕ) : -1 ≤ rationalVector s i ∧ rationalVector s i ≤ 1 :=
    abs_le.mp (hs.2 i)
  let h : UnitCube := fun i =>
    if i ∈ I then h₀ i else ⟨rationalVector s i / 2, by
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩⟩
  have hMem : h ∈ V := by
    constructor
    · intro i hi
      have hI := Finset.mem_coe.mp hi
      simpa [h, hI] using hh₀ i
    · simp only [mem_iInter, mem_setOf_eq]
      intro i hi
      have hI : i ∉ I := fun hm => (Finsupp.mem_support_iff.mp hi) (hs.1 i hm)
      rw [show (h i).val = rationalVector s i / 2 by simp [h, hI]]
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩
  refine ⟨V, hVo, ⟨h, hMem⟩, ?_⟩
  intro g hg
  have hgI (i : ℕ) : (g i).val - rationalVector s i ∈ Set.Icc (-1 : ℝ) 1 := by
    by_cases hi : i ∈ s.support
    · have hop := mem_iInter.mp (mem_iInter.mp hg.2 i) hi
      exact ⟨hop.1.le, hop.2.le⟩
    · simp [rationalVector, Finsupp.notMem_support_iff.mp hi, (g i).property]
  let g' : UnitCube := fun i => ⟨(g i).val - rationalVector s i, hgI i⟩
  refine ⟨g', hg.1, ?_, ?_⟩
  · intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : g' i = g i := Subtype.ext (by simp [g', rationalVector, hs.1 i hi'])
    exact heq ▸ hg.1 i hi
  · funext i
    change (g i).val = rationalVector s i + ((g i).val - rationalVector s i)
    ring

private theorem generic_overlap {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i) {D : Set RealSeq} (hD : D ∈ residual RealSeq) :
    ∀ᶠ x in residual RealSeq, ∀ s : ℕ →₀ ℚ, SmallTail I s →
      ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          x + cubeVector h ∈ D ∧ cubeVector h = rationalVector s + cubeVector h' := by
  letI : BaireSpace UnitCube := bench_unitCube_baire
  apply eventually_countable_forall.mpr
  intro s
  by_cases hs : SmallTail I s
  · obtain ⟨V, hVo, hVn, hV⟩ := overlap_open hW hh₀ hs
    have hSec : ∀ᶠ x in residual RealSeq,
        ∀ᶠ h in residual UnitCube, x + cubeVector h ∈ D :=
      bench_residual_sections
        (bench_preimage_residual continuous_cubeEndpoint isOpenMap_cubeEndpoint hD)
    filter_upwards [hSec] with x hx _
    obtain ⟨h, hhV, hhD⟩ := (dense_of_mem_residual hx).inter_open_nonempty V hVo hVn
    obtain ⟨h', hW₁, hW₂, heq⟩ := hV h hhV
    exact ⟨h, h', hW₁, hW₂, hhD, heq⟩
  · exact Filter.Eventually.of_forall (fun _ h => (hs h).elim)

/-- Bounded differences cannot reduce to the finite-dimensional quadrant
shift. A fixed crop equation forces the same crop on a whole rational
tail of a generic input, then on its real closure within the continuity
domain. That closure contains sequences at unbounded distance. -/
theorem bench_boundedDifference_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible BoundedDifference (ShiftRel d Cantor) := by
  classical
  rintro ⟨f, hf, hred⟩
  obtain ⟨D, hDG, hDd, hDf⟩ := bench_measurable_continuousOn_denseGdelta f hf
  have hD : D ∈ residual RealSeq := residual_of_dense_Gδ hDG hDd
  obtain ⟨U, V, x₀, h₀, a, b, hUo, hU₀, hVo, hV₀, hRect⟩ :=
    bench_cube_crop_rectangle f (fun x y => (hred x y).mp) hDG hDd hDf
  obtain ⟨I, W, hWo, hW₀, hWV⟩ := bench_open_cylinder hVo hV₀
  obtain ⟨J, Q, hQo, hQ₀, hQU⟩ := bench_open_cylinder hUo hU₀
  let K := I ∪ J
  have hGO := generic_overlap (I := I) hWo hW₀ hD
  have translated : ∀ᶠ x in residual RealSeq, ∀ t : ℕ →₀ ℚ,
      (x + rationalVector t ∈ D) ∧
      (∀ s : ℕ →₀ ℚ, SmallTail I s → ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          (x + rationalVector t) + cubeVector h ∈ D ∧
            cubeVector h = rationalVector s + cubeVector h') := by
    apply eventually_countable_forall.mpr
    intro t
    let e := Homeomorph.addRight (rationalVector t)
    exact bench_preimage_residual e.continuous e.isOpenMap (Filter.Eventually.and hD hGO)
  have hSplice : ∀ᶠ x in residual RealSeq,
      ∀ᶠ y in residual RealSeq, spliceTail K x y ∈ D :=
    bench_residual_sections (bench_preimage_residual
      (continuous_spliceTail K) (isOpenMap_spliceTail K) hD)
  let U' := Set.pi (↑J) Q
  have hU'o : IsOpen U' := isOpen_set_pi J.finite_toSet (fun i _ => hQo i)
  have hU'n : U'.Nonempty := ⟨x₀, fun i _ => hQ₀ i⟩
  obtain ⟨x, hxU, hxT, hxS⟩ :=
    (dense_of_mem_residual (translated.and hSplice)).inter_open_nonempty U' hU'o hU'n
  have hxD : x ∈ D := by simpa [rationalVector_zero] using (hxT 0).1
  have stay {t : ℕ →₀ ℚ} (ht : VanishesOn K t) : x + rationalVector t ∈ U := by
    apply hQU
    intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : (x + rationalVector t) i = x i := by
      simp [rationalVector, ht i (Finset.mem_union_right I hi')]
    rw [heq]
    exact hxU i hi
  have oneStep (t s : ℕ →₀ ℚ) (ht : VanishesOn K t) (hs : SmallTail K s) :
      forward a (f (x + rationalVector t)) =
        forward a (f (x + rationalVector (t + s))) := by
    have hsI : SmallTail I s :=
      ⟨fun i hi => hs.1 i (Finset.mem_union_left J hi), hs.2⟩
    obtain ⟨h, h', hhV, hh'V, hhD, heq⟩ := (hxT t).2 s hsI
    have hts : VanishesOn K (t + s) := by
      intro i hi
      simp [ht i hi, hs.1 i hi]
    have hEq : (x + rationalVector t) + cubeVector h =
        (x + rationalVector (t + s)) + cubeVector h' := by
      rw [heq, rationalVector_add]
      ac_rfl
    have hh'D : (x + rationalVector (t + s)) + cubeVector h' ∈ D := hEq ▸ hhD
    rw [hRect _ (stay ht) _ (hWV hhV) (hxT t).1 hhD,
      hRect _ (stay hts) _ (hWV hh'V) (hxT (t + s)).1 hh'D, hEq]
  have tailEqual (q : ℕ →₀ ℚ) (hq : VanishesOn K q) :
      forward a (f x) = forward a (f (x + rationalVector q)) := by
    obtain ⟨s, n, hs, hSmall, rfl⟩ := bench_rational_small_steps hq
    clear hq
    induction n with
    | zero => simp [rationalVector_zero]
    | succ n ih =>
      rw [succ_nsmul]
      exact ih.trans (oneStep _ _ (vanishesOn_nsmul hs n) ⟨hs, hSmall⟩)
  obtain ⟨y, hyD, hyFar⟩ := (dense_of_mem_residual
    (hxS.and (bench_tail_generically_unbounded K x))).nonempty
  let z := spliceTail K x y
  have hzD : z ∈ D := hyD
  have hzFar : ¬ BoundedDifference x z := hyFar
  have hClose : z ∈ closure {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} :=
    bench_rational_tail_closure K x z (fun i hi => by simp [z, spliceTail, hi])
  have hfClosed : IsClosed {z' : D | forward a (f z'.val) = forward a (f x)} :=
    isClosed_eq ((forward_continuous a).comp
      (continuousOn_iff_continuous_restrict.mp hDf)) continuous_const
  obtain ⟨B, hB, hBEq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hfClosed
  have hSub : {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} ⊆ B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Set.ext_iff.mp hBEq (⟨x + rationalVector q, (hxT q).1⟩ : D)).mpr
      (tailEqual q hq).symm
  have hzB := (closure_minimal hSub hB) hClose
  exact hzFar ((hred x z).mpr ⟨a, a,
    ((Set.ext_iff.mp hBEq (⟨z, hzD⟩ : D)).mp hzB).symm⟩)

theorem commonFutureBenchmarkBounds
    (d : ℕ) (hd : 2 ≤ d)
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference ∧
      ¬ BorelReducible E3 (ActionRel (d := d) (X := X)) := by
  obtain ⟨hBJ, hFS⟩ := bench_action_jump_strict hd hT
  exact ⟨hBJ, hFS, ⟨bench_action_borelReducible_boundedDifference hT,
    fun h => bench_boundedDifference_not_borelReducible_shift d (h.trans (bench_actionRel_cantor hT))⟩,
    bench_e3_not_borelReducible_action hT⟩

end HypersmoothCounterexamples.Comparisons
