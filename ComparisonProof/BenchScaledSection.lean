import ComparisonProof.BenchScaledCrops

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

def scaledSectionSaturation {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (m : Quadrant d) (W : Set X) : Set X :=
  {x | ∃ r : BlockOffset m, blockOffsetSite r +ᵥ x ∈ W}

theorem measurableSet_scaledSectionSaturation {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (m : Quadrant d)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) {W : Set X} (hW : MeasurableSet W) :
    MeasurableSet (scaledSectionSaturation m W) := by
  simp only [scaledSectionSaturation, Set.setOf_exists]
  exact MeasurableSet.iUnion fun r => hW.preimage (hT (blockOffsetSite r))

theorem scaledSectionSaturation_invariant {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (m : Quadrant d) (hm : ∀ i, 0 < m i) (W : Set X)
    (hW : ∀ x y, ScaledActionRel m x y → (x ∈ W ↔ y ∈ W))
    {x y : X} (h : ActionRel (d := d) x y) :
    x ∈ scaledSectionSaturation m W ↔ y ∈ scaledSectionSaturation m W := by
  have dir {x y : X} (h : ActionRel (d := d) x y) :
      x ∈ scaledSectionSaturation m W → y ∈ scaledSectionSaturation m W := by
    rintro ⟨r,hr⟩
    obtain ⟨a,b,he⟩ := h
    let c := blockScale m a + blockOffsetSite r
    have hc : a ≤ c := fun i => by
      change a i ≤ m i * a i + (r i).val
      exact (Nat.le_mul_of_pos_left _ (hm i)).trans (Nat.le_add_right _ _)
    let t := c - a
    have ht : t + a = c := by rw [add_comm]; exact quadrant_add_sub_of_le hc
    let z := t+b
    let r' := blockMod m hm z
    refine ⟨r', (hW _ _ ?_).mp hr⟩
    refine ⟨a, blockDiv m z, ?_⟩
    rw [← add_vadd, ← add_vadd, block_div_mod m hm z]
    change c +ᵥ x = (t+b) +ᵥ y
    rw [← ht, add_vadd, add_vadd, he]
  exact ⟨dir h, dir (by obtain ⟨a,b,e⟩ := h; exact ⟨b,a,e.symm⟩)⟩

/-- Hypersmoothness on a scaled-invariant section extends to its ordinary saturation. -/
theorem hypersmooth_of_scaled_section {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (W : Set X) (hWm : MeasurableSet W)
    (hWi : ∀ x y, ScaledActionRel m x y → (x ∈ W ↔ y ∈ W))
    (hW : Hypersmooth (fun x y : W => ScaledActionRel m x.val y.val)) :
    Hypersmooth (fun x y : scaledSectionSaturation m W => ActionRel (d := d) x.val y.val) := by
  classical
  let U := scaledSectionSaturation m W
  have hU (a : Quadrant d) (x : U) : a +ᵥ x.val ∈ U :=
    (scaledSectionSaturation_invariant m hm W hWi
      (show ActionRel (d := d) x.val (a +ᵥ x.val) from ⟨a,0,by rw [zero_vadd]⟩)).mp x.property
  letI : AddAction (Quadrant d) U := {
    vadd a x := ⟨a +ᵥ x.val,hU a x⟩
    zero_vadd x := Subtype.ext (zero_vadd _ _)
    add_vadd a b x := Subtype.ext (add_vadd _ _ _) }
  have hUAct (a : Quadrant d) : Measurable (fun x : U => a +ᵥ x) :=
    ((hT a).comp measurable_subtype_coe).subtype_mk
  have actionMatch (x y : U) :
      ActionRel (d := d) x y ↔ ActionRel (d := d) x.val y.val := by
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,congrArg Subtype.val e⟩
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,Subtype.ext e⟩
  haveI : Nonempty (BlockOffset m) := ⟨fun i => ⟨0,hm i⟩⟩
  obtain ⟨enumerate,hEnumerate⟩ := exists_surjective_nat (BlockOffset m)
  let offset : ℕ → BlockOffset m
    | 0 => fun i => ⟨0,hm i⟩
    | n+1 => enumerate n
  have hoff : blockOffsetSite (offset 0) = (0 : Quadrant d) := rfl
  let good (n : ℕ) (x : U) := blockOffsetSite (offset n) +ᵥ x.val ∈ W
  have hg (x : U) : ∃ n, good n x := by
    obtain ⟨r,hr⟩ := x.property
    obtain ⟨n,rfl⟩ := hEnumerate r
    exact ⟨n+1,hr⟩
  let pick (x : U) := blockOffsetSite (offset (Nat.find (hg x)))
  let select (x : U) : W := ⟨pick x +ᵥ x.val, Nat.find_spec (hg x)⟩
  have selectMeas : Measurable select := by
    apply Measurable.subtype_mk
    have hM (n : ℕ) : Measurable (fun x : U => blockOffsetSite (offset n) +ᵥ x.val) :=
      (hT _).comp measurable_subtype_coe
    exact Measurable.find (f := fun n x => blockOffsetSite (offset n) +ᵥ x.val) (p := good)
      hM (fun n => hWm.preimage (hM n)) hg
  have select_eq (x : U) (hx : x.val ∈ W) : (select x).val = x.val := by
    have e : Nat.find (hg x) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hg x)
      (show good 0 x by simpa only [good, hoff, zero_vadd] using hx))
    change blockOffsetSite (offset (Nat.find (hg x))) +ᵥ x.val = x.val
    rw [e, hoff, zero_vadd]
  obtain ⟨g,hgm,hgr⟩ := bench_hypersmooth_iff_borelReducible_E1.mp hW
  have power : Hypersmooth (ActionRel (d := d) (X := U)) := by
    apply bench_commonFuture_of_finite_orbit_refinement hUAct (g ∘ select) (hgm.comp selectMeas)
    · intro x y h
      obtain ⟨a,b,e⟩ := (hgr _ _).mpr h
      apply (actionMatch x y).mpr
      refine ⟨blockScale m a + pick x,blockScale m b + pick y,?_⟩
      simpa only [add_vadd] using e
    · intro x
      let R : Finset (Quadrant d) := Finset.univ.image (blockOffsetSite (m := m))
      refine ⟨R,fun a => ?_⟩
      let w := a +ᵥ x
      let z := pick w + a
      let b := blockOffsetSite (blockMod m hm z)
      let v := b +ᵥ x
      have same : ScaledActionRel m (select w).val v.val := by
        refine ⟨0,blockDiv m z,?_⟩
        rw [blockScale_zero, zero_vadd]
        change pick w +ᵥ (a +ᵥ x.val) = blockScale m (blockDiv m z) +ᵥ (b +ᵥ x.val)
        rw [← add_vadd, ← add_vadd, block_div_mod m hm z]
      have vW : v.val ∈ W := (hWi _ _ same).mp (select w).property
      have same' : ScaledActionRel m (select w).val (select v).val := by
        rw [select_eq v vW]
        exact same
      exact ⟨b, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hgr _ _).mp same'⟩
  exact hypersmooth_of_borelReducible ⟨id, measurable_id, fun x y => (actionMatch x y).symm⟩ power

end HypersmoothCounterexamples.Comparisons
