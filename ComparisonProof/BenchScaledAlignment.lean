import ComparisonProof.BenchScaledSection
import ComparisonProof.BenchSynchronizedCrops

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- Synchronized scaled crops on a section give actual synchronized ordinary crops on its saturation. -/
theorem synchronized_crops_of_scaled_section {d : ℕ} {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Quadrant d) X] (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (W : Set X) (hWm : MeasurableSet W)
    (hWi : ∀ x y, ScaledActionRel m x y → (x ∈ W ↔ y ∈ W))
    (B : ℕ → W → Quadrant d) (hB : ∀ n, Measurable (B n))
    (hW : ∀ x y : W, ScaledActionRel m x.val y.val →
      ∃ N : ℕ, ∀ n ≥ N, blockScale m (B n x) +ᵥ x.val = blockScale m (B n y) +ᵥ y.val) :
    ∃ C : ℕ → scaledSectionSaturation m W → Quadrant d, (∀ n, Measurable (C n)) ∧
      ∀ x y : scaledSectionSaturation m W, ActionRel (d := d) x.val y.val →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x.val = C n y +ᵥ y.val := by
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
  letI : StandardBorelSpace U := (measurableSet_scaledSectionSaturation m hT hWm).standardBorel
  have pickMeas : Measurable pick :=
    Measurable.find (f := fun n (_ : U) => blockOffsetSite (offset n)) (p := good)
      (fun _ => measurable_const) (fun n => hWm.preimage
        ((hT (blockOffsetSite (offset n))).comp (measurable_subtype_coe (p := (· ∈ U))))) hg
  let A (n : ℕ) (x : U) := blockScale m (B n (select x)) + pick x
  have hA (n : ℕ) : Measurable (A n) :=
    (measurable_of_countable (fun t : Quadrant d × Quadrant d => blockScale m t.1 + t.2)).comp
      (((hB n).comp selectMeas).prodMk pickMeas)
  have state (n : ℕ) (x : U) : (A n x +ᵥ x).val = blockScale m (B n (select x)) +ᵥ (select x).val := by
    change (blockScale m (B n (select x)) + pick x) +ᵥ x.val =
      blockScale m (B n (select x)) +ᵥ (pick x +ᵥ x.val)
    exact add_vadd _ _ _
  have hFinite (x : U) : ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, EventualEq (fun n => A n (a +ᵥ x) +ᵥ (a +ᵥ x))
        (fun n => A n (b +ᵥ x) +ᵥ (b +ᵥ x)) := by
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
    obtain ⟨N,hN⟩ := hW (select w) (select v) same'
    refine ⟨b, Finset.mem_image_of_mem _ (Finset.mem_univ _), N,fun n hn => Subtype.ext ?_⟩
    change (A n w +ᵥ w).val = (A n v +ᵥ v).val
    rw [state,state]
    exact hN n hn
  obtain ⟨C,hC,hSync⟩ := exists_cofinalCrops_of_finite_orbit_refinement hUAct A hA hFinite
  refine ⟨C,hC,?_⟩
  intro x y he
  obtain ⟨N,hN⟩ := hSync x y ((actionMatch x y).mpr he)
  exact ⟨N,fun n hn => congrArg Subtype.val (hN n hn)⟩

end HypersmoothCounterexamples.Comparisons