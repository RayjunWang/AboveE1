import ComparisonProof.BenchPlanarBlocks
import ComparisonProof.BenchScaledSection
import ComparisonProof.BenchPlanarBasics

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- On the complement of an invariant hypersmooth part, the indicated directed shift admits a finite palette. -/
def UnitDirectionDichotomy (A : Type u) [MeasurableSpace A] (p q : Quadrant 2) : Prop :=
  ∃ W : Set (FreeArray 2 A), MeasurableSet W ∧
    (∀ x y, FreeShiftRel 2 A x y → (x ∈ W ↔ y ∈ W)) ∧
    Hypersmooth (fun x y : W => FreeShiftRel 2 A x.val y.val) ∧
    ∃ k : ℕ, ∃ color : ↥(Wᶜ) → Fin k, Measurable color ∧
      ∀ x y : ↥(Wᶜ), forward p x.val.val = forward q y.val.val → color x ≠ color y

theorem freeTranslates_forward {d : ℕ} {A : Type u} (a : Quadrant d)
    {x : Quadrant d → A} (h : HasFreeTranslates x) : HasFreeTranslates (forward a x) := by
  apply (periodGroup_eq_bot_iff _).mp
  rw [periodGroup_forward]
  exact (periodGroup_eq_bot_iff _).mpr h

theorem hasFreeTranslates_blockName {d : ℕ} {A : Type u} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    {x : Quadrant d → A} (h : HasFreeTranslates x) : HasFreeTranslates (blockName m x) := by
  intro a b e
  have hEq := h ((blockName_scaled_match m hm a b x x).mpr e)
  funext i
  have hr := congrFun hEq i
  change m i * a i = m i * b i at hr
  exact Nat.eq_of_mul_eq_mul_left (hm i) hr

def freeBlockName {d : ℕ} {A : Type u} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (x : FreeArray d A) : FreeArray d (BlockAlphabet m A) :=
  ⟨blockName m x.val, hasFreeTranslates_blockName m hm x.property⟩

theorem measurable_freeBlockName {d : ℕ} {A : Type u} [MeasurableSpace A]
    (m : Quadrant d) (hm : ∀ i, 0 < m i) :
    Measurable (freeBlockName (A := A) m hm) :=
  ((measurable_blockName m).comp measurable_subtype_coe).subtype_mk

theorem directionUnits_bounds {d : ℕ} (h : Fin d → ℤ) (i : Fin d) :
    directionPositiveUnit h i ≤ 1 ∧ directionNegativeUnit h i ≤ 1 ∧
      (directionPositiveUnit h i = 0 ∨ directionNegativeUnit h i = 0) := by
  unfold directionPositiveUnit directionNegativeUnit
  by_cases hp : 0 < h i
  · have hn : ¬ h i < 0 := not_lt_of_ge hp.le
    simp [hp,hn]
  · by_cases hn : h i < 0 <;> simp [hp,hn]

theorem directionUnits_ne {d : ℕ} {h : Fin d → ℤ} (hn : h ≠ 0) :
    directionPositiveUnit h ≠ directionNegativeUnit h := by
  intro he
  apply hn
  rw [← directionUnitLag_to_lag h]
  funext i
  simp [directionUnitLag,he,signedCrop_same]

/-- A unit direction decomposition lifts to every integer displacement with that sign pattern. -/
theorem lift_unitDirectionDichotomy (A : Type u) [MeasurableSpace A]
    (h : Fin 2 → ℤ)
    (hBase : UnitDirectionDichotomy (BlockAlphabet (directionBlockSize h) A)
      (directionPositiveUnit h) (directionNegativeUnit h)) :
    ∃ U : Set (FreeArray 2 A), MeasurableSet U ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ U ↔ y ∈ U)) ∧
      Hypersmooth (fun x y : U => FreeShiftRel 2 A x.val y.val) ∧
      ∀ r : ℕ, ∃ k : ℕ, ∃ color : ↥(Uᶜ) → Fin k, Measurable color ∧
        ∀ (x y : ↥(Uᶜ)) (a b : Quadrant 2),
          (∀ i, a i ≤ r) → cropDifference a b = h →
          forward a x.val.val = forward b y.val.val → color x ≠ color y := by
  obtain ⟨W,hWm,hWi,hWH,k,c,hc,hcProp⟩ := hBase
  let m := directionBlockSize h
  have hm := directionBlockSize_positive h
  let X := FreeArray 2 A
  let hForward (a : Quadrant 2) (x : Quadrant 2 → A) (hx : HasFreeTranslates x) :=
    freeTranslates_forward a hx
  letI : AddAction (Quadrant 2) X :=
    bench_subtypeShiftAction HasFreeTranslates hForward (AddMonoidHom.id _)
  have hT (a : Quadrant 2) : Measurable (fun x : X => a +ᵥ x) :=
    bench_subtypeShift_measurable HasFreeTranslates hForward (AddMonoidHom.id _) a
  let code := freeBlockName (A := A) m hm
  have hCode : Measurable code := measurable_freeBlockName m hm
  have scaledMatch (x y : X) :
      ScaledActionRel m x y ↔ FreeShiftRel 2 (BlockAlphabet m A) (code x) (code y) := by
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,(blockName_scaled_match m hm a b _ _).mp (congrArg Subtype.val e)⟩
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,Subtype.ext ((blockName_scaled_match m hm a b _ _).mpr e)⟩
  have fullMatch (x y : X) : ActionRel (d := 2) x y ↔ FreeShiftRel 2 A x y :=
    bench_subtypeShift_actionRel HasFreeTranslates hForward x y
  let V : Set X := code ⁻¹' W
  let U := scaledSectionSaturation m V
  have hV : MeasurableSet V := hWm.preimage hCode
  have hVinv (x y : X) (e : ScaledActionRel m x y) : x ∈ V ↔ y ∈ V :=
    hWi _ _ ((scaledMatch x y).mp e)
  have hVHyp : Hypersmooth (fun x y : V => ScaledActionRel m x.val y.val) := by
    let g (x : V) : W := ⟨code x.val,x.property⟩
    apply hypersmooth_of_borelReducible _ hWH
    exact ⟨g,(hCode.comp measurable_subtype_coe).subtype_mk, fun x y => scaledMatch x.val y.val⟩
  have hUinv (x y : X) (e : FreeShiftRel 2 A x y) : x ∈ U ↔ y ∈ U :=
    scaledSectionSaturation_invariant m hm V hVinv ((fullMatch x y).mpr e)
  have hUHyp := hypersmooth_of_scaled_section m hm hT V hV hVinv hVHyp
  refine ⟨U, measurableSet_scaledSectionSaturation m hT hV, hUinv, ?_, ?_⟩
  · exact hypersmooth_of_borelReducible
      ⟨id,measurable_id,fun x y : U => (fullMatch x.val y.val).symm⟩ hUHyp
  · intro r
    let a := periodDiagonal 2 r
    have hGood (x : ↥(Uᶜ)) : code (a +ᵥ x.val) ∈ Wᶜ := by
      intro hW
      let zero : BlockOffset m := fun i => ⟨0,hm i⟩
      have h0 : blockOffsetSite zero = (0 : Quadrant 2) := rfl
      have hx' : a +ᵥ x.val ∈ U := by
        refine ⟨zero,?_⟩
        rw [h0,zero_vadd]
        exact hW
      have hTranslate : FreeShiftRel 2 A x.val (a +ᵥ x.val) :=
        (fullMatch _ _).mp ⟨a,0,by rw [zero_vadd]⟩
      exact x.property ((hUinv _ _ hTranslate).mpr hx')
    let g (x : ↥(Uᶜ)) : ↥(Wᶜ) := ⟨code (a +ᵥ x.val), hGood x⟩
    have hg : Measurable g :=
      (hCode.comp ((hT a).comp measurable_subtype_coe)).subtype_mk
    refine ⟨k,c ∘ g,hc.comp hg, ?_⟩
    intro x y s t hs hst e
    apply hcProp
    exact bounded_witness_block_edge hs hst e

end HypersmoothCounterexamples.Comparisons
