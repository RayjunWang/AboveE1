import ComparisonProof.BenchSchneiderAssembly
import ComparisonProof.BenchScaledAlignment

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

def SynchronizedCropsOn {d : ℕ} {A : Type u} [MeasurableSpace A]
    (S : Set (FreeArray d A)) : Prop :=
  ∃ C : ℕ → S → Quadrant d, (∀ n, Measurable (C n)) ∧
    ∀ x y : S, FreeShiftRel d A x.val y.val →
      ∃ N : ℕ, ∀ n ≥ N, forward (C n x) x.val.val = forward (C n y) y.val.val

def UnitDirectionCropDichotomy (A : Type u) [MeasurableSpace A] (p q : Quadrant 2) : Prop :=
  ∃ W : Set (FreeArray 2 A), MeasurableSet W ∧
    (∀ x y, FreeShiftRel 2 A x y → (x ∈ W ↔ y ∈ W)) ∧
    SynchronizedCropsOn W ∧
    ∃ k : ℕ, ∃ color : ↥(Wᶜ) → Fin k, Measurable color ∧
      ∀ x y : ↥(Wᶜ), forward p x.val.val = forward q y.val.val → color x ≠ color y

/-- A unit direction decomposition lifts to every integer displacement with that sign pattern. -/
theorem lift_unitDirectionCropDichotomy (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (h : Fin 2 → ℤ)
    (hBase : UnitDirectionCropDichotomy (BlockAlphabet (directionBlockSize h) A)
      (directionPositiveUnit h) (directionNegativeUnit h)) :
    ∃ U : Set (FreeArray 2 A), MeasurableSet U ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ U ↔ y ∈ U)) ∧
      SynchronizedCropsOn U ∧
      ∀ r : ℕ, ∃ k : ℕ, ∃ color : ↥(Uᶜ) → Fin k, Measurable color ∧
        ∀ (x y : ↥(Uᶜ)) (a b : Quadrant 2),
          (∀ i, a i ≤ r) → cropDifference a b = h →
          forward a x.val.val = forward b y.val.val → color x ≠ color y := by
  obtain ⟨W,hWm,hWi,hWH,k,c,hc,hcProp⟩ := hBase
  let m := directionBlockSize h
  have hm := directionBlockSize_positive h
  let X := FreeArray 2 A
  letI : StandardBorelSpace X := (measurableSet_hasFreeTranslates (A := A)).standardBorel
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
  let link (x : V) : W := ⟨code x.val,x.property⟩
  have linkMeas : Measurable link := (hCode.comp measurable_subtype_coe).subtype_mk
  obtain ⟨B,hB,hWB⟩ := hWH
  have hVSync (x y : V) (e : ScaledActionRel m x.val y.val) :
      ∃ N : ℕ, ∀ n ≥ N,
        blockScale m (B n (link x)) +ᵥ x.val = blockScale m (B n (link y)) +ᵥ y.val := by
    obtain ⟨N,hN⟩ := hWB (link x) (link y) ((scaledMatch _ _).mp e)
    refine ⟨N,fun n hn => Subtype.ext ?_⟩
    exact (blockName_scaled_match m hm _ _ _ _).mpr (hN n hn)
  have hUinv (x y : X) (e : FreeShiftRel 2 A x y) : x ∈ U ↔ y ∈ U :=
    scaledSectionSaturation_invariant m hm V hVinv ((fullMatch x y).mpr e)
  obtain ⟨C,hC,hSync⟩ := synchronized_crops_of_scaled_section m hm hT V hV hVinv
    (fun n x => B n (link x)) (fun n => (hB n).comp linkMeas) hVSync
  refine ⟨U, measurableSet_scaledSectionSaturation m hT hV, hUinv, ?_, ?_⟩
  · refine ⟨C,hC,?_⟩
    intro x y e
    obtain ⟨N,hN⟩ := hSync x y ((fullMatch _ _).mpr e)
    exact ⟨N,fun n hn => congrArg Subtype.val (hN n hn)⟩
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
