import Definitions.Def_Hypersmooth20261125

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem Smooth.equivalence {X : Type*} [MeasurableSpace X] {E : X → X → Prop}
    (hE : Smooth E) : Equivalence E := by
  obtain ⟨q, _, hq⟩ := hE
  exact ⟨fun x => (hq x x).mpr rfl, fun h => (hq _ _).mpr ((hq _ _).mp h).symm,
    fun h h' => (hq _ _).mpr (((hq _ _).mp h).trans ((hq _ _).mp h'))⟩

theorem Smooth.pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {D : Y → Y → Prop} (hD : Smooth D) :
    Smooth (fun x y => D (f x) (f y)) := by
  obtain ⟨q, hq, hclass⟩ := hD
  exact ⟨q ∘ f, hq.comp hf, fun x y => hclass (f x) (f y)⟩

theorem hypersmooth_of_borelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {D : Y → Y → Prop} (hED : BorelReducible E D)
    (hD : Hypersmooth D) : Hypersmooth E := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨F, hF, hmono, hunion⟩ := hD
  exact ⟨fun n x y => F n (f x) (f y), fun n => (hF n).pullback hf,
    fun n x y => hmono n (f x) (f y), fun x y => (hred x y).trans (hunion (f x) (f y))⟩

theorem BorelReducible.trans {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {D : Y → Y → Prop} {F : Z → Z → Prop}
    (hED : BorelReducible E D) (hDF : BorelReducible D F) : BorelReducible E F := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨g, hg, hred'⟩ := hDF
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hred x y).trans (hred' (f x) (f y))⟩

end HypersmoothCounterexamples
