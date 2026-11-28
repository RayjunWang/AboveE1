import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false

namespace HypersmoothCounterexamples

/-- A Borel map preserving and reflecting a relation on every pair. -/
def BorelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (D : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, E x y ↔ D (f x) (f y)

/-- A smooth relation has a Borel classifier taking values in Cantor space. -/
def Smooth {X : Type*} [MeasurableSpace X] (E : X → X → Prop) : Prop :=
  ∃ q : X → (ℕ → Bool), Measurable q ∧ ∀ x y, E x y ↔ q x = q y

/-- Hypersmooth relations are exactly increasing unions of smooth relations. -/
def Hypersmooth {X : Type*} [MeasurableSpace X] (E : X → X → Prop) : Prop :=
  ∃ F : ℕ → X → X → Prop,
    (∀ n, Smooth (F n)) ∧
    (∀ n x y, F n x y → F (n + 1) x y) ∧
    (∀ x y, E x y ↔ ∃ n, F n x y)

end HypersmoothCounterexamples
