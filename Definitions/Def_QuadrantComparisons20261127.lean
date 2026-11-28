import Definitions.Def_Hypersmooth20261125
import Definitions.Def_QuadrantShifts20261125
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

/-- The common-future relation on all arrays over an alphabet. -/
def ShiftRel (d : ℕ) (A : Type*) (x y : Quadrant d → A) : Prop :=
  CommonFuture x y

/-- Arrays whose distinct forward translations are all different. -/
abbrev FreeArray (d : ℕ) (A : Type*) :=
  {x : Quadrant d → A // HasFreeTranslates x}

/-- The restriction of the common-future relation to free arrays. -/
def FreeShiftRel (d : ℕ) (A : Type*) (x y : FreeArray d A) : Prop :=
  ShiftRel d A x.val y.val

/-- Common futures for an action of the additive quadrant monoid. -/
def ActionRel {d : ℕ} {X : Type*} [AddAction (Quadrant d) X] (x y : X) : Prop :=
  ∃ a b : Quadrant d, a +ᵥ x = b +ᵥ y

/-- Borel reducibility with no reverse reduction. -/
def BorelStrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  BorelReducible E F ∧ ¬ BorelReducible F E

/-- Borel reducibility in both directions. -/
def BorelEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  BorelReducible E F ∧ BorelReducible F E

/-- No Borel reduction in either direction. -/
def BorelIncomparable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ¬ BorelReducible E F ∧ ¬ BorelReducible F E

/-- Cantor space with the product structures on binary sequences. -/
abbrev Cantor := ℕ → Bool

/-- Sequences agreeing from some common index on. -/
def EventualEq {A : Type*} (x y : ℕ → A) : Prop :=
  ∃ n : ℕ, ∀ k : ℕ, n ≤ k → x k = y k

/-- Eventual equality on binary sequences. -/
def E0 (x y : Cantor) : Prop :=
  EventualEq x y

/-- Eventual equality on sequences of Cantor reals. -/
def E1 (x y : ℕ → Cantor) : Prop :=
  EventualEq x y

/-- The coordinatewise product of two relations. -/
def ProdRel {X Y : Type*} (E : X → X → Prop) (F : Y → Y → Prop) (x y : X × Y) : Prop :=
  E x.1 y.1 ∧ F x.2 y.2

/-- The disjoint sum of two relations. -/
def SumRel {X Y : Type*} (E : X → X → Prop) (F : Y → Y → Prop) (x y : X ⊕ Y) : Prop :=
  match x, y with
  | .inl a, .inl b => E a b
  | .inr a, .inr b => F a b
  | _, _ => False

/-- An indexed power comparing each coordinate independently. -/
def PowerRel {ι X : Type*} (E : X → X → Prop) (x y : ι → X) : Prop :=
  ∀ i, E (x i) (y i)

/-- The countable power of binary eventual equality. -/
def E3 (x y : ℕ → Cantor) : Prop :=
  PowerRel E0 x y

/-- The Bernoulli jump takes one common translation of the index group. -/
def BernoulliJump {G X : Type*} [Add G] (E : X → X → Prop) (x y : G → X) : Prop :=
  ∃ c : G, ∀ g, E (x (g + c)) (y g)

/-- The Friedman–Stanley jump compares the sets of classes named in the sequences. -/
def FriedmanStanleyJump {X : Type*} (E : X → X → Prop) (x y : ℕ → X) : Prop :=
  (∀ n, ∃ m, E (x n) (y m)) ∧ (∀ m, ∃ n, E (x n) (y m))

/-- Coordinatewise differences of real sequences have a uniform bound. -/
def BoundedDifference (x y : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ n, |x n - y n| ≤ M

/-- An integral linear form evaluated on an integral vector. -/
def NormalValue {d : ℕ} (coefficients v : Fin d → ℤ) : ℤ :=
  ∑ i, coefficients i * v i

/-- A rational hyperplane meets the strictly positive orthant when its
nonzero integral normal has coefficients of both signs. -/
def TwoSidedNormal {d : ℕ} (coefficients : Fin d → ℤ) : Prop :=
  (∃ i, 0 < coefficients i) ∧ (∃ i, coefficients i < 0)

/-- The array has different labels at the positive and negative parts
of an integral displacement from the site `u`. -/
def Disagrees {d : ℕ} {A : Type*} (x : Quadrant d → A) (h : Fin d → ℤ)
    (u : Quadrant d) : Prop :=
  x (fun i => u i + (h i).toNat) ≠ x (fun i => u i + (-h i).toNat)

/-- A set of sites is cofinal when it meets every diagonal translate of the quadrant. -/
def IsCofinal {d : ℕ} (P : Quadrant d → Prop) : Prop :=
  ∀ n : ℕ, ∃ u : Quadrant d, (∀ i, n ≤ u i) ∧ P u

/-- Some single affine level of the integral normal contains cofinally many disagreements. -/
def HasCofinalLevelDisagreements {d : ℕ} {A : Type*} (x : Quadrant d → A)
    (coefficients h : Fin d → ℤ) : Prop :=
  ∃ m : ℤ, IsCofinal fun u => NormalValue coefficients (fun i => (u i : ℤ)) = m ∧ Disagrees x h u

/-- Every hyperplane through a strictly positive vector detects every
nonzero displacement in that hyperplane on one of its affine translates. -/
def HasResidualDisagreements {d : ℕ} {A : Type*} (x : Quadrant d → A) : Prop :=
  ∀ coefficients : Fin d → ℤ, TwoSidedNormal coefficients →
    ∀ h : Fin d → ℤ, h ≠ 0 → NormalValue coefficients h = 0 →
      HasCofinalLevelDisagreements x coefficients h

/-- The stronger property detects displacements in every direction,
including ones outside the hyperplane in question. -/
def HasStrongResidualDisagreements {d : ℕ} {A : Type*} (x : Quadrant d → A) : Prop :=
  ∀ coefficients : Fin d → ℤ, TwoSidedNormal coefficients →
    ∀ h : Fin d → ℤ, h ≠ 0 → HasCofinalLevelDisagreements x coefficients h

/-- The free binary arrays in the residual part of the manuscript. -/
abbrev ResidualArray (d : ℕ) :=
  {x : Quadrant d → Bool // HasFreeTranslates x ∧ HasResidualDisagreements x}

/-- The binary common-future relation restricted to the residual part. -/
def ResidualRel (d : ℕ) (x y : ResidualArray d) : Prop :=
  ShiftRel d Bool x.val y.val

/-- The binary arrays in the stronger residual subset of the manuscript. -/
abbrev StrongResidualArray (d : ℕ) :=
  {x : Quadrant d → Bool // HasStrongResidualDisagreements x}

/-- The binary common-future relation on the stronger residual subset. -/
def StrongResidualRel (d : ℕ) (x y : StrongResidualArray d) : Prop :=
  ShiftRel d Bool x.val y.val

end HypersmoothCounterexamples.Comparisons
