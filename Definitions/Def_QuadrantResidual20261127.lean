import Definitions.Def_QuadrantComparisons20261127
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Bases

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- Signed difference of the two crop vectors. -/
def cropDifference {d : ℕ} (a b : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ) - (b i : ℤ)

/-- An array belongs to this stratum when its eventual displacement group is exactly `P`. -/
abbrev PeriodStratum (d : ℕ) (A : Type*) (P : AddSubgroup (Fin d → ℤ)) :=
  {x : Quadrant d → A // ∀ h, h ∈ P ↔
    ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h}

/-- Common future on an eventual-period stratum. -/
def PeriodStratumRel (d : ℕ) (A : Type*) (P : AddSubgroup (Fin d → ℤ))
    (x y : PeriodStratum d A P) : Prop := CommonFuture x.val y.val

/-- The nonfree part of a quadrant shift. -/
abbrev NonfreeArray (d : ℕ) (A : Type*) :=
  {x : Quadrant d → A // ¬ HasFreeTranslates x}

def NonfreeRel (d : ℕ) (A : Type*) (x y : NonfreeArray d A) : Prop :=
  CommonFuture x.val y.val

/-- The rank of the lattice quotient by `P`, computed after rational scalar extension. -/
noncomputable def periodQuotientRank (d : ℕ) (P : AddSubgroup (Fin d → ℤ)) : ℕ :=
  let span := Submodule.span ℚ
    ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  Module.finrank ℚ ((Fin d → ℚ) ⧸ span)

/-- A real extension of a rational linear subspace. -/
def realSpan {d : ℕ} (H : Submodule ℚ (Fin d → ℚ)) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ ((fun x : Fin d → ℚ => fun i => (x i : ℝ)) '' (H : Set (Fin d → ℚ)))

/-- The action of a nonnegative integral chart on real coordinates. -/
def realChart {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℕ) (v : Fin r → ℝ) : Fin d → ℝ :=
  (W.map (fun n => (n : ℝ))).mulVec v

/-- The action of the same chart on quadrant coordinates. -/
def natChart {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℕ) (v : Quadrant r) : Quadrant d :=
  W.mulVec v

/-- Deep tail orbit limit set in the product topology. -/
def tailOrbitLimit {d : ℕ} {A : Type*} [TopologicalSpace A] (x : Quadrant d → A) :
    Set (Quadrant d → A) :=
  ⋂ n : ℕ, closure {y | ∃ u : Quadrant d, (∀ i, n ≤ u i) ∧ forward u x = y}

abbrev InfiniteTailOrbitArray (d : ℕ) (A : Type*) [TopologicalSpace A] :=
  {x : Quadrant d → A // (tailOrbitLimit x).Infinite}

end HypersmoothCounterexamples.Comparisons
