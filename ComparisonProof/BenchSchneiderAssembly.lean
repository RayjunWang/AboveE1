import ComparisonProof.BenchSchneiderDirection
import ComparisonProof.BenchInvariantCover

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- Positive and negative entries of a unit displacement are given as disjoint zero-one crops. -/
def IsUnitDirection (p q : Quadrant 2) : Prop :=
  p ≠ q ∧ ∀ i, p i ≤ 1 ∧ q i ≤ 1 ∧ (p i = 0 ∨ q i = 0)

def HasPlanarBoundedPalettes {A : Type u} [MeasurableSpace A]
    (S : Set (FreeArray 2 A)) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∃ color : S → Fin k, Measurable color ∧
    ∀ (x y : S) (a b : Quadrant 2),
      (∀ i, a i ≤ r) → (∀ i, b i ≤ r) → a ≠ b →
      forward a x.val.val = forward b y.val.val → color x ≠ color y

/-- All integer lags are covered once their normalized directions have the unit proofs. -/
theorem assemble_unitDirectionDichotomies (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    [Finite A]
    (hBase : ∀ (B : Type u) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionDichotomy B p q) :
    ∃ S : Set (FreeArray 2 A), MeasurableSet S ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ S ↔ y ∈ S)) ∧
      HasPlanarBoundedPalettes S ∧
      (Hypersmooth (fun x y : S => FreeShiftRel 2 A x.val y.val) → Hypersmooth (FreeShiftRel 2 A)) := by
  classical
  let X := FreeArray 2 A
  let Dir := {h : Fin 2 → ℤ // h ≠ 0}
  have dirUnit (v : Dir) : IsUnitDirection (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    ⟨directionUnits_ne v.property,directionUnits_bounds v.val⟩
  have base (v : Dir) : UnitDirectionDichotomy (BlockAlphabet (directionBlockSize v.val) A)
      (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    hBase _ _ _ (dirUnit v)
  choose W hWm hWi hWh hColor using fun v : Dir => lift_unitDirectionDichotomy A v.val (base v)
  let S : Set X := {x | ∀ v : Dir, x ∉ W v}
  have hSm : MeasurableSet S := by
    change MeasurableSet {x : X | ∀ v : Dir, x ∉ W v}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun v => (hWm v).compl
  have hSi (x y : X) (he : FreeShiftRel 2 A x y) : x ∈ S ↔ y ∈ S :=
    forall_congr' fun v => not_congr (hWi v x y he)
  refine ⟨S,hSm,hSi,?_,?_⟩
  · intro r
    let V := {v : Dir // ∀ i, (v.val i).natAbs ≤ r}
    haveI : Finite V := by
      let enc (v : V) (i : Fin 2) : Fin (2*r+1) :=
        ⟨(v.val.val i + (r : ℤ)).toNat,by have := v.property i; omega⟩
      apply Finite.of_injective enc
      intro v w e
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hEq := congrArg (fun f => (f i).val) e
      change (v.val.val i + (r : ℤ)).toNat = (w.val.val i + (r : ℤ)).toNat at hEq
      have := v.property i
      have := w.property i
      omega
    choose k c hc hSep using fun v : V => hColor v.val r
    let tag (v : V) (x : S) : ↥((W v.val)ᶜ) := ⟨x.val,x.property v.val⟩
    let name (x : S) (v : V) := c v (tag v x)
    letI : Fintype ((v : V) → Fin (k v)) := Fintype.ofFinite _
    let f := Fintype.equivFin ((v : V) → Fin (k v))
    refine ⟨_,f ∘ name,(measurable_of_countable f).comp (measurable_pi_lambda _ fun v =>
      (hc v).comp measurable_subtype_coe.subtype_mk),?_⟩
    intro x y a b ha hb hne he hEq
    let lag := cropDifference a b
    have bound (i : Fin 2) : (lag i).natAbs ≤ r := by
      change ((a i : ℤ) - (b i : ℤ)).natAbs ≤ r
      have := ha i
      have := hb i
      omega
    let v : V := ⟨⟨lag,cropDifference_ne_zero hne⟩,bound⟩
    exact hSep v (tag v x) (tag v y) a b ha rfl he (congrFun (f.injective hEq) v)
  · intro hS
    let U : Option Dir → Set X
      | none => S
      | some v => W v
    apply bench_hypersmooth_of_countable_invariant_cover (FreeShiftRel 2 A) U
    · intro v
      cases v with
      | none => exact hSm
      | some v => exact hWm v
    · intro x
      by_cases hx : x ∈ S
      · exact ⟨none,hx⟩
      · have h' : ¬ ∀ v : Dir, x ∉ W v := hx
        push Not at h'
        obtain ⟨v,hv⟩ := h'
        exact ⟨some v,hv⟩
    · intro x y he v
      cases v with
      | none => exact hSi x y he
      | some v => exact hWi v x y he
    · intro v
      cases v with
      | none => exact hS
      | some v => exact hWh v

end HypersmoothCounterexamples.Comparisons
