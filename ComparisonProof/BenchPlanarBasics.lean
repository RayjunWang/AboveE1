import ComparisonProof.BenchJumpQuotient
import ComparisonProof.PeriodsBasic
import ComparisonProof.Core

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

/-- The planar observation criterion for spaces in the base universe. -/
def PlanarObservationCriterion : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X],
    (∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x)) →
    (∀ x : X, Function.Injective (fun a : Quadrant 2 => a +ᵥ x)) →
    ∀ (φ : ℕ → X → Quadrant 2 → Bool),
      (∀ i, Measurable (φ i)) →
      (∀ (i : ℕ) (a : Quadrant 2) (x : X),
        φ i (a +ᵥ x) = forward a (φ i x)) →
      (∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) →
      Hypersmooth (ActionRel (d := 2) (X := X))

/-- A forward-invariant subtype carries a shift action along any monoid
homomorphism into its coordinate quadrant. -/
@[reducible] def bench_subtypeShiftAction {d : ℕ} {M A : Type*} [AddMonoid M]
    (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (e : M →+ Quadrant d) :
    AddAction M (Subtype P) where
  vadd u x := ⟨forward (e u) x.val, hP _ _ x.property⟩
  zero_vadd x := Subtype.ext (by
    change forward (e 0) x.val = x.val
    rw [map_zero, quadrantForward_zero])
  add_vadd u v x := Subtype.ext (by
    change forward (e (u + v)) x.val = forward (e u) (forward (e v) x.val)
    rw [map_add, forward_add_eq])

theorem bench_subtypeShift_measurable {d : ℕ} {M A : Type*} [AddMonoid M]
    [MeasurableSpace A] (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (e : M →+ Quadrant d) (a : M) :
    letI := bench_subtypeShiftAction P hP e
    Measurable (fun x : Subtype P => a +ᵥ x) :=
  ((forward_measurable (e a)).comp measurable_subtype_coe).subtype_mk

theorem bench_subtypeShift_free {d : ℕ} {M A : Type*} [AddMonoid M]
    (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (e : M →+ Quadrant d)
    (hInjective : Function.Injective e)
    (hfree : ∀ x : Subtype P, HasFreeTranslates x.val) :
    letI := bench_subtypeShiftAction P hP e
    ∀ x : Subtype P, Function.Injective (fun a : M => a +ᵥ x) :=
  fun x _ _ h => hInjective (hfree x (congrArg Subtype.val h))

theorem bench_subtypeShift_actionRel {d : ℕ} {A : Type*}
    (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (x y : Subtype P) :
    letI := bench_subtypeShiftAction P hP (AddMonoidHom.id (Quadrant d))
    ActionRel (d := d) x y ↔ ShiftRel d A x.val y.val := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, congrArg Subtype.val h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, Subtype.ext h⟩

theorem bench_eventualPeriod_iff {d : ℕ} {A : Type*}
    (x : Quadrant d → A) (v : Fin d → ℤ) :
    IsEventualPeriod x v ↔ v ∈ periodGroup x := by
  simp only [IsEventualPeriod, mem_periodGroup]
  constructor <;> rintro ⟨a, b, hab, h⟩ <;> exact ⟨a, b, hab, h.symm⟩

theorem bench_not_period_of_cofinal_disagrees {d : ℕ} {A : Type*}
    {x : Quadrant d → A} {v : Fin d → ℤ} (hv : IsCofinal (Disagrees x v)) :
    ¬ IsEventualPeriod x v := by
  rintro ⟨a, b, hab, heq⟩
  let N := Finset.univ.sup a + Finset.univ.sup b
  obtain ⟨u, hu, hdiff⟩ := hv N
  have hAu (i : Fin d) : a i ≤ u i :=
    (Finset.le_sup (f := a) (Finset.mem_univ i)).trans ((Nat.le_add_right _ _).trans (hu i))
  let s : Quadrant d := fun i => u i + (v i).toNat - a i
  have hSa : s + a = fun i => u i + (v i).toNat := by
    funext i
    change (u i + (v i).toNat - a i) + a i = _
    exact Nat.sub_add_cancel ((hAu i).trans (Nat.le_add_right _ _))
  have hSb : s + b = fun i => u i + (-v i).toNat := by
    funext i
    have h := congrFun heq i
    change (u i + (v i).toNat - a i) + b i = u i + (-v i).toNat
    have := hAu i
    omega
  exact hdiff (by simpa [forward, hSa, hSb] using congrFun hab s)

end HypersmoothCounterexamples.Comparisons
