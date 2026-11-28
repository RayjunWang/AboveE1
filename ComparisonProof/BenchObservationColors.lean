import ComparisonProof.BenchPhaseColors
import ComparisonProof.BenchPeriodSaturation
import Definitions.Def_QuadrantBenchmarks20261127

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem exists_bounded_observationColor_for_displacement {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (φ : ℕ → X → Quadrant d → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (v : Fin d → ℤ) (r : ℕ)
    (hTorsion : ∀ x i, ∃ n : ℕ, 0 < n ∧ n • v ∈ periodGroup (φ i x))
    (hNon : ∀ x, ∃ i, v ∉ periodGroup (φ i x)) :
    ∃ color : X → Fin (r + 1) × Fin 3, Measurable color ∧
      ∀ (x y : X) (a b : Quadrant d), (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
        a +ᵥ x = b +ᵥ y → cropDifference a b = v → color x ≠ color y := by
  classical
  let different (i : ℕ) (x : X) : Prop := v ∉ periodGroup (φ i x)
  have hDiff (i : ℕ) : MeasurableSet {x : X | different i x} :=
    ((measurableSet_periodGroup_mem v).preimage (hφ i)).compl
  let i (x : X) := Nat.find (hNon x)
  let z (x : X) := φ (i x) x
  have zMeas : Measurable z := Measurable.find (f := φ) (p := different) hφ hDiff hNon
  have zNon (x : X) : v ∉ periodGroup (z x) := Nat.find_spec (hNon x)
  have agrees (x y : X) (a b : Quadrant d) (h : a +ᵥ x = b +ᵥ y) (i : ℕ) :
      forward a (φ i x) = forward b (φ i y) := by
    rw [← hCov, ← hCov, h]
  have zAgrees (x y : X) (a b : Quadrant d) (h : a +ᵥ x = b +ᵥ y) :
      forward a (z x) = forward b (z y) := by
    have inv (j : ℕ) : different j x ↔ different j y := by
      unfold different
      rw [periodGroup_eq_of_commonFuture ⟨a, b, agrees x y a b h j⟩]
    have hI : i x = i y := le_antisymm
      (Nat.find_min' (hNon x) ((inv _).mpr (Nat.find_spec (hNon y))))
      (Nat.find_min' (hNon y) ((inv _).mp (Nat.find_spec (hNon x))))
    change forward a (φ (i x) x) = forward b (φ (i y) y)
    rw [← hI]
    exact agrees x y a b h _
  let isMultiple (n : ℕ) (x : X) := (n+1) • v ∈ periodGroup (z x)
  have hMult (x : X) : ∃ n, isMultiple n x := by
    obtain ⟨n, hn, hp⟩ := hTorsion x (i x)
    refine ⟨n - 1, ?_⟩
    change (n - 1 + 1) • v ∈ periodGroup (z x)
    rwa [show n - 1 + 1 = n by omega]
  have hMultM (n : ℕ) : MeasurableSet {x : X | isMultiple n x} :=
    (measurableSet_periodGroup_mem ((n+1) • v)).preimage zMeas
  choose C hCm hC using fun n : ℕ => exists_bounded_phaseColor v (n+1) r (Nat.succ_pos n)
  let sample (n : ℕ) (x : X) : Fin (r+1) × Fin 3 :=
    if h : isMultiple n x then C n ⟨z x, h⟩ else (0, 0)
  have hSample (n : ℕ) : Measurable (sample n) := by
    let S : Set X := {x | isMultiple n x}
    let f (x : S) := C n ⟨z x.val, x.property⟩
    have hM : Measurable f := (hCm n).comp (zMeas.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite hM measurable_const (hMultM n)
  let multiple (x : X) : ℕ := Nat.find (hMult x)
  let color (x : X) := sample (multiple x) x
  refine ⟨color, Measurable.find hSample hMultM hMult, ?_⟩
  intro x y a b ha hb he hv
  have hXY := zAgrees x y a b he
  have hP := periodGroup_eq_of_commonFuture ⟨a, b, hXY⟩
  have minEq : multiple x = multiple y := by
    have inv (n : ℕ) : isMultiple n x ↔ isMultiple n y := by simp only [isMultiple, hP]
    exact le_antisymm (Nat.find_min' (hMult x) ((inv _).mpr (Nat.find_spec (hMult y))))
      (Nat.find_min' (hMult y) ((inv _).mp (Nat.find_spec (hMult x))))
  let n := multiple x
  have ha' : isMultiple n x := Nat.find_spec (hMult x)
  have hb' : isMultiple n y := by
    have h : isMultiple (multiple y) y := Nat.find_spec (hMult y)
    rw [← minEq] at h
    exact h
  have hXYColor := hC n ⟨z x, ha'⟩ ⟨z y, hb'⟩ (zNon x) a b ha hb hv hXY
  change sample (multiple x) x ≠ sample (multiple y) y
  rw [← minEq]
  change sample n x ≠ sample n y
  rw [show sample n x = C n ⟨z x, ha'⟩ from dif_pos ha',
    show sample n y = C n ⟨z y, hb'⟩ from dif_pos hb']
  exact hXYColor

/-- A single finite palette handles all bounded nonzero displacements in the saturated group. -/
theorem boundedObservationColors {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (Λ : AddSubgroup (Fin d → ℤ))
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i))
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (hTorsion : ∀ x v, v ∈ Λ → ∀ i, ∃ n : ℕ, 0 < n ∧ n • v ∈ periodGroup (φ i x))
    (hPeriod : ∀ x v, (∀ i, IsEventualPeriod (φ i x) v) → v = 0)
    (r : ℕ) : ∃ m : ℕ, ∃ color : X → Fin m, Measurable color ∧
      ∀ (x y : X) (a b : Quadrant d), (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
        a +ᵥ x = b +ᵥ y → cropDifference a b ∈ Λ → a ≠ b → color x ≠ color y := by
  classical
  let V := {v : Fin d → ℤ // (∀ i, (v i).natAbs ≤ r) ∧ v ∈ Λ ∧ v ≠ 0}
  haveI : Finite V := by
    let f (v : V) (i : Fin d) : Fin (2*r+1) :=
      ⟨(v.val i + (r : ℤ)).toNat, by have := v.property.1 i; omega⟩
    apply Finite.of_injective f
    intro v w eq
    apply Subtype.ext
    funext i
    have h := congrArg (fun p => (p i).val) eq
    change (v.val i + (r : ℤ)).toNat = (w.val i + (r : ℤ)).toNat at h
    have := v.property.1 i
    have := w.property.1 i
    omega
  let n : ℕ := Nat.card (V → Fin (r+1) × Fin 3)
  letI : Fintype (V → Fin (r+1) × Fin 3) := Fintype.ofFinite _
  let code : (V → Fin (r+1) × Fin 3) ≃ Fin n :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  have existsNon (v : V) (x : X) : ∃ i, v.val ∉ periodGroup (φ i x) := by
    by_contra! h
    apply v.property.2.2 (hPeriod x v.val _)
    intro i
    obtain ⟨a,b,he,hd⟩ := mem_periodGroup.mp (h i)
    exact ⟨a,b,he,hd.symm⟩
  choose Cv hCv hSep using fun v : V =>
    exists_bounded_observationColor_for_displacement φ hφ hCov v.val r
      (fun x => hTorsion x _ v.property.2.1) (existsNon v)
  let name (x : X) (v : V) := Cv v x
  refine ⟨n, code ∘ name, (measurable_of_countable code).comp (measurable_pi_lambda _ hCv), ?_⟩
  intro x y a b ha hb he hΛ hne hEq
  have bound (i : Fin d) : ((cropDifference a b) i).natAbs ≤ r := by
    change ((a i : ℤ) - (b i : ℤ)).natAbs ≤ r
    have := ha i
    have := hb i
    omega
  let v : V := ⟨cropDifference a b, bound, hΛ, cropDifference_ne_zero hne⟩
  have eq := congrFun (code.injective hEq) v
  exact hSep v x y a b ha hb he rfl eq

end HypersmoothCounterexamples.Comparisons
