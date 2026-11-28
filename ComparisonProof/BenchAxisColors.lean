import ComparisonProof.BenchRayColors
import ComparisonProof.SiteAxis

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def CofinalNonconstantRays {d : ℕ} {A : Type u} (x : Quadrant d → A) (p : Quadrant d) : Prop :=
  ∀ a : Quadrant d, ∃ v : Quadrant d, a ≤ v ∧ NonconstantTail (alongRay x p v)

theorem measurableSet_cofinalNonconstantRays {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (p : Quadrant d) :
    MeasurableSet {x : Quadrant d → A | CofinalNonconstantRays x p} := by
  simp only [CofinalNonconstantRays,Set.setOf_forall,Set.setOf_exists,Set.setOf_and]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun v =>
    (MeasurableSet.const (a≤v)).inter
      (measurableSet_nonconstantTail.preimage (measurable_alongRay p v))

theorem cofinalNonconstantRays_hasNonconstantRay {d : ℕ} {A : Type u}
    {x : Quadrant d → A} {p : Quadrant d} (h : CofinalNonconstantRays x p) :
    HasNonconstantRay x p := by
  obtain ⟨v,_,hv⟩ := h 0
  exact ⟨v,hv⟩

theorem cofinalNonconstantRays_forward {d : ℕ} {A : Type u}
    (x : Quadrant d → A) (p a : Quadrant d) :
    CofinalNonconstantRays (forward a x) p ↔ CofinalNonconstantRays x p := by
  constructor
  · intro h b
    obtain ⟨v,hv,hv'⟩ := h b
    refine ⟨v+a,fun i => (hv i).trans (Nat.le_add_right _ _),?_⟩
    have he : alongRay (forward a x) p v = alongRay x p (v+a) :=
      funext (alongRay_forward x a p v)
    rwa [← he]
  · intro h b
    obtain ⟨v,hv,hv'⟩ := h (b+a)
    let w : Quadrant d := v-a
    have hW : b≤w := by
      intro i
      have h := hv i
      change b i+a i≤v i at h
      change b i≤v i-a i
      omega
    have hw : w+a=v := by
      funext i
      have h := hv i
      change b i+a i≤v i at h
      change (v i-a i)+a i=v i
      omega
    refine ⟨w,hW,?_⟩
    have he : alongRay (forward a x) p w = alongRay x p v := by
      funext n
      rw [alongRay_forward,hw]
    rwa [he]

theorem cofinalNonconstantRays_shiftRel {d : ℕ} {A : Type u}
    {x y : Quadrant d → A} (p : Quadrant d) (h : ShiftRel d A x y) :
    CofinalNonconstantRays x p ↔ CofinalNonconstantRays y p := by
  obtain ⟨a,b,he⟩ := h
  rw [← cofinalNonconstantRays_forward x p a, ← cofinalNonconstantRays_forward y p b,he]

abbrev CofinalNonconstantRayArray {d : ℕ} (A : Type u) (p : Quadrant d) :=
  {x : Quadrant d → A // CofinalNonconstantRays x p}

theorem exists_cofinalNonconstantRay_palette {d : ℕ} (A : Type u)
    [MeasurableSpace A] [MeasurableEq A] (p : Quadrant d) :
    ∃ color : CofinalNonconstantRayArray A p → A × Fin 2, Measurable color ∧
      ∀ x y : CofinalNonconstantRayArray A p, y.val = forward p x.val → color x ≠ color y := by
  obtain ⟨c,hc,hProper⟩ := exists_nonconstantRay_palette A p
  let includeRay (x : CofinalNonconstantRayArray A p) : NonconstantRayArray A p :=
    ⟨x.val,cofinalNonconstantRays_hasNonconstantRay x.property⟩
  exact ⟨c ∘ includeRay,hc.comp measurable_subtype_coe.subtype_mk,
    fun x y h => hProper (includeRay x) (includeRay y) h⟩

def horizontalRow {A : Type u} (x : Quadrant 2 → A) (j : ℕ) : ℕ → A :=
  fun i => x (axisSite (0:Fin 2) i+axisSite (1:Fin 2) j)

def HasHighNonconstantRows {A : Type u} (x : Quadrant 2 → A) : Prop :=
  ∀ b : ℕ, ∃ j > b, NonconstantTail (horizontalRow x j)

theorem measurable_horizontalRows {A : Type u} [MeasurableSpace A] :
    Measurable (@horizontalRow A) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem horizontalRow_forward {A : Type u} (x : Quadrant 2 → A) (a : Quadrant 2)
    (j i : ℕ) : horizontalRow (forward a x) j i =
      horizontalRow x (j+a 1) (i+a 0) := by
  unfold horizontalRow forward
  congr 1
  funext k
  fin_cases k <;> simp [axisSite,add_assoc]

theorem exists_eventuallyConstantRows {A : Type u} {x : Quadrant 2 → A}
    (h : ¬ HasHighNonconstantRows x) :
    ∃ b : ℕ, ∀ j > b, ∃ a : ℕ, ∀ i ≥ a, horizontalRow x j i = horizontalRow x j a := by
  unfold HasHighNonconstantRows NonconstantTail at h
  push Not at h
  exact h

theorem horizontalRay_row {A : Type u} (x : Quadrant 2 → A) (v : Quadrant 2) :
    alongRay x (axisSite (0:Fin 2) 1) v = fun n => horizontalRow x (v 1) (n+v 0) := by
  funext n
  unfold alongRay horizontalRow
  congr 1
  funext i
  fin_cases i <;> simp [axisSite,nsmul_eq_mul,add_comm]

theorem highNonconstantRows_iff_cofinal {A : Type u} (x : Quadrant 2 → A) :
    HasHighNonconstantRows x ↔ CofinalNonconstantRays x (axisSite (0:Fin 2) 1) := by
  constructor
  · intro h a
    obtain ⟨j,hj,hj'⟩ := h (a 1)
    let v := axisSite (0:Fin 2) (a 0)+axisSite (1:Fin 2) j
    refine ⟨v,?_ , ?_⟩
    · intro i
      fin_cases i <;> simp [v,axisSite,hj.le]
    · rw [horizontalRay_row]
      have hjV : v 1 = j := by simp [v,axisSite]
      rw [hjV]
      exact (nonconstantTail_shift _ _).mpr hj'
  · intro h b
    obtain ⟨v,hv,hv'⟩ := h (axisSite (1:Fin 2) (b+1))
    have hb : b < v 1 := by
      have h := hv 1
      simp [axisSite] at h
      omega
    rw [horizontalRay_row] at hv'
    exact ⟨v 1,hb,(nonconstantTail_shift _ _).mp hv'⟩

theorem measurableSet_highNonconstantRows {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : Quadrant 2 → A | HasHighNonconstantRows x} := by
  simpa only [highNonconstantRows_iff_cofinal] using
    measurableSet_cofinalNonconstantRays (A := A) (axisSite (0:Fin 2) 1)

theorem highNonconstantRows_shiftRel {A : Type u} {x y : Quadrant 2 → A} (h : ShiftRel 2 A x y) :
    HasHighNonconstantRows x ↔ HasHighNonconstantRows y := by
  simp only [highNonconstantRows_iff_cofinal]
  exact cofinalNonconstantRays_shiftRel _ h

abbrev HighNonconstantRowArray (A : Type u) := {x : Quadrant 2 → A // HasHighNonconstantRows x}

theorem exists_highNonconstantRows_palette (A : Type u) [MeasurableSpace A] [MeasurableEq A] :
    ∃ color : HighNonconstantRowArray A → A × Fin 2, Measurable color ∧
      ∀ x y : HighNonconstantRowArray A, y.val = forward (axisSite (0:Fin 2) 1) x.val → color x≠color y := by
  obtain ⟨c,hc,hProper⟩ := exists_cofinalNonconstantRay_palette A (axisSite (0:Fin 2) 1)
  let includeRay (x : HighNonconstantRowArray A) : CofinalNonconstantRayArray A (axisSite (0:Fin 2) 1) :=
    ⟨x.val,(highNonconstantRows_iff_cofinal x.val).mp x.property⟩
  exact ⟨c ∘ includeRay,hc.comp measurable_subtype_coe.subtype_mk,
    fun x y h => hProper (includeRay x) (includeRay y) h⟩

end HypersmoothCounterexamples.Comparisons
