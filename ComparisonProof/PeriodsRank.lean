import ComparisonProof.PeriodsNames
import ComparisonProof.PeriodsGluing

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

noncomputable def orbitNames {A : Type u} (x : PeriodStratum D A P) (q : Quadrant r)
    (g : L.Torsion) (v : E.Site) : A :=
  E.label x (E.atBasis q g + v)

theorem orbitNames_range_of_equalTails {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant r} {s t : L.Torsion}
    (h : E.EqualTails x y (E.atBasis a s) (E.atBasis b t)) :
    Set.range (E.orbitNames x a) = Set.range (E.orbitNames y b) := by
  have incl {x' y' : PeriodStratum D A P} {a' b' : Quadrant r} {s' t' : L.Torsion}
      (h' : E.EqualTails x' y' (E.atBasis a' s') (E.atBasis b' t')) :
      Set.range (E.orbitNames x' a') ⊆ Set.range (E.orbitNames y' b') := by
    rintro _ ⟨z, rfl⟩
    refine ⟨t' + (z - s'), ?_⟩
    funext u
    have eq := (EqualTails.pad E h' (E.atBasis 0 (z - s'))) u
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_zero] at eq
    rw [show s' + (z - s') = z by abel] at eq
    exact eq.symm
  exact le_antisymm (incl h) (incl (fun u => (h u).symm))

/-- Alignment in the free lattice, with the remaining finite torsion lag. -/
theorem equalTails_at_basis_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ (a b : Quadrant r) (f : L.Torsion),
      E.EqualTails x y (E.atBasis a 0) (E.atBasis b f) := by
  obtain ⟨s, t, ht⟩ := E.equalTails_of_commonFuture h
  obtain ⟨a, b, hdiff, hpad⟩ := E.align s t
  let w : E.Site := (⟨periodBasisMap E.e b - L.proj t, hpad⟩, -(L.site s).2)
  have hw₁ : E.fromQuadrant s + w = E.atBasis a 0 := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj s + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e a
      calc
        L.proj s + (periodBasisMap E.e b - L.proj t) =
            (L.proj s - L.proj t) + periodBasisMap E.e b := by abel
        _ = periodBasisMap E.e a := by rw [← hdiff]; abel
    · change (L.site s).2 + -(L.site s).2 = 0
      exact add_neg_cancel _
  have hw₂ : E.fromQuadrant t + w = E.atBasis b ((L.site t).2 - (L.site s).2) := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj t + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e b
      abel
    · change (L.site t).2 + -(L.site s).2 = (L.site t).2 - (L.site s).2
      rw [sub_eq_add_neg]
  have hh := EqualTails.pad E ht w
  rw [hw₁, hw₂] at hh
  exact ⟨a, b, _, hh⟩

end PeriodExpansion

/-- Names of expanded configurations in the free quotient coordinates. -/
theorem periodStratum_reduces_to_free {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor) := by
  obtain ⟨E⟩ := exists_periodExpansion L
  let X := PeriodStratum D A P
  let Z := E.Site → A
  obtain ⟨code, hcode, hcodeConst, hcodeReflect⟩ := exists_finiteRange_code L.Torsion Z
  let name (x : X) (q : Quadrant r) := code (E.orbitNames x q)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro q
    apply hcode.comp
    apply measurable_pi_lambda
    intro g
    apply measurable_pi_lambda
    intro u
    exact E.measurable_label (E.atBasis q g + u)
  have decode {x y : X} {a b : Quadrant r}
      (h : name x a = name y b) :
      ∃ s t, E.EqualTails x y (E.atBasis a s) (E.atBasis b t) := by
    obtain ⟨s, t, ht⟩ := hcodeReflect _ _ h
    exact ⟨s, t, fun u => congrFun ht u⟩
  have hfree (x : X) : HasFreeTranslates (name x) := by
    intro a b hab
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    have hs := E.self_of_equalTails x ht
    apply periodBasisMap_injective E.e
    exact congrArg (fun u : E.Site => u.1.val) hs
  refine ⟨fun x => ⟨name x, hfree x⟩, hmeas.subtype_mk, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨a, b, g, htail⟩ := E.equalTails_at_basis_of_commonFuture h
    refine ⟨a, b, ?_⟩
    funext v
    change name x (v + a) = name y (v + b)
    apply hcodeConst
    apply E.orbitNames_range_of_equalTails
    have hv := PeriodExpansion.EqualTails.pad E htail (E.atBasis v 0)
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_comm a v, add_comm b v] at hv
    exact hv
  · rintro ⟨a, b, hab⟩
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    exact E.commonFuture_of_equalTails ht

/-- A fixed period stratum is smooth at rank zero and otherwise reduces to a free Cantor shift. -/
theorem periodRankReduction_proof
    (D : ℕ) (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : PeriodRankReduces D A P := by
  obtain ⟨L⟩ := exists_periodLatticeModel D P
  have hr := periodStratum_reduces_to_free L A
  constructor
  · intro hzero
    rw [hzero] at hr
    obtain ⟨f, hf, hrel⟩ := hr
    refine ⟨fun x => (f x).val 0, (measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp hf), ?_⟩
    intro x y
    rw [hrel]
    constructor
    · rintro ⟨a, b, h⟩
      have hh := congrFun h 0
      change (f x).val (0 + a) = (f y).val (0 + b) at hh
      rwa [Subsingleton.elim (0 + a) 0, Subsingleton.elim (0 + b) 0] at hh
    · intro h
      refine ⟨0, 0, ?_⟩
      funext w
      change (f x).val (w + 0) = (f y).val (w + 0)
      exact Subsingleton.elim (0 : Quadrant 0) (w + 0) ▸ h
  · intro _
    exact hr

/-- Padding and tagging combine all eventual-period strata into one free shift. -/
theorem freeReplacement_proof
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) :=
  freeReplacement_of_periodRanks A (fun D P => periodRankReduction_proof D Cantor P)
    (fun D P => periodRankReduction_proof D A P)

end HypersmoothCounterexamples.Comparisons
