import ComparisonProof.PeriodsRank
import ComparisonProof.BenchSaturationProjection
import ComparisonProof.BenchOneMapLag

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Function

namespace HypersmoothCounterexamples.Comparisons

universe u

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

theorem basis_equalTails_with_lag {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant D} (h : forward a x.val = forward b y.val) :
    ∃ (α β : Quadrant r) (g : L.Torsion),
      E.EqualTails x y (E.atBasis α 0) (E.atBasis β g) ∧
      periodBasisMap E.e α - periodBasisMap E.e β =
        L.proj a - L.proj b +
          L.proj (periodDiagonal D (canonicalPeriodDepth y)) -
          L.proj (periodDiagonal D (canonicalPeriodDepth x)) := by
  let X := periodDiagonal D (canonicalPeriodDepth x)
  let Y := periodDiagonal D (canonicalPeriodDepth y)
  let s := a + Y
  let t := b + X
  have hs : s + X = (X+Y) + a := by dsimp [s]; abel
  have ht : t + Y = (X+Y) + b := by dsimp [t]; abel
  have hT : E.EqualTails x y (E.fromQuadrant s) (E.fromQuadrant t) := by
    apply E.equalTails_of_same_crop
    change forward (s+X) x.val = forward (t+Y) y.val
    rw [hs, ht]
    simpa only [quadrantForward_add] using congrArg (forward (X+Y)) h
  obtain ⟨α, β, hdiff, hpad⟩ := E.align s t
  let w : E.Site := (⟨periodBasisMap E.e β - L.proj t, hpad⟩, -(L.site s).2)
  have hw₁ : E.fromQuadrant s + w = E.atBasis α 0 := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj s + (periodBasisMap E.e β - L.proj t) = periodBasisMap E.e α
      calc
        L.proj s + (periodBasisMap E.e β - L.proj t) =
            (L.proj s - L.proj t) + periodBasisMap E.e β := by abel
        _ = periodBasisMap E.e α := by rw [← hdiff]; abel
    · exact add_neg_cancel (L.site s).2
  have hw₂ : E.fromQuadrant t + w = E.atBasis β ((L.site t).2 - (L.site s).2) := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj t + (periodBasisMap E.e β - L.proj t) = periodBasisMap E.e β
      abel
    · change (L.site t).2 + -(L.site s).2 = (L.site t).2 - (L.site s).2
      rw [sub_eq_add_neg]
  have hh := EqualTails.pad E hT w
  rw [hw₁, hw₂] at hh
  refine ⟨α, β, _, hh, hdiff.trans ?_⟩
  change L.proj (a+Y) - L.proj (b+X) = L.proj a - L.proj b + L.proj Y - L.proj X
  rw [map_add, map_add]
  abel

theorem exists_freeName_with_lag (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    ∃ name : PeriodStratum D A P → FreeArray r Cantor, Measurable name ∧
      ∀ (x y : PeriodStratum D A P) (a b : Quadrant D),
        forward a x.val = forward b y.val →
        ∃ α β : Quadrant r, forward α (name x).val = forward β (name y).val ∧
          periodBasisMap E.e α - periodBasisMap E.e β =
            L.proj a - L.proj b +
              L.proj (periodDiagonal D (canonicalPeriodDepth y)) -
              L.proj (periodDiagonal D (canonicalPeriodDepth x)) := by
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
  have hfree (x : X) : HasFreeTranslates (name x) := by
    intro a b e
    have h : name x a = name x b := by simpa only [forward, zero_add] using congrFun e 0
    obtain ⟨s,t,hst⟩ := hcodeReflect _ _ h
    have hs := E.self_of_equalTails x (fun u => congrFun hst u)
    apply periodBasisMap_injective E.e
    exact congrArg (fun u : E.Site => u.1.val) hs
  refine ⟨fun x => ⟨name x, hfree x⟩, hmeas.subtype_mk, ?_⟩
  intro x y a b h
  obtain ⟨α,β,g,hTail,hLag⟩ := E.basis_equalTails_with_lag h
  refine ⟨α,β,?_,hLag⟩
  funext v
  change name x (v + α) = name y (v + β)
  apply hcodeConst
  apply E.orbitNames_range_of_equalTails
  have hv := EqualTails.pad E hTail (E.atBasis v 0)
  rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_zero, add_comm α v, add_comm β v] at hv
  exact hv

end PeriodExpansion

noncomputable def freeQuadOneStep (x : FreeArray 1 Cantor) : FreeArray 1 Cantor :=
  ⟨forward (periodDiagonal 1 1) x.val, by
    apply (periodGroup_eq_bot_iff _).mp
    rw [periodGroup_forward]
    exact (periodGroup_eq_bot_iff _).mpr x.property⟩

theorem freeQuadOneStep_iterate (n : ℕ) (x : FreeArray 1 Cantor) :
    ((freeQuadOneStep^[n]) x).val = forward (periodDiagonal 1 n) x.val := by
  induction n with
  | zero => simp [show periodDiagonal 1 0 = 0 from rfl]
  | succ n ih =>
    rw [Function.iterate_succ_apply' freeQuadOneStep]
    change forward (periodDiagonal 1 1) ((freeQuadOneStep^[n]) x).val =
      forward (periodDiagonal 1 (n+1)) x.val
    rw [ih, quadrantForward_add]
    congr 1
    funext i
    change 1+n = n+1
    omega

theorem exists_freePlanarRankOne_indices :
    ∃ k : ℕ → FreeArray 1 Cantor → ℕ, (∀ n, Measurable (k n)) ∧
      ∀ (x y : FreeArray 1 Cantor) (a b : Quadrant 1),
        forward a x.val = forward b y.val →
        ∃ N, ∀ n ≥ N, (k n x : ℤ) - (k n y : ℤ) = (a 0 : ℤ) - (b 0 : ℤ) := by
  have hm : Measurable freeQuadOneStep :=
    ((measurable_quadrantForward _).comp measurable_subtype_coe).subtype_mk
  have hf (x : FreeArray 1 Cantor) : Function.Injective (fun n => (freeQuadOneStep^[n]) x) := by
    intro m n e
    have h := congrArg Subtype.val e
    rw [freeQuadOneStep_iterate, freeQuadOneStep_iterate] at h
    exact congrFun (x.property h) 0
  letI : StandardBorelSpace (FreeArray 1 Cantor) :=
    (measurableSet_hasFreeTranslates (A := Cantor)).standardBorel
  obtain ⟨k, hk, hEq⟩ := exists_aperiodicIterationPotentials freeQuadOneStep hm hf
  refine ⟨k, hk, ?_⟩
  intro x y a b h
  apply hEq x y (a 0) (b 0)
  apply Subtype.ext
  rw [freeQuadOneStep_iterate, freeQuadOneStep_iterate]
  have one (x : Quadrant 1) : periodDiagonal 1 (x 0) = x := by
    funext j
    exact congrArg x (Subsingleton.elim 0 j)
  rw [one,one]
  exact h

/-- A period stratum of quotient rank one has Borel approximations to its full saturated lag. -/
theorem exists_rankOneSaturatedPotentials {D : ℕ} (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] (P : AddSubgroup (Fin D → ℤ))
    (hRank : periodQuotientRank D P = 1)
    (proj : (Fin D → ℤ) →+ (Fin D → ℤ))
    (hProj : ∀ v ∈ periodRationalSaturation P, proj v = 0) :
    ∃ p : ℕ → PeriodStratum D A P → Fin D → ℤ, (∀ n, Measurable (p n)) ∧
      ∀ (x y : PeriodStratum D A P) (a b : Quadrant D), forward a x.val = forward b y.val →
        ∃ N, ∀ n ≥ N, p n x - p n y = proj (cropDifference a b) := by
  let X := PeriodStratum D A P
  obtain ⟨L⟩ : Nonempty (PeriodLatticeModel D 1 P) :=
    hRank ▸ exists_periodLatticeModel D P
  obtain ⟨E⟩ := exists_periodExpansion L
  obtain ⟨name, hName, hLag⟩ := E.exists_freeName_with_lag A
  obtain ⟨k, hk, hK⟩ := exists_freePlanarRankOne_indices
  let q : (Fin D → ℤ) →+ (Fin 1 → ℤ) := (AddMonoidHom.fst _ _).comp L.map
  let one : Fin 1 → ℤ := fun _ => 1
  obtain ⟨w, hw⟩ := L.surjective (E.e one, 0)
  have hqw : q w = E.e one := congrArg Prod.fst hw
  let pos (n : ℕ) (x : X) := (k n (name x) : ℤ) • w + integralSite (periodDiagonal D (canonicalPeriodDepth x))
  let p (n : ℕ) (x : X) := proj (pos n x)
  have hP (n : ℕ) : Measurable (p n) := by
    exact (measurable_of_countable (fun t : ℕ × ℕ =>
      proj ((t.1 : ℤ) • w + integralSite (periodDiagonal D t.2)))).comp
      (((hk n).comp hName).prodMk (measurable_canonicalPeriodDepth P))
  refine ⟨p,hP,?_⟩
  intro x y a b he
  obtain ⟨α,β,hAB,hΔ⟩ := hLag x y a b he
  obtain ⟨N, hN⟩ := hK (name x) (name y) α β hAB
  refine ⟨N, fun n hn => ?_⟩
  have hl : (k n (name x) : ℤ) - (k n (name y) : ℤ) = (α 0 : ℤ) - (β 0 : ℤ) := hN n hn
  have hBasis (a : Quadrant 1) : periodBasisMap E.e a = (a 0 : ℤ) • q w := by
    change E.e (integralSite a) = _
    rw [hqw, ← map_zsmul]
    congr 1
    funext t
    change (a t : ℤ) = (a 0 : ℤ) * 1
    rw [mul_one, show t = 0 from Subsingleton.elim _ _]
  have hFree : q (pos n x - pos n y) = q (cropDifference a b) := by
    rw [signedCrop_eq_sub, map_sub, map_sub]
    change q ((k n (name x) : ℤ) • w + integralSite (periodDiagonal D (canonicalPeriodDepth x))) -
      q ((k n (name y) : ℤ) • w + integralSite (periodDiagonal D (canonicalPeriodDepth y))) =
      L.proj a - L.proj b
    simp only [map_add, map_zsmul]
    change ((k n (name x) : ℤ) • q w + L.proj (periodDiagonal D (canonicalPeriodDepth x))) -
      ((k n (name y) : ℤ) • q w + L.proj (periodDiagonal D (canonicalPeriodDepth y))) =
      L.proj a - L.proj b
    have hInc :
        (k n (name x) : ℤ) • q w - (k n (name y) : ℤ) • q w =
          (α 0 : ℤ) • q w - (β 0 : ℤ) • q w := by
      have h := congrArg (fun c : ℤ => c • q w) hl
      simpa only [sub_eq_add_neg, add_zsmul, neg_zsmul] using h
    rw [hBasis, hBasis, ← hInc] at hΔ
    calc
      _ = ((k n (name x) : ℤ) • q w - (k n (name y) : ℤ) • q w) +
          L.proj (periodDiagonal D (canonicalPeriodDepth x)) -
          L.proj (periodDiagonal D (canonicalPeriodDepth y)) := by abel
      _ = _ := by rw [hΔ]; abel
  have hKer : pos n x - pos n y - cropDifference a b ∈ periodRationalSaturation P := by
    apply (periodLattice_fst_kernel_saturation L _).mp
    change q (pos n x - pos n y - cropDifference a b) = 0
    rw [map_sub, hFree, sub_self]
  have hz := hProj _ hKer
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz

theorem exists_lowRankSaturatedPotentials {D : ℕ} (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] (P : AddSubgroup (Fin D → ℤ))
    (hRank : periodQuotientRank D P ≤ 1)
    (proj : (Fin D → ℤ) →+ (Fin D → ℤ))
    (hProj : ∀ v ∈ periodRationalSaturation P, proj v = 0) :
    ∃ p : ℕ → PeriodStratum D A P → Fin D → ℤ, (∀ n, Measurable (p n)) ∧
      ∀ (x y : PeriodStratum D A P) (a b : Quadrant D), forward a x.val = forward b y.val →
        ∃ N, ∀ n ≥ N, p n x - p n y = proj (cropDifference a b) := by
  by_cases h : periodQuotientRank D P = 0
  · obtain ⟨q, _, hKer, _⟩ := exists_periodSaturationSection P
    have zeroProj (v : Fin D → ℤ) : proj v = 0 := by
      apply hProj
      apply (hKer v).mp
      haveI : Subsingleton (Fin (periodQuotientRank D P) → ℤ) := by
        rw [h]
        infer_instance
      exact Subsingleton.elim _ _
    exact ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ a b _ => ⟨0, fun _ _ => by
      rw [zeroProj (cropDifference a b), sub_self]⟩⟩
  · exact exists_rankOneSaturatedPotentials A P (by omega) proj hProj

end HypersmoothCounterexamples.Comparisons
