import ComparisonProof.PeriodsExpansion
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

open MeasureTheory

/-- Code a nonempty finite range by the least value of a Borel real embedding. -/
theorem exists_finiteRange_code (J : Type u) (Y : Type v) [Finite J] [Nonempty J]
    [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ c : (J → Y) → Cantor, Measurable c ∧
      (∀ a b, Set.range a = Set.range b → c a = c b) ∧
      ∀ a b, c a = c b → ∃ i j, a i = b j := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  let emb := embeddingReal Y
  have he := measurableEmbedding_embeddingReal Y
  let p (i : ℕ) (z : J → Y) : Prop := ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))
  have hex (z : J → Y) : ∃ i, p i z := by
    obtain ⟨w, hw, hmin⟩ := Set.exists_min_image (Set.range z) emb (Set.finite_range _) (Set.range_nonempty _)
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨i, rfl⟩ := hg t
    exact ⟨i, fun j => hmin _ (Set.mem_range_self _)⟩
  let q (z : J → Y) := emb (z (g (Nat.find (hex z))))
  have hq : Measurable q := by
    refine Measurable.find (f := fun i z => emb (z (g i))) (p := p) ?_ ?_ hex
    · intro i
      exact he.measurable.comp (measurable_pi_apply _)
    · intro i
      change MeasurableSet {z : J → Y | ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))}
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (he.measurable.comp (measurable_pi_apply (g i)))
        (he.measurable.comp (measurable_pi_apply (g j)))
  have hmin (z : J → Y) (w : Y) (hw : w ∈ Set.range z) : q z ≤ emb w := by
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := hg t
    exact Nat.find_spec (hex z) j
  obtain ⟨code, hm, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  refine ⟨code ∘ q, hm.comp hq, ?_, ?_⟩
  · intro a b hab
    apply congrArg code
    apply le_antisymm
    · exact hmin a _ (hab.symm ▸ Set.mem_range_self _)
    · exact hmin b _ (hab ▸ Set.mem_range_self _)
  · intro a b h
    exact ⟨g (Nat.find (hex a)), g (Nat.find (hex b)), he.injective (hinj h)⟩

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

abbrev Mono (E : PeriodExpansion L) := periodExpansionMonoid L.proj (periodBasisMap E.e)

abbrev Site (E : PeriodExpansion L) := E.Mono × L.Torsion

def val : E.Site →+ (Fin r → ℤ) × L.Torsion where
  toFun s := (s.1.val, s.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_injective : Function.Injective E.val := by
  intro a b h
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.1) h
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.2) h

def fromQuadrant (a : Quadrant D) : E.Site :=
  (⟨L.proj a, ⟨a, 0, by simp⟩⟩, (L.site a).2)

@[simp] theorem val_fromQuadrant (a : Quadrant D) : E.val (E.fromQuadrant a) = L.site a := rfl

def atBasis (q : Quadrant r) (f : L.Torsion) : E.Site :=
  (⟨periodBasisMap E.e q, ⟨0, q, by simp⟩⟩, f)

@[simp] theorem val_atBasis (q : Quadrant r) (f : L.Torsion) :
    E.val (E.atBasis q f) = (periodBasisMap E.e q, f) := rfl

theorem atBasis_add (a b : Quadrant r) (s t : L.Torsion) :
    E.atBasis (a + b) (s + t) = E.atBasis a s + E.atBasis b t := by
  apply E.val_injective
  rw [map_add, val_atBasis, val_atBasis, val_atBasis, map_add]
  rfl

noncomputable def rep (s : E.Site) : Quadrant D :=
  (E.cover s.1.val s.1.property s.2).choose

theorem rep_spec (s : E.Site) : L.site (E.rep s) = L.site E.conductor + E.val s :=
  (E.cover s.1.val s.1.property s.2).choose_spec

noncomputable def label {A : Type u} (x : PeriodStratum D A P) (s : E.Site) : A :=
  x.val (E.rep s + periodDiagonal D (canonicalPeriodDepth x))

theorem label_spec {A : Type u} (x : PeriodStratum D A P) (s : E.Site) (a : Quadrant D)
    (h : L.site a = L.site E.conductor + E.val s) :
    E.label x s = x.val (a + periodDiagonal D (canonicalPeriodDepth x)) := by
  have hr : L.site (E.rep s) = L.site a := (E.rep_spec s).trans h.symm
  simpa only [label, forward, zero_add] using
    congrFun (canonicalPeriodDepth_spec x (E.rep s) a ((periodSite_eq_iff L _ _).mp hr)) 0

theorem measurable_label {A : Type u} [MeasurableSpace A] [MeasurableEq A] (s : E.Site) :
    Measurable (fun x : PeriodStratum D A P => E.label x s) := by
  classical
  exact Measurable.find (p := fun n (x : PeriodStratum D A P) => PeriodCropWorks x.val P n)
    (f := fun n (x : PeriodStratum D A P) => x.val (E.rep s + periodDiagonal D n))
    (fun n => (measurable_pi_apply (E.rep s + periodDiagonal D n)).comp measurable_subtype_coe)
    (fun n => (measurableSet_periodCropWorks (A := A) P n).preimage measurable_subtype_coe)
    (periodStratum_exists_periodCropWorks P)

def EqualTails {A : Type u} (x y : PeriodStratum D A P) (s t : E.Site) : Prop :=
  ∀ w : E.Site, E.label x (s + w) = E.label y (t + w)

theorem EqualTails.pad {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) (q : E.Site) : E.EqualTails x y (s + q) (t + q) := by
  intro v
  simpa only [add_assoc] using h (q + v)

theorem equalTails_of_same_crop {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant D}
    (h : forward (a + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (b + periodDiagonal D (canonicalPeriodDepth y)) y.val) :
    E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  intro w
  have ha : L.site (a + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant a + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  have hb : L.site (b + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant b + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb]
  have he := congrFun h (E.rep w)
  simpa only [forward, add_assoc, add_left_comm] using he

theorem same_crop_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) :
    forward (E.rep s + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (E.rep t + periodDiagonal D (canonicalPeriodDepth y)) y.val := by
  funext w
  have ha : L.site (E.rep s + w) = L.site E.conductor + E.val (s + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have hb : L.site (E.rep t + w) = L.site E.conductor + E.val (t + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have he := h (E.fromQuadrant w)
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb] at he
  simpa only [forward, add_assoc, add_left_comm] using he

theorem self_of_equalTails {A : Type u} (x : PeriodStratum D A P) {s t : E.Site}
    (h : E.EqualTails x x s t) : s = t := by
  have he := E.same_crop_of_equalTails h
  have hp : cropDifference (E.rep s + periodDiagonal D (canonicalPeriodDepth x))
      (E.rep t + periodDiagonal D (canonicalPeriodDepth x)) ∈ P :=
    (x.property _).mpr ⟨_, _, he, rfl⟩
  rw [signedCrop_add, signedCrop_same, add_zero] at hp
  have hst := (periodSite_eq_iff L _ _).mpr hp
  rw [E.rep_spec, E.rep_spec] at hst
  exact E.val_injective (add_left_cancel hst)

theorem commonFuture_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) : CommonFuture x.val y.val :=
  ⟨_, _, E.same_crop_of_equalTails h⟩

theorem equalTails_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ a b : Quadrant D, E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  have hc := quadrantFuture_trans (quadrantFuture_symm
    (quadrantFuture_shift x.val (periodDiagonal D (canonicalPeriodDepth x))))
    (quadrantFuture_trans h (quadrantFuture_shift y.val (periodDiagonal D (canonicalPeriodDepth y))))
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨a, b, E.equalTails_of_same_crop (by simpa only [quadrantForward_add] using hab)⟩

end PeriodExpansion

end HypersmoothCounterexamples.Comparisons
