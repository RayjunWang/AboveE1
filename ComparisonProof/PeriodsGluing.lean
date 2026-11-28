import ComparisonProof.PeriodsPadding

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

/-- The two reductions on any one fixed eventual-period stratum. -/
def PeriodRankReduces (D : ℕ) (A : Type u) [MeasurableSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : Prop :=
  let r := periodQuotientRank D P
  (r = 0 → Smooth (PeriodStratumRel D A P)) ∧
    (0 < r → BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor))

/-- Interpret a smooth classification as a free, zero-dimensional array. -/
theorem smooth_borelReducible_zero {X : Type u} [MeasurableSpace X]
    {E : X → X → Prop} (hE : Smooth E) :
    BorelReducible E (FreeShiftRel 0 Cantor) := by
  obtain ⟨f, hf, hrel⟩ := hE
  let g (x : X) : FreeArray 0 Cantor :=
    ⟨fun _ => f x, fun {_ _} _ => Subsingleton.elim _ _⟩
  refine ⟨g, (measurable_pi_lambda _ fun _ => hf).subtype_mk, ?_⟩
  intro x y
  rw [hrel]
  constructor
  · intro h
    exact ⟨0, 0, by funext q; exact h⟩
  · rintro ⟨a, b, h⟩
    exact congrFun h 0

/-- Glue Borel rank-stratum reductions using constant tags and the added site coordinates. -/
theorem glue_periodRanks {D s : ℕ} {X : Type u} {A : Type v}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableEq A]
    (F : X → Quadrant D → A) (hF : Measurable F)
    (rankBound : ∀ x, periodQuotientRank D (periodGroup (F x)) ≤ s)
    (stratum : ∀ P, PeriodRankReduces D A P) :
    BorelReducible (fun x y => CommonFuture (F x) (F y)) (FreeShiftRel s Cantor) := by
  classical
  let Parent := AddSubgroup (Fin D → ℤ)
  letI : Countable Parent := countable_periodSubgroups D
  let Index := {P : Parent // periodQuotientRank D P ≤ s}
  let idx (x : X) : Index := ⟨periodGroup (F x), rankBound x⟩
  let fiber (p : Index) : Set X := {x | idx x = p}
  have hfiber (p : Index) : MeasurableSet (fiber p) := by
    change MeasurableSet {x | idx x = p}
    rw [show {x | idx x = p} = F ⁻¹' {z | periodGroup z = p.val} by
      ext x
      change idx x = p ↔ periodGroup (F x) = p.val
      refine ⟨congrArg Subtype.val, fun h => ?_⟩
      apply Subtype.ext
      exact h]
    exact (measurableSet_periodGroup_eq p.val).preimage hF
  obtain ⟨tag, htag⟩ := exists_injective_nat Index
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (ℕ × Cantor × Quadrant s)
  have branchExists (p : Index) :
      BorelReducible (fun x y : fiber p => CommonFuture (F x) (F y))
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
    have hP := stratum p.val
    have hP' : BorelReducible (PeriodStratumRel D A p.val)
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
      by_cases hp : periodQuotientRank D p.val = 0
      · have h := hP.1 hp
        rw [hp]
        exact smooth_borelReducible_zero h
      · exact hP.2 (Nat.pos_of_ne_zero hp)
    obtain ⟨g, hg, hrel⟩ := hP'
    let emb (x : fiber p) : PeriodStratum D A p.val :=
      ⟨F x, (periodGroup_eq_iff_stratum _ _).mp (congrArg Subtype.val x.property)⟩
    exact ⟨g ∘ emb, hg.comp (hF.comp measurable_subtype_coe).subtype_mk,
      fun x y => hrel (emb x) (emb y)⟩
  choose g hg hrel using branchExists
  let branch (p : Index) (x : fiber p) : FreeArray s Cantor :=
    ⟨periodPad p.property code (tag p) (g p x).val,
      periodPad_free hinj (tag p) (g p x).property⟩
  have hbranch (p : Index) : Measurable (branch p) :=
    ((measurable_periodPad hcode (tag p)).comp (measurable_subtype_coe.comp (hg p))).subtype_mk
  let f (x : X) : FreeArray s Cantor := branch (idx x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    rw [show f ⁻¹' t = ⋃ p : Index, Subtype.val '' ((branch p) ⁻¹' t) by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨idx x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨p, z, hz, rfl⟩
        obtain ⟨z, hzP⟩ := z
        subst p
        exact hz]
    exact MeasurableSet.iUnion fun p =>
      (MeasurableEmbedding.subtype_coe (hfiber p)).measurableSet_image.mpr ((hbranch p) ht)
  · have same {p q : Index} (x : fiber p) (y : fiber q) (h : p = q) :
        CommonFuture (F x) (F y) ↔ FreeShiftRel s Cantor (branch p x) (branch q y) := by
      subst q
      exact (hrel p x y).trans (commonFuture_periodPad_same hinj (tag p) _ _)
    intro x y
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (Subtype.ext (periodGroup_eq_of_commonFuture h))).mp h
    · intro h
      have htag' : tag (idx x) = tag (idx y) := periodPad_tags_of_commonFuture hinj h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (htag htag')).mpr h

theorem freeReplacement_of_periodRanks (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (cantorRank : ∀ D P, PeriodRankReduces D Cantor P)
    (arbitraryRank : ∀ D P, PeriodRankReduces D A P) :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) := by
  constructor
  · intro d _
    exact glue_periodRanks id measurable_id
      (fun x => periodQuotientRank_le d (periodGroup x)) (cantorRank d)
  · intro D hD
    have h := glue_periodRanks (X := NonfreeArray D A) (s := D - 1)
      Subtype.val measurable_subtype_coe (fun x => by
        have hp : periodGroup x.val ≠ ⊥ := fun e => x.property ((periodGroup_eq_bot_iff x.val).mp e)
        have hr := periodQuotientRank_lt_of_ne_bot D (periodGroup x.val) hp
        omega) (arbitraryRank D)
    obtain ⟨f, hf, hr⟩ := h
    exact ⟨Subtype.val ∘ f, measurable_subtype_coe.comp hf, hr⟩

end HypersmoothCounterexamples.Comparisons
