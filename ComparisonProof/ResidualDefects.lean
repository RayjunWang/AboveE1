import ComparisonProof.PeriodsMarks
import ComparisonProof.PartitionGluing
import Solutions.ComparisonPeriods

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem free_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (h : CommonFuture x y) : HasFreeTranslates x ↔ HasFreeTranslates y := by
  rw [← periodGroup_eq_bot_iff, ← periodGroup_eq_bot_iff, periodGroup_eq_of_commonFuture h]

theorem residual_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) :
    HasResidualDisagreements x ↔ HasResidualDisagreements y := by
  constructor
  · intro h L hL t ht hzero
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mp (h L hL t ht hzero)
  · intro h L hL t ht hzero
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mpr (h L hL t ht hzero)

theorem strongResidual_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) :
    HasStrongResidualDisagreements x ↔ HasStrongResidualDisagreements y := by
  constructor
  · intro h L hL t ht
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mp (h L hL t ht)
  · intro h L hL t ht
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mpr (h L hL t ht)

abbrev MarkTest (d : ℕ) := (Fin d → ℤ) → (Fin d → ℤ) → Prop

abbrev MarkDefectIndex (d : ℕ) := Option ((Fin d → ℤ) × (Fin d → ℤ))

/-- In the marked complement, a nonfree array has the distinguished defect.
A free array has a defect indexed by one affine-level test that it fails. -/
def markDefect {d : ℕ} (test : MarkTest d) (x : Quadrant d → Bool) :
    MarkDefectIndex d → Prop
  | none => ¬ HasFreeTranslates x
  | some (L, h) => HasFreeTranslates x ∧ TwoSidedNormal L ∧ h ≠ 0 ∧ test L h ∧
      ¬ HasCofinalLevelDisagreements x L h

def defectiveArrays {d : ℕ} (test : MarkTest d) : Set (Quadrant d → Bool) :=
  {x | ∃ i, markDefect test x i}

theorem markDefect_commonFuture {d : ℕ} (test : MarkTest d) {x y : Quadrant d → Bool}
    (h : CommonFuture x y) (i : MarkDefectIndex d) :
    markDefect test x i ↔ markDefect test y i := by
  cases i with
  | none => exact not_congr (free_of_commonFuture_iff h)
  | some pair =>
    rcases pair with ⟨L, t⟩
    simp only [markDefect, free_of_commonFuture_iff h,
      hasCofinalLevelDisagreements_commonFuture_iff L t h]

theorem measurableSet_markDefect {d : ℕ} (test : MarkTest d) (i : MarkDefectIndex d) :
    MeasurableSet {x | markDefect test x i} := by
  cases i with
  | none => exact (measurableSet_hasFreeTranslates (A := Bool)).compl
  | some pair =>
    rcases pair with ⟨L, h⟩
    exact (measurableSet_hasFreeTranslates (A := Bool)).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_hasCofinalLevelDisagreements (A := Bool) L h).compl)))

theorem measurableSet_defectiveArrays {d : ℕ} (test : MarkTest d) :
    MeasurableSet (defectiveArrays test) := by
  rw [show defectiveArrays test = ⋃ i : MarkDefectIndex d, {x | markDefect test x i} by
    ext x
    simp [defectiveArrays]]
  exact MeasurableSet.iUnion (measurableSet_markDefect test)

theorem residual_defective_iff {d : ℕ} (x : Quadrant d → Bool) :
    x ∈ defectiveArrays (fun L h => NormalValue L h = 0) ↔
      ¬ (HasFreeTranslates x ∧ HasResidualDisagreements x) := by
  classical
  change (∃ i, markDefect (fun L h => NormalValue L h = 0) x i) ↔ _
  by_cases hfree : HasFreeTranslates x
  · simp only [hfree, true_and]
    constructor
    · rintro ⟨i, hi⟩ hr
      cases i with
      | none => exact hi hfree
      | some p =>
        rcases p with ⟨L, h⟩
        exact hi.2.2.2.2 (hr L hi.2.1 h hi.2.2.1 hi.2.2.2.1)
    · intro hr
      unfold HasResidualDisagreements at hr
      push_neg at hr
      obtain ⟨L, hL, h, hn, hz, hnC⟩ := hr
      exact ⟨some (L, h), hfree, hL, hn, hz, hnC⟩
  · exact ⟨fun _ h => hfree h.1, fun _ => ⟨none, hfree⟩⟩

theorem strong_defective_iff {d : ℕ} (hd : 2 ≤ d) (x : Quadrant d → Bool) :
    x ∈ defectiveArrays (fun _ _ => True) ↔ ¬ HasStrongResidualDisagreements x := by
  classical
  change (∃ i, markDefect (fun _ _ => True) x i) ↔ _
  by_cases hfree : HasFreeTranslates x
  · constructor
    · rintro ⟨i, hi⟩ hr
      cases i with
      | none => exact hi hfree
      | some p =>
        rcases p with ⟨L, h⟩
        exact hi.2.2.2.2 (hr L hi.2.1 h hi.2.2.1)
    · intro hr
      unfold HasStrongResidualDisagreements at hr
      push_neg at hr
      obtain ⟨L, hL, h, hn, hnC⟩ := hr
      exact ⟨some (L, h), hfree, hL, hn, True.intro, hnC⟩
  · exact ⟨fun _ h => hfree (strongResidual_free hd h), fun _ => ⟨none, hfree⟩⟩

abbrev FailedLevelArray {d : ℕ} (L h : Fin d → ℤ) :=
  {x : Quadrant d → Bool // HasFreeTranslates x ∧ ¬ HasCofinalLevelDisagreements x L h}

def FailedLevelRel {d : ℕ} (L h : Fin d → ℤ) (x y : FailedLevelArray L h) : Prop :=
  CommonFuture x.val y.val


/-- Reduction of the complement by its first failing affine-level test.
The level-reduction theorem is needed only on the free branches. -/
theorem defectiveArrays_reduce {D : ℕ} (hD : 2 ≤ D) (test : MarkTest D)
    (plane : ∀ L h : Fin D → ℤ, TwoSidedNormal L → h ≠ 0 →
      BorelReducible (FailedLevelRel L h) (ShiftRel (D - 1) Cantor)) :
    BorelReducible (fun x y : defectiveArrays test => CommonFuture x.val y.val)
      (ShiftRel (D - 1) Cantor) := by
  classical
  let X := defectiveArrays test
  let I := MarkDefectIndex D
  letI : Encodable I := Encodable.ofCountable I
  let pick (x : X) (n : ℕ) : Prop :=
    ∃ q : I, (Encodable.decode n : Option I) = some q ∧ markDefect test x.val q
  have exist (x : X) : ∃ n, pick x n := by
    obtain ⟨q, hq⟩ := x.property
    exact ⟨Encodable.encode q, q, Encodable.encodek q, hq⟩
  let index (x : X) := Nat.find (exist x)
  have hm : Measurable index := by
    refine measurable_find exist fun n => ?_
    cases h : (Encodable.decode n : Option I) with
    | none =>
      simpa [pick, h] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
    | some q =>
      simpa [pick, h] using (measurableSet_markDefect test q).preimage
        (measurable_subtype_coe : Measurable (Subtype.val : X → _))
  refine countable_partition_to_cantorShift index hm ?_ ?_
  · intro x y h
    refine least_index_eq_of_iff (exist x) (exist y) fun n => ?_
    change (∃ q, (Encodable.decode n : Option I) = some q ∧ markDefect test x.val q) ↔
      (∃ q, (Encodable.decode n : Option I) = some q ∧ markDefect test y.val q)
    exact exists_congr fun q => and_congr_right fun _ => markDefect_commonFuture test h q
  · intro n
    let S := {x : X // index x = n}
    have spec (x : X) (k : ℕ) (hk : index x = k) : pick x k :=
      hk ▸ Nat.find_spec (exist x)
    have hpick (x : S) : pick x.val n := spec x.val n x.property
    have valMeas : Measurable (fun x : S => x.val.val) :=
      measurable_subtype_coe.comp measurable_subtype_coe
    cases hdec : (Encodable.decode n : Option I) with
    | none =>
      exact ⟨fun _ => fun _ _ => false, measurable_const, fun x _ =>
        (by simpa [pick, hdec] using hpick x : False).elim⟩
    | some q =>
      have condition (x : S) : markDefect test x.val.val q := by
        simpa [pick, hdec] using hpick x
      cases q with
      | none =>
        let f (x : S) : NonfreeArray D Bool := ⟨x.val.val, condition x⟩
        have h : BorelReducible (fun x y : S => CommonFuture x.val.val y.val)
            (NonfreeRel D Bool) := ⟨f, valMeas.subtype_mk, fun _ _ => Iff.rfl⟩
        exact h.trans ((freeReplacement Bool).2 D hD)
      | some pair =>
        obtain ⟨L, h⟩ := pair
        by_cases both : TwoSidedNormal L ∧ h ≠ 0
        · let f (x : S) : FailedLevelArray L h := ⟨x.val.val,
            (condition x).1, (condition x).2.2.2.2⟩
          have hf : BorelReducible (fun x y : S => CommonFuture x.val.val y.val)
              (FailedLevelRel L h) := ⟨f, valMeas.subtype_mk, fun _ _ => Iff.rfl⟩
          exact hf.trans (plane L h both.1 both.2)
        · exact ⟨fun _ => fun _ _ => false, measurable_const, fun x _ =>
            (both ⟨(condition x).2.1, (condition x).2.2.1⟩).elim⟩

theorem residualDisjointSum_of_levelReduction (d : ℕ) (hd : 2 ≤ d)
    (plane : ∀ L h : Fin (d + 1) → ℤ, TwoSidedNormal L → h ≠ 0 →
      BorelReducible (FailedLevelRel L h) (ShiftRel d Cantor)) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) := by
  let test : MarkTest (d + 1) := fun L h => NormalValue L h = 0
  let P := defectiveArrays test
  have hp : MeasurableSet P := measurableSet_defectiveArrays test
  have inv (x y : Quadrant (d + 1) → Bool) (h : ShiftRel (d + 1) Bool x y) :
      x ∈ P ↔ y ∈ P :=
    exists_congr (markDefect_commonFuture test h)
  have left : BorelReducible (fun x y : P => CommonFuture x.val y.val) (ShiftRel d Cantor) :=
    defectiveArrays_reduce (by omega) test plane
  have right : BorelReducible (fun x y : (Pᶜ : Set _) => CommonFuture x.val y.val)
      (ResidualRel (d + 1)) := by
    let f (x : (Pᶜ : Set _)) : ResidualArray (d + 1) := ⟨x.val, Classical.not_not.mp
      (fun hf => x.property ((residual_defective_iff x.val).mpr hf))⟩
    exact ⟨f, measurable_subtype_coe.subtype_mk, fun _ _ => Iff.rfl⟩
  refine ⟨(borelReducible_complement_split _ P hp inv).trans (borelReducible_sum_map left right), ?_⟩
  have after : BorelReducible (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) :=
    borelReducible_from_subtype _ _
  exact (borelReducible_sum_map (cantorShift_to_successorBinary d) after).trans
    (binaryShift_absorbs_sum (Fin.last d))

end HypersmoothCounterexamples.Comparisons

