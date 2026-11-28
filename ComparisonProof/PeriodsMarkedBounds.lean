import ComparisonProof.PeriodsMarkedSelection
import ComparisonProof.PeriodsPadding
import Mathlib.Data.Int.LeastGreatest

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def siteNormal {d : ℕ} (L : Fin d → ℤ) (a : Quadrant d) : ℤ :=
  NormalValue L (integralSite a)

@[simp] theorem siteNormal_add {d : ℕ} (L : Fin d → ℤ) (a b : Quadrant d) :
    siteNormal L (a + b) = siteNormal L a + siteNormal L b := by
  rw [siteNormal, integralSite_add, normalValue_add]
  rfl

theorem isCofinal_late_congr {d : ℕ} {A B : Quadrant d → Prop}
    (a b : Quadrant d) (n : ℕ)
    (h : ∀ u : Quadrant d, (∀ i, n ≤ u i) → (A (a + u) ↔ B (b + u))) :
    IsCofinal A ↔ IsCofinal B := by
  refine (isCofinal_add_iff a A).symm.trans ((?_ : (IsCofinal fun u => A (a + u)) ↔ (IsCofinal fun u => B (b + u))).trans (isCofinal_add_iff b B))
  constructor <;> intro hc m
  · obtain ⟨u, hu, hA⟩ := hc (max n m)
    exact ⟨u, fun i => (le_max_right n m).trans (hu i),
      (h u fun i => (le_max_left n m).trans (hu i)).mp hA⟩
  · obtain ⟨u, hu, hB⟩ := hc (max n m)
    exact ⟨u, fun i => (le_max_right n m).trans (hu i),
      (h u fun i => (le_max_left n m).trans (hu i)).mpr hB⟩

theorem isCofinal_mono {d : ℕ} {A B : Quadrant d → Prop} (hA : IsCofinal A)
    (h : ∀ u, A u → B u) : IsCofinal B := by
  intro n
  obtain ⟨u, hu, hAu⟩ := hA n
  exact ⟨u, hu, h u hAu⟩

theorem not_isCofinal_iff {d : ℕ} (P : Quadrant d → Prop) :
    ¬ IsCofinal P ↔ ∃ n, ∀ u, (∀ i, n ≤ u i) → ¬ P u := by
  classical
  unfold IsCofinal
  simp only [not_forall, not_exists, not_and]

def MarksAbove {d : ℕ} {X : Type u} (M : X → Quadrant d → Prop)
    (L : Fin d → ℤ) (x : X) (m : ℤ) : Prop :=
  IsCofinal fun u => M x u ∧ m ≤ siteNormal L u

theorem marksAbove_down {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {m n : ℤ} (hmn : m ≤ n) (h : MarksAbove M L x n) :
    MarksAbove M L x m :=
  isCofinal_mono h fun _ h => ⟨h.1, hmn.trans h.2⟩

theorem measurableSet_marksAbove {d : ℕ} {X : Type u} [MeasurableSpace X]
    {M : X → Quadrant d → Prop} (hM : ∀ u, MeasurableSet {x : X | M x u})
    (L : Fin d → ℤ) (m : ℤ) : MeasurableSet {x : X | MarksAbove M L x m} :=
  measurableSet_isCofinal fun u => (hM u).inter (MeasurableSet.const _)

theorem marksAbove_congr {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (x y : S) (a b : Quadrant d) (he : a +ᵥ x.val = b +ᵥ y.val) (m : ℤ) :
    MarksAbove M L x.val m ↔ MarksAbove M L y.val (m - (siteNormal L a - siteNormal L b)) := by
  obtain ⟨n, hn⟩ := hm x y a b he
  apply isCofinal_late_congr a b n
  intro u hu
  refine and_congr (hn u hu) ?_
  rw [siteNormal_add, siteNormal_add]
  omega

def FiniteMarksLevel {d : ℕ} {X : Type u} (M : X → Quadrant d → Prop)
    (L : Fin d → ℤ) (x : X) (m : ℤ) : Prop :=
  MarksAbove M L x m ∧ ¬ MarksAbove M L x (m + 1)

theorem finiteMarksLevel_unique {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {a b : ℤ}
    (ha : FiniteMarksLevel M L x a) (hb : FiniteMarksLevel M L x b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ha.2 (marksAbove_down (by omega) hb.1)
  · exact hb.2 (marksAbove_down (by omega) ha.1)

theorem finiteMarksLevel_exists {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} (habove : ∃ m, MarksAbove M L x m)
    (hbounded : ¬ ∀ m, MarksAbove M L x m) :
    ∃ m, FiniteMarksLevel M L x m := by
  classical
  obtain ⟨c, hc⟩ := not_forall.mp hbounded
  have bound (m : ℤ) (hm : MarksAbove M L x m) : m ≤ c := by
    by_contra! h
    exact hc (marksAbove_down h.le hm)
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd ⟨c, bound⟩ habove
  exact ⟨m, hm, fun h => by have := hmax _ h; omega⟩

theorem finiteMarksLevel_attains {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {m : ℤ} (hm : FiniteMarksLevel M L x m) :
    ∃ u : Quadrant d, M x u ∧ siteNormal L u = m := by
  obtain ⟨n, hn⟩ := (not_isCofinal_iff _).mp hm.2
  obtain ⟨u, hu, hM, hLo⟩ := hm.1 n
  have hHi : ¬ m + 1 ≤ siteNormal L u := fun h => hn u hu ⟨hM, h⟩
  exact ⟨u, hM, by omega⟩

theorem finiteMarksLevel_congr {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (x y : S) (a b : Quadrant d) (he : a +ᵥ x.val = b +ᵥ y.val) (m : ℤ) :
    FiniteMarksLevel M L x.val m ↔
      FiniteMarksLevel M L y.val (m - (siteNormal L a - siteNormal L b)) := by
  unfold FiniteMarksLevel
  rw [marksAbove_congr hm L x y a b he m, marksAbove_congr hm L x y a b he (m + 1)]
  rw [show (m + 1) - (siteNormal L a - siteNormal L b) = m - (siteNormal L a - siteNormal L b) + 1 by omega]

theorem lateMark_mono {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S T : Set X} (hTS : T ⊆ S) {M : X → Quadrant d → Prop}
    (h : LateMarkCorrespondence S M) : LateMarkCorrespondence T M :=
  fun x y a b he => h ⟨x.val, hTS x.property⟩ ⟨y.val, hTS y.property⟩ a b he

theorem lateMark_eventual_filter {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (h : LateMarkCorrespondence S M)
    {P : Quadrant d → Prop}
    (hP : ∀ x : S, ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → M x.val u → P u) :
    LateMarkCorrespondence S (fun x u => M x u ∧ P u) := by
  intro x y a b he
  obtain ⟨n, hn⟩ := h x y a b he
  obtain ⟨nx, hnx⟩ := hP x
  obtain ⟨ny, hny⟩ := hP y
  refine ⟨max (max n nx) ny, ?_⟩
  intro u hu
  have heq := hn u (fun i => by have := hu i; omega)
  have hx : ∀ i, nx ≤ (a + u) i := fun i => by
    have := hu i
    change nx ≤ a i + u i
    omega
  have hy : ∀ i, ny ≤ (b + u) i := fun i => by
    have := hu i
    change ny ≤ b i + u i
    omega
  exact ⟨fun h => ⟨heq.mp h.1, hny _ hy (heq.mp h.1)⟩,
    fun h => ⟨heq.mpr h.1, hnx _ hx (heq.mpr h.1)⟩⟩

theorem cofinal_eventual_filter {d : ℕ} {M P : Quadrant d → Prop} (h : IsCofinal M)
    (hP : ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → M u → P u) :
    IsCofinal (fun u => M u ∧ P u) := by
  obtain ⟨n, hn⟩ := hP
  intro m
  obtain ⟨u, hu, hM⟩ := h (max n m)
  exact ⟨u, fun i => (le_max_right n m).trans (hu i), hM,
    hn u (fun i => (le_max_left n m).trans (hu i)) hM⟩

/-- Glue two invariant pieces into one shift using a constant binary tag in each letter. -/
theorem borelReducible_invariant_split {X : Type u} [MeasurableSpace X]
    (E : X → X → Prop) (S T : Set X) (hT : MeasurableSet T) (r : ℕ)
    (hInv : ∀ (x y : S), E x.val y.val → (x.val ∈ T ↔ y.val ∈ T))
    (hLeft : BorelReducible (fun x y : ↥(S ∩ T) => E x.val y.val) (ShiftRel r Cantor))
    (hRight : BorelReducible (fun x y : ↥(S ∩ Tᶜ) => E x.val y.val) (ShiftRel r Cantor)) :
    BorelReducible (fun x y : S => E x.val y.val) (ShiftRel r Cantor) := by
  classical
  obtain ⟨f, hf, hrel⟩ := hLeft
  obtain ⟨g, hg, hger⟩ := hRight
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (Bool × Cantor × Quadrant r)
  let lhs := fun x : ↥(S ∩ T) => periodPad le_rfl code true (f x)
  let rhs := fun x : ↥(S ∩ Tᶜ) => periodPad le_rfl code false (g x)
  let h (x : S) := if p : x.val ∈ T then lhs ⟨x.val, x.property, p⟩
    else rhs ⟨x.val, x.property, p⟩
  have hL : Measurable lhs := (measurable_periodPad hcode true).comp hf
  have hR : Measurable rhs := (measurable_periodPad hcode false).comp hg
  refine ⟨h, ?_, ?_⟩
  · let T' : Set S := Subtype.val ⁻¹' T
    let f' (x : T') := lhs ⟨x.val.val, x.val.property, x.property⟩
    let g' (x : ↥(T'ᶜ)) := rhs ⟨x.val.val, x.val.property, x.property⟩
    have hf' : Measurable f' :=
      hL.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hg' : Measurable g' :=
      hR.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hT' : MeasurableSet T' := hT.preimage measurable_subtype_coe
    exact Measurable.dite hf' hg' hT'
  · intro x y
    by_cases hx : x.val ∈ T <;> by_cases hy : y.val ∈ T
    · simp only [h, dif_pos hx, dif_pos hy, lhs]
      exact (hrel ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩).trans
        (commonFuture_periodPad_same (hrs := le_rfl) hinj true _ _)
    · simp only [h, dif_pos hx, dif_neg hy, lhs, rhs]
      exact ⟨fun he => False.elim (hy ((hInv x y he).mp hx)),
        fun he => Bool.noConfusion (periodPad_tags_of_commonFuture hinj he)⟩
    · simp only [h, dif_neg hx, dif_pos hy, lhs, rhs]
      exact ⟨fun he => False.elim (hx ((hInv x y he).mpr hy)),
        fun he => Bool.noConfusion (periodPad_tags_of_commonFuture hinj he)⟩
    · simp only [h, dif_neg hx, dif_neg hy, rhs]
      exact (hger ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩).trans
        (commonFuture_periodPad_same (hrs := le_rfl) hinj false _ _)

end HypersmoothCounterexamples.Comparisons
