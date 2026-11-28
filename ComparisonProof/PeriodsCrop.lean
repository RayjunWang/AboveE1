import ComparisonProof.PeriodsMarks
import Mathlib.Order.WellFoundedSet

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def periodDiagonal (d n : ℕ) : Quadrant d := fun _ => n

theorem quadrant_add_sub_of_le {d : ℕ} {a b : Quadrant d} (h : a ≤ b) :
    a + (b - a) = b := by
  funext i
  exact Nat.add_sub_of_le (h i)

theorem periodDiagonal_monotone (d : ℕ) : Monotone (periodDiagonal d) :=
  fun _ _ h _ => h

/-- Equal difference and enough padding convert a witnessing crop into any chosen pair. -/
theorem period_crop_eventually {d : ℕ} {A : Type u} {x : Quadrant d → A} {a b : Quadrant d}
    (h : cropDifference a b ∈ periodGroup x) :
    ∃ n : ℕ, ∀ m ≥ n,
      forward (a + periodDiagonal d m) x = forward (b + periodDiagonal d m) x := by
  obtain ⟨p, q, hpq, hh⟩ := h
  obtain ⟨N, hp⟩ := exists_diagonal_bound p
  refine ⟨N, fun m hm => ?_⟩
  let c := periodDiagonal d m
  have hle : p ≤ a + c := fun i => by
    change p i ≤ a i + m
    have := hp i
    omega
  let v := (a + c) - p
  have hav : p + v = a + c := quadrant_add_sub_of_le hle
  have hab : a + q = p + b := (signedCrop_eq_iff_add a b p q).mp hh.symm
  have hbv : q + v = b + c := by
    apply add_left_cancel (a := p)
    calc
      p + (q + v) = p + v + q := by abel
      _ = a + c + q := by rw [hav]
      _ = (a + q) + c := by abel
      _ = p + (b + c) := by rw [hab, add_assoc]
  rw [← hav, ← hbv, add_comm p v, add_comm q v,
    ← quadrantForward_add, ← quadrantForward_add, hpq]

/-- A nonzero pair representing the lattice congruence. -/
def PeriodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : Set (Quadrant d × Quadrant d) :=
  {t | t ≠ 0 ∧ cropDifference t.1 t.2 ∈ P}

theorem finite_minimal_periodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    {t | Minimal (· ∈ PeriodPairs P) t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb hab hab'
  exact hab (le_antisymm hab' (hb.2 ha.1 hab'))

theorem crop_of_minimal_periodPairs {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (n : ℕ) (c : Quadrant d := periodDiagonal d n)
    (hmin : ∀ t, Minimal (· ∈ PeriodPairs (periodGroup x)) t →
      forward (t.1 + c) x = forward (t.2 + c) x) :
    ∀ a b : Quadrant d, cropDifference a b ∈ periodGroup x →
      forward (a + c) x = forward (b + c) x := by
  have hPWO : (PeriodPairs (periodGroup x)).IsPWO :=
    Set.isPWO_univ_iff.mpr (inferInstance : WellQuasiOrderedLE (Quadrant d × Quadrant d)) |>.mono
      (Set.subset_univ _)
  letI : WellFoundedLT (Quadrant d × Quadrant d) :=
    WellQuasiOrderedLE.to_wellFoundedLT
  have H (t : Quadrant d × Quadrant d) : cropDifference t.1 t.2 ∈ periodGroup x →
      forward (t.1 + c) x = forward (t.2 + c) x := by
    refine wellFounded_lt.induction (C := fun t : Quadrant d × Quadrant d =>
      cropDifference t.1 t.2 ∈ periodGroup x →
        forward (t.1 + c) x = forward (t.2 + c) x) t ?_
    intro t ih
    ·
      intro ht
      by_cases hzero : t = 0
      · rw [hzero]
        rfl
      obtain ⟨q, hqt, hq⟩ := hPWO.exists_le_minimal ⟨hzero, ht⟩
      let s : Quadrant d × Quadrant d := (t.1 - q.1, t.2 - q.2)
      have eq₁ : q.1 + s.1 = t.1 := quadrant_add_sub_of_le hqt.1
      have eq₂ : q.2 + s.2 = t.2 := quadrant_add_sub_of_le hqt.2
      have hqs : q + s = t := Prod.ext eq₁ eq₂
      have hslt : s < t := by
        apply lt_of_le_of_ne
        · exact ⟨fun i => Nat.sub_le _ _, fun i => Nat.sub_le _ _⟩
        · intro hs
          have hz : q + t = 0 + t := by rw [← hs, hqs, zero_add, hs]
          exact hq.1.1 (add_right_cancel hz)
      have hsum : cropDifference q.1 q.2 + cropDifference s.1 s.2 =
          cropDifference t.1 t.2 := by
        rw [← signedCrop_add, eq₁, eq₂]
      have hsP : cropDifference s.1 s.2 ∈ periodGroup x := by
        have hp := (periodGroup x).sub_mem ht hq.1.2
        rw [← hsum, add_comm, add_sub_cancel_right] at hp
        exact hp
      have hqeq := hmin q hq
      have hseq := ih s hslt hsP
      calc
        forward (t.1 + c) x = forward s.1 (forward (q.1 + c) x) := by
          rw [quadrantForward_add, ← eq₁]
          congr 1
          abel
        _ = forward q.2 (forward (s.1 + c) x) := by
          rw [hqeq, quadrantForward_add, quadrantForward_add]
          congr 1
          abel
        _ = forward (t.2 + c) x := by
          rw [hseq, quadrantForward_add, ← eq₂, add_assoc]
  exact fun a b => H (a, b)

def PeriodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) : Prop :=
  ∀ a b : Quadrant d, cropDifference a b ∈ P →
    forward (a + periodDiagonal d n) x = forward (b + periodDiagonal d n) x

theorem exists_periodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    ∃ n, PeriodCropWorks x (periodGroup x) n := by
  classical
  let S := (finite_minimal_periodPairs (periodGroup x)).toFinset
  have hN (q : Quadrant d × Quadrant d) :
      Minimal (· ∈ PeriodPairs (periodGroup x)) q →
        ∃ n, ∀ m ≥ n, forward (q.1 + periodDiagonal d m) x =
          forward (q.2 + periodDiagonal d m) x :=
    fun h => period_crop_eventually h.1.2
  let N (q : Quadrant d × Quadrant d) := if h : Minimal (· ∈ PeriodPairs (periodGroup x)) q
    then (hN q h).choose else 0
  let n := S.sup N
  refine ⟨n, crop_of_minimal_periodPairs x n _ fun q hq => ?_⟩
  have hqS : q ∈ S := (Set.Finite.mem_toFinset _).mpr hq
  have hle : N q ≤ n := Finset.le_sup (f := N) hqS
  simp only [N, dif_pos hq] at hle
  exact (hN q hq).choose_spec _ hle

theorem measurableSet_periodCropWorks {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) :
    MeasurableSet {x : Quadrant d → A | PeriodCropWorks x P n} := by
  rw [show {x : Quadrant d → A | PeriodCropWorks x P n} =
      ⋂ a : Quadrant d, ⋂ b : Quadrant d, ⋂ (_ : cropDifference a b ∈ P),
        ⋂ u : Quadrant d, {x | x (u + (a + periodDiagonal d n)) =
          x (u + (b + periodDiagonal d n))} by
    ext x
    simp only [PeriodCropWorks, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h a b hab u => congrFun (h a b hab) u, fun h a b hab => funext (h a b hab)⟩]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)

theorem periodStratum_exists_periodCropWorks {d : ℕ} {A : Type u}
    (P : AddSubgroup (Fin d → ℤ)) (x : PeriodStratum d A P) :
    ∃ n, PeriodCropWorks x.val P n := by
  have hP := (periodGroup_eq_iff_stratum P x.val).mpr x.property
  obtain ⟨n, hn⟩ := exists_periodCropWorks x.val
  exact ⟨n, fun a b h => hn a b (hP.symm ▸ h)⟩

noncomputable def canonicalPeriodDepth {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) : ℕ :=
  letI : ∀ n, Decidable (PeriodCropWorks x.val P n) := Classical.decPred _
  Nat.find (periodStratum_exists_periodCropWorks P x)

theorem canonicalPeriodDepth_spec {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) :
    PeriodCropWorks x.val P (canonicalPeriodDepth x) := by
  classical
  exact Nat.find_spec (periodStratum_exists_periodCropWorks P x)

theorem measurable_canonicalPeriodDepth {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) :
    Measurable (canonicalPeriodDepth (P := P) (A := A)) := by
  classical
  exact measurable_find (periodStratum_exists_periodCropWorks P) fun n =>
    (measurableSet_periodCropWorks P n).preimage measurable_subtype_coe

end HypersmoothCounterexamples.Comparisons
