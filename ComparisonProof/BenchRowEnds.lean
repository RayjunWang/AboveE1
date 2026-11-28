import ComparisonProof.BenchPlanarBasics
import ComparisonProof.BenchRowWalkIntersection

set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

def StableRowFrom {A : Type*} (r : ℕ → A) (a : ℕ) : Prop :=
  ∀ i, a ≤ i → r i = r (i+1)

theorem stableRowFrom_mono {A : Type*} {r : ℕ → A} {a b : ℕ}
    (hab : a ≤ b) (ha : StableRowFrom r a) : StableRowFrom r b :=
  fun _ hi => ha _ (hab.trans hi)

theorem stableRowFrom_iff_same {A : Type*} {r : ℕ → A} {a : ℕ} :
    StableRowFrom r a ↔ ∀ i ≥ a, r i = r a := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    induction j with
    | zero => simp
    | succ j ih =>
      exact (h (a+j) (Nat.le_add_right _ _)).symm.trans (ih (Nat.le_add_right _ _))
  · intro h i hi
    exact (h i hi).trans (h (i+1) (hi.trans (Nat.le_succ _))).symm

theorem stableRowFrom_shift {A : Type*} (r : ℕ → A) (a s : ℕ) :
    StableRowFrom (fun i => r (i+s)) a ↔ StableRowFrom r (a+s) := by
  constructor
  · intro h i hi
    have hs : s ≤ i := (Nat.le_add_left _ _).trans hi
    have ht : a ≤ i-s := by omega
    simpa only [Nat.sub_add_cancel hs, Nat.add_right_comm] using h (i-s) ht
  · intro h i hi
    simpa only [Nat.add_right_comm] using h (i+s) (Nat.add_le_add_right hi s)

theorem measurableSet_stableRowFrom {A : Type*} [MeasurableSpace A] [MeasurableEq A] (a : ℕ) :
    MeasurableSet {r : ℕ → A | StableRowFrom r a} := by
  change MeasurableSet {r : ℕ → A | ∀ i, a ≤ i → r i = r (i+1)}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply (i+1))

def RowEndsUnbounded {A : Type*} (x : ℕ → ℕ → A) : Prop :=
  ∀ a b : ℕ, ∃ j > b, ¬ StableRowFrom (x j) a

theorem measurableSet_rowEndsUnbounded {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : ℕ → ℕ → A | RowEndsUnbounded x} := by
  change MeasurableSet {x : ℕ → ℕ → A | ∀ a b : ℕ, ∃ j > b, ¬ StableRowFrom (x j) a}
  simp only [Set.setOf_forall, Set.setOf_exists, Set.setOf_and]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j =>
    (MeasurableSet.const _).inter ((measurableSet_stableRowFrom a).compl.preimage (measurable_pi_apply j))

theorem rowEndsUnbounded_shift {A : Type*} (x : ℕ → ℕ → A) (p : ℕ × ℕ) :
    RowEndsUnbounded (fun j i => x (j+p.2) (i+p.1)) ↔ RowEndsUnbounded x := by
  constructor
  · intro h a b
    obtain ⟨j,hj,hn⟩ := h a b
    refine ⟨j+p.2, by omega, fun hs => hn ?_⟩
    exact (stableRowFrom_shift _ _ _).mpr (stableRowFrom_mono (Nat.le_add_right _ _) hs)
  · intro h a b
    obtain ⟨j,hj,hn⟩ := h (a+p.1) (b+p.2)
    refine ⟨j-p.2, by omega, fun hs => hn ?_⟩
    simpa only [Nat.sub_add_cancel (by omega : p.2 ≤ j)] using (stableRowFrom_shift _ _ _).mp hs

theorem rowEndWitness_shift {A : Type*} {r : ℕ → A} {a s : ℕ}
    (hSa : s < a) (hs : StableRowFrom r a) (hbefore : r (a-1) ≠ r a) :
    StableRowFrom (fun i => r (i+s)) (a-s) ∧
      r (a-s-1+s) ≠ r (a-s+s) := by
  refine ⟨(stableRowFrom_shift _ _ _).mpr ?_, ?_⟩
  · rwa [Nat.sub_add_cancel hSa.le]
  · simpa only [show a-s-1+s = a-1 by omega, Nat.sub_add_cancel hSa.le] using hbefore

theorem rowEndWitness_unique {A : Type*} {r : ℕ → A} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hSa : StableRowFrom r a) (hSb : StableRowFrom r b)
    (hna : r (a-1) ≠ r a) (hnb : r (b-1) ≠ r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have ht := hSa (b-1) (by omega)
    rw [Nat.sub_add_cancel hb] at ht
    exact (hnb ht).elim
  · exact h
  · have ht := hSb (a-1) (by omega)
    rw [Nat.sub_add_cancel ha] at ht
    exact (hna ht).elim

end HypersmoothCounterexamples.Comparisons
