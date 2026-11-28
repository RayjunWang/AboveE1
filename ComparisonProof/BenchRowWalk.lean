import ComparisonProof.BenchRowEnds

set_option autoImplicit false
open Set
open scoped Classical

namespace HypersmoothCounterexamples.Comparisons

def RowsAdmitWalk {A : Type*} (x : ℕ → ℕ → A) : Prop :=
  (∀ j, ∃ a, StableRowFrom (x j) a) ∧ RowEndsUnbounded x

abbrev RowWalkInput (A : Type*) := {x : ℕ → ℕ → A // RowsAdmitWalk x}

theorem measurableSet_rowsAdmitWalk {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : ℕ → ℕ → A | RowsAdmitWalk x} := by
  apply MeasurableSet.inter _ measurableSet_rowEndsUnbounded
  change MeasurableSet {x : ℕ → ℕ → A | ∀ j : ℕ, ∃ a, StableRowFrom (x j) a}
  simp only [Set.setOf_forall, Set.setOf_exists]
  exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun a =>
    (measurableSet_stableRowFrom a).preimage (measurable_pi_apply j)

noncomputable def rowEnd {A : Type*} (x : RowWalkInput A) (j : ℕ) : ℕ :=
  Nat.find (x.property.1 j)

theorem rowEnd_measurable {A : Type*} [MeasurableSpace A] [MeasurableEq A] (j : ℕ) :
    Measurable (fun x : RowWalkInput A => rowEnd x j) :=
  measurable_find (fun (x : RowWalkInput A) => x.property.1 j) fun a =>
    (measurableSet_stableRowFrom a).preimage ((measurable_pi_apply j).comp measurable_subtype_coe)

theorem rowEnd_stable {A : Type*} (x : RowWalkInput A) (j : ℕ) :
    StableRowFrom (x.val j) (rowEnd x j) :=
  Nat.find_spec (x.property.1 j)

theorem rowEnd_change {A : Type*} (x : RowWalkInput A) (j : ℕ) (hj : 0 < rowEnd x j) :
    x.val j (rowEnd x j - 1) ≠ x.val j (rowEnd x j) := by
  intro he
  have hstable : StableRowFrom (x.val j) (rowEnd x j - 1) := by
    intro i hi
    by_cases h : rowEnd x j ≤ i
    · exact rowEnd_stable x j i h
    · have e : i = rowEnd x j - 1 := by omega
      rw [e, Nat.sub_add_cancel hj]
      exact he
  have hle := Nat.find_min' (x.property.1 j) hstable
  change rowEnd x j ≤ rowEnd x j - 1 at hle
  omega

private theorem rowWalk_move_exists {A : Type*} (x : RowWalkInput A) (v : ℕ × ℕ) :
    ∃ j, v.2 < j ∧ v.1 < rowEnd x j := by
  obtain ⟨j,hj,hBad⟩ := x.property.2 v.1 v.2
  exact ⟨j,hj,lt_of_not_ge fun h => hBad (stableRowFrom_mono h (rowEnd_stable x j))⟩

private noncomputable def rowWalk_move {A : Type*} (x : RowWalkInput A) (v : ℕ × ℕ) : ℕ × ℕ :=
  let j := Nat.find (rowWalk_move_exists x v)
  (rowEnd x j, j)

private theorem rowWalk_move_measurable {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (fun p : RowWalkInput A × (ℕ × ℕ) => rowWalk_move p.1 p.2) := by
  let P (p : RowWalkInput A × (ℕ × ℕ)) (j : ℕ) := p.2.2 < j ∧ p.2.1 < rowEnd p.1 j
  have hm (j : ℕ) : MeasurableSet {p | P p j} := by
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_snd.snd measurable_const
    · exact measurableSet_lt measurable_snd.fst ((rowEnd_measurable j).comp measurable_fst)
  have he (p : RowWalkInput A × (ℕ × ℕ)) : ∃ j, P p j := rowWalk_move_exists p.1 p.2
  have hg (k : ℕ) : Measurable (fun p : RowWalkInput A × (ℕ × ℕ) => rowEnd p.1 k) :=
    (rowEnd_measurable k).comp measurable_fst
  have hF := Measurable.find (f := fun k p => rowEnd p.1 k) (p := fun k p => P p k) hg hm he
  exact hF.prodMk (measurable_find he hm)

noncomputable def rowWalk {A : Type*} (x : RowWalkInput A) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => rowWalk_move x (rowWalk x n)

theorem rowWalk_measurable {A : Type*} [MeasurableSpace A] [MeasurableEq A] (n : ℕ) :
    Measurable (fun x : RowWalkInput A => rowWalk x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact rowWalk_move_measurable.comp (measurable_id.prodMk ih)

theorem rowWalk_strict {A : Type*} (x : RowWalkInput A) :
    StrictMono (fun n => (rowWalk x n).1) ∧ StrictMono (fun n => (rowWalk x n).2) := by
  constructor <;> apply strictMono_nat_of_lt_succ
  · exact fun n => (Nat.find_spec (rowWalk_move_exists x (rowWalk x n))).2
  · exact fun n => (Nat.find_spec (rowWalk_move_exists x (rowWalk x n))).1

theorem rowWalk_fst_eq {A : Type*} (x : RowWalkInput A) (n : ℕ) (hn : 0 < n) :
    (rowWalk x n).1 = rowEnd x (rowWalk x n).2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem rowWalk_next_le {A : Type*} (x : RowWalkInput A) (n j : ℕ)
    (hj : (rowWalk x n).2 < j) (h : (rowWalk x n).1 < rowEnd x j) :
    (rowWalk x (n+1)).2 ≤ j :=
  Nat.find_min' (rowWalk_move_exists x (rowWalk x n)) ⟨hj,h⟩

/-- Last changes strictly inside a common tail occur at the same coordinates in both charts. -/
theorem rowEnd_match {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ) (b : ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1))
    (hx : p.1 < rowEnd x (b+p.2)) :
    rowEnd y (b+q.2) = rowEnd x (b+p.2) - p.1 + q.1 := by
  let a := rowEnd x (b+p.2)
  obtain ⟨hs, hd⟩ := rowEndWitness_shift hx (rowEnd_stable x (b+p.2))
    (rowEnd_change x _ (Nat.zero_lt_of_lt hx))
  have hEq : (fun i => x.val (b+p.2) (i+p.1)) = (fun i => y.val (b+q.2) (i+q.1)) :=
    funext (he b)
  have hStable : StableRowFrom (y.val (b+q.2)) (a-p.1+q.1) :=
    (stableRowFrom_shift _ _ _).mp (hEq ▸ hs)
  have hBefore : y.val (b+q.2) (a-p.1+q.1-1) ≠ y.val (b+q.2) (a-p.1+q.1) := by
    change x.val (b+p.2) (a-p.1-1+p.1) ≠ x.val (b+p.2) (a-p.1+p.1) at hd
    have ha : a-p.1+q.1-1 = a-p.1-1+q.1 := by dsimp [a] at *; omega
    rw [ha, ← he b (a-p.1-1), ← he b (a-p.1)]
    exact hd
  have hp : 0 < a-p.1+q.1 := by dsimp [a] at *; omega
  have hY : 0 < rowEnd y (b+q.2) := by
    by_contra! hz
    apply hBefore
    have hr := rowEnd_stable y (b+q.2) (a-p.1+q.1-1) (by omega)
    rwa [Nat.sub_add_cancel hp] at hr
  exact rowEndWitness_unique hY hp (rowEnd_stable y _) hStable (rowEnd_change y _ hY) hBefore

theorem rowEnd_of_crop {A : Type*} (x y : RowWalkInput A) (p : ℕ × ℕ)
    (he : ∀ j i, y.val j i = x.val (j+p.2) (i+p.1)) (b : ℕ) :
    rowEnd y b = rowEnd x (b+p.2) - p.1 := by
  let a := rowEnd x (b+p.2)
  have e : y.val b = (fun i => x.val (b+p.2) (i+p.1)) := funext (he b)
  have h1 : StableRowFrom (y.val b) (a-p.1) := by
    rw [e, stableRowFrom_shift]
    exact stableRowFrom_mono (by omega : a ≤ a-p.1+p.1) (rowEnd_stable x _)
  have h2 : StableRowFrom (x.val (b+p.2)) (rowEnd y b+p.1) := by
    rw [← stableRowFrom_shift, ← e]
    exact rowEnd_stable y b
  have hY : rowEnd y b ≤ a-p.1 := Nat.find_min' (y.property.1 b) h1
  have hX : a ≤ rowEnd y b+p.1 := Nat.find_min' (x.property.1 _) h2
  omega

theorem rowWalk_move_of_crop {A : Type*} (x y : RowWalkInput A) (p v : ℕ × ℕ)
    (he : ∀ j i, y.val j i = x.val (j+p.2) (i+p.1)) :
    rowWalk_move x (v+p) = rowWalk_move y v + p := by
  let jx := Nat.find (rowWalk_move_exists x (v+p))
  let jy := Nat.find (rowWalk_move_exists y v)
  have hX : v.2+p.2 < jx ∧ v.1+p.1 < rowEnd x jx :=
    Nat.find_spec (rowWalk_move_exists x (v+p))
  have hY : v.2 < jy ∧ v.1 < rowEnd y jy := Nat.find_spec (rowWalk_move_exists y v)
  have h1 : jx ≤ jy+p.2 := Nat.find_min' (rowWalk_move_exists x (v+p)) (by
    change v.2+p.2 < jy+p.2 ∧ v.1+p.1 < rowEnd x (jy+p.2)
    have heq := rowEnd_of_crop x y p he jy
    omega)
  have h2 : jy ≤ jx-p.2 := Nat.find_min' (rowWalk_move_exists y v) (by
    have heq := rowEnd_of_crop x y p he (jx-p.2)
    rw [Nat.sub_add_cancel (by omega : p.2 ≤ jx)] at heq
    omega)
  have hj : jx = jy+p.2 := by omega
  apply Prod.ext
  · change rowEnd x jx = rowEnd y jy+p.1
    have heq := rowEnd_of_crop x y p he jy
    rw [← hj] at heq
    omega
  · exact hj

theorem rowWalk_next_crop {A : Type*} (x y : RowWalkInput A) (n : ℕ)
    (he : ∀ j i, y.val j i = x.val (j+(rowWalk x n).2) (i+(rowWalk x n).1)) :
    rowWalk x (n+1) = rowWalk y 1 + rowWalk x n := by
  have h := rowWalk_move_of_crop x y (rowWalk x n) 0 he
  rw [zero_add] at h
  exact h

end HypersmoothCounterexamples.Comparisons
