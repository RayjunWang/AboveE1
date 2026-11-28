import ComparisonProof.BenchRowWalk

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private def walkDepth (p : ℕ × ℕ) : ℕ := max p.1 p.2 + 1

private theorem walkDepth_fst {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    p.1 < (rowWalk x (m+walkDepth p)).1 := by
  have hp : p.1 < walkDepth p := Nat.lt_succ_of_le (le_max_left _ _)
  exact hp.trans_le ((Nat.le_add_left _ m).trans ((rowWalk_strict x).1.id_le (m+walkDepth p)))

private theorem walkDepth_snd {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    p.2 < (rowWalk x (m+walkDepth p)).2 := by
  have hp : p.2 < walkDepth p := Nat.lt_succ_of_le (le_max_right _ _)
  exact hp.trans_le ((Nat.le_add_left _ m).trans ((rowWalk_strict x).2.id_le (m+walkDepth p)))

private noncomputable def walkX {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :=
  (rowWalk x (m+walkDepth p)).1-p.1

private noncomputable def walkY {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :=
  (rowWalk x (m+walkDepth p)).2-p.2

private theorem walkX_strict {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) :
    StrictMono (walkX x p) := by
  intro i j hij
  have h := (rowWalk_strict x).1 (Nat.add_lt_add_right hij (walkDepth p))
  have hi := walkDepth_fst x p i
  change _ - p.1 < _ - p.1
  dsimp at h
  exact Nat.sub_lt_sub_right hi.le h

private theorem walkY_strict {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) :
    StrictMono (walkY x p) := by
  intro i j hij
  have h := (rowWalk_strict x).2 (Nat.add_lt_add_right hij (walkDepth p))
  have hi := walkDepth_snd x p i
  change _ - p.2 < _ - p.2
  dsimp at h
  exact Nat.sub_lt_sub_right hi.le h

private theorem walkX_shift {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    walkX x p m + p.1 = (rowWalk x (m+walkDepth p)).1 :=
  Nat.sub_add_cancel (walkDepth_fst x p m).le

private theorem walkY_shift {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    walkY x p m + p.2 = (rowWalk x (m+walkDepth p)).2 :=
  Nat.sub_add_cancel (walkDepth_snd x p m).le

private theorem walkRowEnd {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    rowEnd x (walkY x p m+p.2) = walkX x p m+p.1 := by
  rw [walkY_shift, walkX_shift, rowWalk_fst_eq x _ (by simp [walkDepth])]

private theorem walk_end_of_other {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ) (n : ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1)) :
    rowEnd x (walkY y q n + p.2) = walkX y q n+p.1 := by
  have hb : q.1 < rowEnd y (walkY y q n + q.2) := by
    rw [walkRowEnd, walkX_shift]
    exact walkDepth_fst y q n
  rw [rowEnd_match y x q p _ (fun j i => (he j i).symm) hb, walkRowEnd, walkX_shift]
  rfl

private theorem walk_no_jump {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1))
    (m n : ℕ) (hy : walkY x p m < walkY y q n) (hx : walkX x p m < walkX y q n) :
    walkY x p (m+1) ≤ walkY y q n := by
  have hY : (rowWalk x (m+walkDepth p)).2 < walkY y q n+p.2 := by
    rw [← walkY_shift]
    exact Nat.add_lt_add_right hy _
  have hX : (rowWalk x (m+walkDepth p)).1 < rowEnd x (walkY y q n+p.2) := by
    rw [walk_end_of_other x y p q n he, ← walkX_shift]
    exact Nat.add_lt_add_right hx _
  have hh := rowWalk_next_le x (m+walkDepth p) (walkY y q n+p.2) hY hX
  change (rowWalk x (m+1+walkDepth p)).2-p.2 ≤ walkY y q n
  rw [show m+1+walkDepth p = m+walkDepth p+1 by omega]
  omega

/-- Two row walks eventually meet at exactly the same point of their common chart. -/
theorem rowWalk_aligned {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1)) :
    ∃ (m n : ℕ) (t : ℕ × ℕ), rowWalk x m = t+p ∧ rowWalk y n = t+q := by
  obtain ⟨m,n,hy⟩ := rowWalk_crossing (walkX_strict x p) (walkY_strict x p)
    (walkX_strict y q) (walkY_strict y q) (walk_no_jump x y p q he)
    (walk_no_jump y x q p (fun j i => (he j i).symm))
  have hx : walkX x p m = walkX y q n := by
    have h := walk_end_of_other x y p q n he
    rw [← hy, walkRowEnd] at h
    exact Nat.add_right_cancel h
  refine ⟨m+walkDepth p,n+walkDepth q, (walkX y q n,walkY y q n), ?_, ?_⟩
  · apply Prod.ext
    · exact (walkX_shift x p m).symm.trans (congrArg (· + p.1) hx)
    · exact (walkY_shift x p m).symm.trans (congrArg (· + p.2) hy)
  · exact Prod.ext (walkX_shift y q n).symm (walkY_shift y q n).symm

end HypersmoothCounterexamples.Comparisons
