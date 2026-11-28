import ComparisonProof.SlidesBoxes
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

open scoped BigOperators
open Set Topology

namespace HypersmoothCounterexamples.Comparisons

/-- The first coordinate of the next packed block. -/
def packedStart (width : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, width m

@[simp] theorem packedStart_zero (width : ℕ → ℕ) : packedStart width 0 = 0 := by
  simp [packedStart]

theorem packedStart_succ (width : ℕ → ℕ) (n : ℕ) :
    packedStart width (n+1) = packedStart width n + width n :=
  Finset.sum_range_succ _ _

theorem packedStart_strictMono {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) :
    StrictMono (packedStart width) :=
  strictMono_nat_of_lt_succ fun n => by rw [packedStart_succ]; have := hwidth n; omega

theorem index_le_packedStart {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) (n : ℕ) :
    n ≤ packedStart width n := by
  induction n with
  | zero => simp
  | succ n ih => rw [packedStart_succ]; have := hwidth n; omega

noncomputable def packedBlock (width : ℕ → ℕ) (hwidth : ∀ n, 0 < width n) (p : ℕ) : ℕ :=
  Nat.find (show ∃ n, p < packedStart width (n+1) from
    ⟨p,(Nat.lt_succ_self p).trans_le (index_le_packedStart hwidth _)⟩)

theorem lt_packedBlock_succ {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) (p : ℕ) :
    p < packedStart width (packedBlock width hwidth p + 1) := by
  unfold packedBlock
  exact Nat.find_spec (show ∃ n, p < packedStart width (n+1) from
    ⟨p,(Nat.lt_succ_self p).trans_le (index_le_packedStart hwidth _)⟩)

theorem packedBlock_le_of_lt {width : ℕ → ℕ} {p n : ℕ} (hwidth : ∀ n, 0 < width n)
    (h : p < packedStart width (n+1)) : packedBlock width hwidth p ≤ n :=
  Nat.find_min' _ h

theorem packedStart_packedBlock_le {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) (p : ℕ) :
    packedStart width (packedBlock width hwidth p) ≤ p := by
  by_contra! h
  generalize he : packedBlock width hwidth p = n at h
  cases n with
  | zero => simp at h
  | succ n =>
      have hh := packedBlock_le_of_lt hwidth h
      rw [he] at hh
      omega

theorem packedBlock_eq_of_between {width : ℕ → ℕ} {p n : ℕ} (hwidth : ∀ n, 0 < width n)
    (hlo : packedStart width n ≤ p) (hhi : p < packedStart width (n+1)) :
    packedBlock width hwidth p = n := by
  refine le_antisymm (packedBlock_le_of_lt hwidth hhi) ?_
  by_contra! hc
  have hh := (packedStart_strictMono hwidth).monotone (Nat.succ_le_of_lt hc)
  exact (lt_packedBlock_succ hwidth p).not_ge (hh.trans hlo)

theorem packedBlock_monotone {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) :
    Monotone (packedBlock width hwidth) := by
  intro p q hpq
  exact packedBlock_le_of_lt hwidth (hpq.trans_lt (lt_packedBlock_succ hwidth q))

noncomputable def packedColumn (width : ℕ → ℕ) (hwidth : ∀ n, 0 < width n) (p : ℕ) :
    Fin (width (packedBlock width hwidth p)) :=
  ⟨p - packedStart width (packedBlock width hwidth p), by
    have hh := lt_packedBlock_succ hwidth p
    have hl := packedStart_packedBlock_le hwidth p
    rw [packedStart_succ] at hh
    omega⟩

noncomputable def packedValue (width : ℕ → ℕ) (hwidth : ∀ n, 0 < width n)
    (w : ∀ n, Fin (width n) → ℕ) (p : ℕ) : ℕ :=
  w (packedBlock width hwidth p) (packedColumn width hwidth p)

theorem packedValue_eval_eq {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ) (p n q : ℕ) {hq : q < width n}
    (h : packedBlock width hwidth p = n) (hcol : (packedColumn width hwidth p).val = q) :
    packedValue width hwidth w p = w n ⟨q,hq⟩ := by
  subst n
  exact congrArg (w _) (Fin.ext hcol)

theorem packedValue_at {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ) (n : ℕ) (q : Fin (width n)) :
    packedValue width hwidth w (packedStart width n + q.val) = w n q := by
  let p := packedStart width n + q.val
  have hblock : packedBlock width hwidth p = n :=
    packedBlock_eq_of_between hwidth (Nat.le_add_right _ _) (by
      dsimp [p]
      rw [packedStart_succ]
      exact Nat.add_lt_add_left q.isLt _)
  apply packedValue_eval_eq w p n q.val hblock
  change packedStart width n + q.val - packedStart width (packedBlock width hwidth p) = q.val
  rw [hblock]
  omega

theorem packedValue_strictMono {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ)
    (hw : ∀ n, StrictMono (w n))
    (horder : ∀ n m, n < m → ∀ i j, w n i < w m j) :
    StrictMono (packedValue width hwidth w) := by
  intro p q hpq
  let n := packedBlock width hwidth p
  let m := packedBlock width hwidth q
  have hnm : n ≤ m := packedBlock_monotone hwidth hpq.le
  rcases hnm.lt_or_eq with hlt | he
  · exact horder n m hlt _ _
  have hp : packedStart width n ≤ p := packedStart_packedBlock_le hwidth p
  have hq : packedStart width m ≤ q := packedStart_packedBlock_le hwidth q
  have hc : (packedColumn width hwidth p).val < (packedColumn width hwidth q).val := by
    change p - packedStart width n < q - packedStart width m
    rw [← he] at *
    omega
  let j : Fin (width n) := ⟨(packedColumn width hwidth q).val, he ▸
    (show (packedColumn width hwidth q).val < width m from (packedColumn width hwidth q).isLt)⟩
  have hj : packedValue width hwidth w q = w n j :=
    packedValue_eval_eq _ q n _ he.symm rfl
  rw [hj]
  exact hw n hc

noncomputable def packedIncreasing {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ)
    (hw : ∀ n, StrictMono (w n))
    (horder : ∀ n m, n < m → ∀ i j, w n i < w m j) : Increasing :=
  ⟨packedValue width hwidth w, packedValue_strictMono w hw horder⟩

theorem shellWidth_packedStart (n : ℕ) : packedStart (fun m => m+1) n = diagonalStart n := by
  induction n with
  | zero => simp [diagonalStart]
  | succ n ih => rw [packedStart_succ, diagonalStart_succ, ih]

theorem shellWord_packedIncreasing
    (w : ∀ n, Fin (n+1) → ℕ)
    (hw : ∀ n, StrictMono (w n))
    (horder : ∀ n m, n < m → ∀ i j, w n i < w m j)
    (n : ℕ) (q : Fin (n+1)) :
    shellWord (packedIncreasing (hwidth := fun n => Nat.succ_pos n) w hw horder) n q = w n q := by
  have hn : n - q.val + q.val = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp q.isLt)
  change packedValue _ _ w (diagonalStart (n-q.val+q.val) + q.val) = _
  rw [hn,← shellWidth_packedStart]
  exact packedValue_at w n q

/-- The order of a shell/component pair in a single packed stream. -/
def slideSlot {k : ℕ} (n : ℕ) (j : Fin k) : ℕ := k*n + j.val

theorem slideSlot_div {k : ℕ} (n : ℕ) (j : Fin k) : slideSlot n j / k = n := by
  unfold slideSlot
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.add_zero]

theorem slideSlot_mod {k : ℕ} (n : ℕ) (j : Fin k) : slideSlot n j % k = j.val := by
  unfold slideSlot
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem slideSlot_equiv {k : ℕ} (hk : 0 < k) (p : ℕ) :
    slideSlot (p/k) (⟨p%k,Nat.mod_lt _ hk⟩ : Fin k) = p :=
  Nat.div_add_mod p k

theorem slideSlot_lt_iff {k : ℕ} {n m : ℕ} {i j : Fin k} :
    slideSlot n i < slideSlot m j ↔ n < m ∨ (n = m ∧ i < j) := by
  change k*n+i.val < k*m+j.val ↔ n < m ∨ (n=m ∧ i.val<j.val)
  constructor
  · intro h
    rcases lt_trichotomy n m with hnm | hnm | hnm
    · exact Or.inl hnm
    · right
      subst m
      exact ⟨rfl, Nat.add_lt_add_iff_left.mp h⟩
    · have hle : k*(m+1) ≤ k*n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hnm)
      rw [Nat.mul_succ] at hle
      have hi := j.isLt
      omega
  · rintro (hnm | ⟨rfl,hnm⟩)
    · have hle : k*(n+1) ≤ k*m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hnm)
      rw [Nat.mul_succ] at hle
      have hi := i.isLt
      omega
    · exact Nat.add_lt_add_left hnm _

def slideSlotWidth {k : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (p : ℕ) : ℕ :=
  p/k + 1 + if marked = some ⟨p%k,Nat.mod_lt _ hk⟩ then 1 else 0

theorem slideSlotWidth_pos {k : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (p : ℕ) :
    0 < slideSlotWidth hk marked p := by
  simp [slideSlotWidth]

theorem slideSlotWidth_at {k : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (n : ℕ) (j : Fin k) :
    slideSlotWidth hk marked (slideSlot n j) = n+1 + if marked = some j then 1 else 0 := by
  simp [slideSlotWidth,slideSlot_div,slideSlot_mod]

/-- Reading one component of a packed sequence, with either endpoint of the
extra overlap letter when that component is marked. -/
def readPackedWord {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) (n : ℕ) (j : Fin k) (q : Fin (n+1)) : ℕ :=
  u.val (packedStart (slideSlotWidth hk marked) (slideSlot n j) + q.val +
    if marked = some j ∧ second = true then 1 else 0)

theorem readPackedWord_rank_lt {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (n : ℕ) (j : Fin k) (q : Fin (n+1)) :
    q.val + (if marked = some j ∧ second = true then 1 else 0) <
      slideSlotWidth hk marked (slideSlot n j) := by
  have hq := q.isLt
  rw [slideSlotWidth_at]
  by_cases hj : marked = some j <;> cases second <;> simp [hj] <;> omega

theorem readPackedWord_strictMono {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) (n : ℕ) (j : Fin k) :
    StrictMono (readPackedWord hk marked second u n j) := by
  intro i t hit
  apply u.property
  exact Nat.add_lt_add_right (Nat.add_lt_add_left hit _) _

theorem readPackedWord_order {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) {n m : ℕ} {i j : Fin k}
    (h : n < m ∨ (n=m ∧ i<j)) (q : Fin (n+1)) (r : Fin (m+1)) :
    readPackedWord hk marked second u n i q < readPackedWord hk marked second u m j r := by
  apply u.property
  have hslot := slideSlot_lt_iff.mpr h
  have hle := (packedStart_strictMono (slideSlotWidth_pos hk marked)).monotone
    (Nat.succ_le_of_lt hslot)
  have hq := readPackedWord_rank_lt hk marked second n i q
  rw [packedStart_succ] at hle
  omega

noncomputable def readPackedTester {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) : TesterSpace k :=
  fun j => packedIncreasing (hwidth := fun n => Nat.succ_pos n)
    (fun n => readPackedWord hk marked second u n j)
    (fun n => readPackedWord_strictMono hk marked second u n j)
    (fun _ _ h => readPackedWord_order hk marked second u (Or.inl h))

theorem readPackedTester_shell {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) (n : ℕ) (j : Fin k) (q : Fin (n+1)) :
    shellWord (readPackedTester hk marked second u j) n q =
      readPackedWord hk marked second u n j q :=
  shellWord_packedIncreasing _ _ _ _ _

theorem continuous_readPackedTester {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) : Continuous (readPackedTester hk marked second) := by
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  apply continuous_pi
  intro p
  simp only [packedValue,readPackedWord]
  exact (continuous_apply _).comp continuous_subtype_val

theorem measurable_readPackedTester {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) : Measurable (readPackedTester hk marked second) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro p
  simp only [packedValue,readPackedWord]
  exact (measurable_pi_apply _).comp measurable_subtype_coe

theorem readPackedTester_slide {k : ℕ} (hk : 0 < k) (j : Fin k) (u : Increasing) :
    positiveSlide 0 j (readPackedTester hk (some j) false u) (readPackedTester hk (some j) true u) := by
  refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, ?_, ?_⟩
  · intro i hij
    apply shellWords_injective
    intro n
    funext q
    rw [readPackedTester_shell,readPackedTester_shell]
    simp [readPackedWord,Ne.symm hij]
  · intro n _ q
    rw [readPackedTester_shell,readPackedTester_shell]
    unfold readPackedWord
    simp only [and_self, Bool.false_eq_true, and_false, if_false,
      if_true, Fin.val_succ, Fin.val_castSucc, Nat.add_zero]
    rw [Nat.add_assoc]

end HypersmoothCounterexamples.Comparisons

