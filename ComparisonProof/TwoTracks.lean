import ComparisonProof.FreshTable
import ComparisonProof.MarkerPack
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A binary word that separates any two shifted tracks arbitrarily far along every
positive arithmetic progression. -/
def SeparatingWord (word : ℕ → Bool) : Prop :=
  ∀ a b step : ℕ, a ≠ b → 0 < step → ∀ lower : ℕ,
    ∃ n ≥ lower, word (a + n * step) ≠ word (b + n * step)

private structure WordRequest where
  a : ℕ
  b : ℕ
  step : ℕ
  different : a ≠ b
  positive : 0 < step

private instance : Countable WordRequest := by
  let f (q : WordRequest) := (q.a, q.b, q.step)
  apply Function.Injective.countable (f := f)
  intro x y h
  cases x
  cases y
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  subst_vars
  rfl

theorem exists_separatingWord : ∃ word : ℕ → Bool, SeparatingWord word := by
  let indices (q : WordRequest) (n : ℕ) (i : Fin 2) :=
    (if i = 0 then q.a else q.b) + n * q.step
  let labels (_ : WordRequest) (i : Fin 2) : Bool := decide (i = 0)
  have hslots (q : WordRequest) (n : ℕ) : Function.Injective (indices q n) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [indices] at h
      exact (q.different h).elim
    · simp [indices] at h
      exact (q.different h.symm).elim
    · rfl
  have hray (q : WordRequest) (i : Fin 2) : Function.Injective (fun n => indices q n i) := by
    intro n m h
    change (if i = 0 then q.a else q.b) + n * q.step =
      (if i = 0 then q.a else q.b) + m * q.step at h
    exact (Nat.mul_right_cancel q.positive (Nat.add_left_cancel h))
  obtain ⟨word, hword⟩ := exists_table_of_fresh_requests indices labels hslots hray
  refine ⟨word, ?_⟩
  intro a b step hab hs lower
  let q : WordRequest := ⟨a, b, step, hab, hs⟩
  obtain ⟨n, hn, h⟩ := hword q lower
  refine ⟨n, hn, ?_⟩
  have ha : word (a + n * step) = true := by simpa [q, indices, labels] using h 0
  have hb : word (b + n * step) = false := by simpa [q, indices, labels] using h 1
  rw [ha, hb]
  decide

def frontSite {d : ℕ} (u : Quadrant (d + 1)) : Quadrant d :=
  fun i => u i.castSucc

def lastSite {d : ℕ} (u : Quadrant (d + 1)) : ℕ :=
  u (Fin.last d)

def joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) : Quadrant (d + 1) :=
  Fin.snoc u n

@[simp] theorem frontSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    frontSite (joinSite u n) = u := by
  funext i
  simp [frontSite, joinSite]

@[simp] theorem lastSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    lastSite (joinSite u n) = n := by
  simp [lastSite, joinSite]

@[simp] theorem frontSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    frontSite (u + v) = frontSite u + frontSite v := rfl

@[simp] theorem lastSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    lastSite (u + v) = lastSite u + lastSite v := rfl

def bitSchedule (t : ℕ) : ℕ := (Nat.unpair t).1

theorem bitSchedule_unbounded (j bound : ℕ) : ∃ t ≥ bound, bitSchedule t = j := by
  refine ⟨Nat.pair j bound, ?_, ?_⟩
  · simpa using Nat.unpair_right_le (Nat.pair j bound)
  · simp [bitSchedule, Nat.unpair_pair]

def cantorTwoTracks {d : ℕ} (word : ℕ → Bool) (x : Quadrant d → Cantor)
    (u : Quadrant (d + 1)) : Bool × Bool :=
  (x (frontSite u) (bitSchedule (lastSite u)), word (lastSite u))

theorem cantorTwoTracks_continuous {d : ℕ} (word : ℕ → Bool) :
    Continuous (cantorTwoTracks (d := d) word) :=
  continuous_pi fun u => ((continuous_apply (bitSchedule (lastSite u))).comp
    (continuous_apply (frontSite u))).prodMk continuous_const

theorem cantorTwoTracks_recovers_crops {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) {x y : Quadrant d → Cantor} {a b : Quadrant (d + 1)}
    (h : forward a (cantorTwoTracks word x) = forward b (cantorTwoTracks word y)) :
    lastSite a = lastSite b ∧ forward (frontSite a) x = forward (frontSite b) y := by
  have lastSame : lastSite a = lastSite b := by
    by_contra hn
    obtain ⟨n, _, nh⟩ := hw _ _ 1 hn (by simp) 0
    have e := congrArg Prod.snd (congrFun h (joinSite 0 n))
    apply nh
    simpa [forward, cantorTwoTracks, Nat.add_comm] using e
  refine ⟨lastSame, ?_⟩
  funext u j
  obtain ⟨t, ht, hj⟩ := bitSchedule_unbounded j (lastSite a)
  have ha : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
  have hb : t - lastSite a + lastSite b = t := by simpa [lastSame] using ha
  have e := congrArg Prod.fst (congrFun h (joinSite u (t - lastSite a)))
  simpa only [forward, cantorTwoTracks, frontSite_add, lastSite_add,
    frontSite_joinSite, lastSite_joinSite, ha, hb, hj] using e

theorem cantorTwoTracks_commonFuture_iff {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) (x y : Quadrant d → Cantor) :
    CommonFuture (cantorTwoTracks word x) (cantorTwoTracks word y) ↔ CommonFuture x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨frontSite a, frontSite b, (cantorTwoTracks_recovers_crops hw h).2⟩
  · rintro ⟨a, b, h⟩
    refine ⟨joinSite a 0, joinSite b 0, ?_⟩
    funext u
    change cantorTwoTracks word x (u + joinSite a 0) = cantorTwoTracks word y (u + joinSite b 0)
    simp only [cantorTwoTracks, frontSite_add, frontSite_joinSite, lastSite_add, lastSite_joinSite,
      Nat.add_zero, Prod.mk.injEq, and_true]
    exact congrFun (congrFun h (frontSite u)) (bitSchedule (lastSite u))

def twoBitCode (pair : Bool × Bool) (i : Fin 2) : Bool :=
  if i = 0 then pair.1 else pair.2

theorem twoBitCode_injective : Function.Injective twoBitCode := by
  intro x y h
  exact Prod.ext (by simpa [twoBitCode] using congrFun h (0 : Fin 2))
    (by simpa [twoBitCode] using congrFun h (1 : Fin 2))

theorem cantorShift_to_successorBinary (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) := by
  obtain ⟨word, hw⟩ := exists_separatingWord
  have track : BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) (Bool × Bool)) :=
    ⟨cantorTwoTracks word, (cantorTwoTracks_continuous word).measurable,
      fun x y => (cantorTwoTracks_commonFuture_iff hw x y).symm⟩
  exact track.trans (markerPack_reduces (Fin.last d) twoBitCode_injective)

end HypersmoothCounterexamples.Comparisons

