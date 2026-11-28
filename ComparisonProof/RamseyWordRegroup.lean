import ComparisonProof.RamseyWordTags

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def wordSegment {α : Type*} (w : WordName α) (a len : ℕ) : List α :=
  (List.range' a len).flatMap fun j => (w j).val

def wordsInitial {α : Type*} (w : WordName α) (n : ℕ) : List α := wordSegment w 0 n

theorem wordSegment_add {α : Type*} (w : WordName α) (a m n : ℕ) :
    wordSegment w a (m + n) = wordSegment w a m ++ wordSegment w (a + m) n := by
  simp only [wordSegment, ← List.range'_append_1, List.flatMap_append]

theorem wordSegment_one {α : Type*} (w : WordName α) (a : ℕ) : wordSegment w a 1 = (w a).val := by
  simp [wordSegment, List.range'_1_concat]

theorem wordsInitial_succ {α : Type*} (w : WordName α) (n : ℕ) :
    wordsInitial w (n + 1) = wordsInitial w n ++ (w n).val := by
  simp [wordsInitial, wordSegment_add, wordSegment_one]

theorem wordsInitial_length {α : Type*} (w : WordName α) (n : ℕ) :
    (wordsInitial w n).length = packedStart (wordLength w) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordsInitial_succ, packedStart_succ, ih, wordLength]

theorem wordObservation_eq_initial {α : Type*} [Inhabited α] (w : WordName α) (p n : ℕ)
    (h : p < packedStart (wordLength w) n) : wordObservation w p = (wordsInitial w n)[p]! := by
  let k := packedBlock (wordLength w) (wordLength_pos w) p
  have kp : packedStart (wordLength w) k ≤ p := packedStart_packedBlock_le (wordLength_pos w) p
  have kl : k < n := by
    by_contra! hk
    exact (not_lt_of_ge (((packedStart_strictMono (wordLength_pos w)).monotone hk).trans kp)) h
  have hk' : p < packedStart (wordLength w) (k + 1) := lt_packedBlock_succ (wordLength_pos w) p
  have split : wordsInitial w n = wordsInitial w (k + 1) ++ wordSegment w (k + 1) (n - (k + 1)) := by
    simpa only [wordsInitial, zero_add, Nat.add_sub_of_le (Nat.succ_le_of_lt kl)] using
      wordSegment_add w 0 (k + 1) (n - (k + 1))
  rw [split, getElem!_def, List.getElem?_append_left (by simpa only [wordsInitial_length] using hk')]
  rw [wordsInitial_succ, List.getElem?_append_right (by simpa only [wordsInitial_length] using kp)]
  simp only [wordObservation, k, wordsInitial_length, getElem!_def]

def regroupWords {α : Type*} (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a) : WordName α :=
  fun n => ⟨wordSegment w (a n) (a (n+1) - a n), by
    have hStep : a n < a (n+1) := ha (Nat.lt_succ_self n)
    obtain ⟨t, ht⟩ : ∃ t, a (n+1) - a n = 1 + t :=
      ⟨a (n+1) - a n - 1, by omega⟩
    rw [ht, wordSegment_add, wordSegment_one]
    simp [(w (a n)).nonempty]⟩

theorem regroupWords_initial {α : Type*} (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a)
    (h0 : a 0 = 0) (n : ℕ) : wordsInitial (regroupWords w a ha) n = wordsInitial w (a n) := by
  induction n with
  | zero =>
    rw [h0]
    rfl
  | succ n ih =>
    rw [wordsInitial_succ, ih]
    have eq : a n + (a (n + 1) - a n) = a (n + 1) := Nat.add_sub_of_le (ha.monotone (by omega))
    simpa only [regroupWords, wordsInitial, zero_add, eq] using
      (wordSegment_add w 0 (a n) (a (n + 1) - a n)).symm

theorem regroupWords_start {α : Type*} (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a)
    (h0 : a 0 = 0) (n : ℕ) : packedStart (wordLength (regroupWords w a ha)) n = packedStart (wordLength w) (a n) := by
  simpa only [wordsInitial_length] using congrArg List.length (regroupWords_initial w a ha h0 n)

theorem regroupWords_observation {α : Type*} [Inhabited α] (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a)
    (h0 : a 0 = 0) (p : ℕ) : wordObservation (regroupWords w a ha) p = wordObservation w p := by
  let w' := regroupWords w a ha
  have pos : p < packedStart (wordLength w') (p + 1) :=
    (Nat.lt_succ_self p).trans_le (index_le_packedStart (wordLength_pos w') (p + 1))
  have pos' : p < packedStart (wordLength w) (a (p + 1)) := by
    rwa [← regroupWords_start w a ha h0]
  rw [wordObservation_eq_initial w' p (p+1) pos, wordObservation_eq_initial w p (a (p+1)) pos']
  exact congrArg (fun l : List α => l[p]!) (regroupWords_initial w a ha h0 (p+1))

end HypersmoothCounterexamples.Comparisons
