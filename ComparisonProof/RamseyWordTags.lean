import ComparisonProof.RamseyWordProjection
import ComparisonProof.ParametricWordModel

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def locatedTemplate (X : LocatedWordSequence FiniteCantorLetter) : WordName (ℕ × Option FiniteCantorLetter) :=
  fun n => ⟨(X.word n).toList.map (fun v => (n, v.2)), by simpa using X.nonempty n⟩

noncomputable def tagFromTemplate (X : LocatedWordSequence FiniteCantorLetter) (i : ℕ) (r : Cantor) : Cantor :=
  fun p =>
    let v := wordObservation (locatedTemplate X) p
    match v.2 with
    | some w => w.val i
    | none => if i ≤ v.1 then r (v.1-i) else false

theorem tagFromTemplate_continuous (X : LocatedWordSequence FiniteCantorLetter) (i : ℕ) :
    Continuous (tagFromTemplate X i) := by
  apply continuous_pi
  intro p
  simp only [tagFromTemplate]
  generalize wordObservation (locatedTemplate X) p = a
  rcases a with ⟨n,w⟩
  cases w with
  | none =>
    by_cases h : i ≤ n
    · simpa [tagFromTemplate, h] using (continuous_apply (n - i) : Continuous (fun r : Cantor => r _))
    · simpa [tagFromTemplate, h] using (continuous_const : Continuous (fun _ : Cantor => false))
  | some w => exact continuous_const

theorem tagFromTemplate_injective (X : LocatedWordSequence FiniteCantorLetter)
    (hX : IsVariableWordSequence X) (i : ℕ) : Function.Injective (tagFromTemplate X i) := by
  intro r s eq
  funext j
  let n := i + j
  obtain ⟨pos, hpos, hn⟩ := hX n
  have he : (n, none) ∈ (locatedTemplate X n).val := List.mem_map.mpr ⟨pos, hpos, by simp [hn]⟩
  obtain ⟨l, hl, e⟩ := List.mem_iff_getElem.mp he
  let L : Fin (wordLength (locatedTemplate X) n) := ⟨l, hl⟩
  let p := packedStart (wordLength (locatedTemplate X)) n + L.val
  have obs : wordObservation (locatedTemplate X) p = (n, none) := by
    dsimp only [p]
    rw [wordObservation_at (locatedTemplate X) n L]
    simpa only [L, getElem!_pos (locatedTemplate X n).val l hl] using e
  have h := congrFun eq p
  simp only [tagFromTemplate, obs] at h
  simpa [n, Nat.le_add_right] using h

noncomputable def tagsOfVariableWords (X : LocatedWordSequence FiniteCantorLetter) (hX : IsVariableWordSequence X) : TagRectangle :=
  ⟨tagFromTemplate X, fun i => ((tagFromTemplate_continuous X i).isClosedEmbedding
    (tagFromTemplate_injective X hX i)).isEmbedding⟩

def replacementLetter (r : ℕ → Cantor) (n : ℕ) : FiniteCantorLetter :=
  ⟨fun i => if i ≤ n then r i (n-i) else false, ⟨n, fun i hi => if_neg (not_le_of_gt hi)⟩⟩

theorem replacementLetter_mem (r : ℕ → Cantor) (n : ℕ) : replacementLetter r n ∈ finiteCantorAlphabet n :=
  mem_finiteCantorAlphabet.mpr fun _ hi => if_neg (not_le_of_gt hi)

def wordFilled (X : LocatedWordSequence FiniteCantorLetter) (r : ℕ → Cantor) : WordName FiniteCantorLetter :=
  fun n => ⟨(X.word n).toList.map (fun p => p.2.getD (replacementLetter r n)), by simpa using X.nonempty n⟩

theorem wordFilled_length (X : LocatedWordSequence FiniteCantorLetter) (r : ℕ → Cantor) :
    wordLength (wordFilled X r) = wordLength (locatedTemplate X) := by
  funext n
  simp [wordLength, wordFilled, locatedTemplate]

theorem wordFilled_tags (X : LocatedWordSequence FiniteCantorLetter) (r : ℕ → Cantor) :
    namesToTags (wordFilled X r) = fun i => tagFromTemplate X i (r i) := by
  funext i p
  let t := locatedTemplate X
  let w := wordFilled X r
  let n := packedBlock (wordLength t) (wordLength_pos t) p
  let k := packedColumn (wordLength t) (wordLength_pos t) p
  have position : p = packedStart (wordLength t) n + k.val := by
    dsimp only [k, n, packedColumn]
    exact (Nat.add_sub_of_le (packedStart_packedBlock_le (wordLength_pos t) p)).symm
  have hlen : wordLength w = wordLength t := wordFilled_length X r
  let l : Fin (wordLength w n) := ⟨k.val, by rw [hlen]; exact k.isLt⟩
  have eq₁ : wordObservation t p = (t n).val[k.val]! := by
    exact (congrArg (wordObservation t) position).trans (wordObservation_at t n k)
  have eq₂ : wordObservation w p = (w n).val[k.val]! := by
    have position' : p = packedStart (wordLength w) n + l.val := by simpa only [hlen] using position
    exact (congrArg (wordObservation w) position').trans (wordObservation_at w n l)
  have lt : k.val < (X.word n).toList.length := by simpa [t, wordLength, locatedTemplate] using k.isLt
  have lt₁ : k.val < (t n).val.length := k.isLt
  have lt₂ : k.val < (w n).val.length := l.isLt
  let x := (X.word n).toList[k.val]'lt
  have read₁ : (t n).val[k.val]! = (n, x.2) := by
    rw [getElem!_pos (t n).val k.val lt₁]
    exact List.getElem_map _
  have read₂ : (w n).val[k.val]! = x.2.getD (replacementLetter r n) := by
    rw [getElem!_pos (w n).val k.val lt₂]
    exact List.getElem_map _
  change (wordObservation w p).val i =
    match (wordObservation t p).2 with
    | some u => u.val i
    | none => if i ≤ (wordObservation t p).1 then r i ((wordObservation t p).1-i) else false
  rw [eq₁, eq₂, read₁, read₂]
  cases x.2 <;> simp [replacementLetter]

end HypersmoothCounterexamples.Comparisons
