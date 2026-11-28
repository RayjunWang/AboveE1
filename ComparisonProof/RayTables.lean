import ComparisonProof.FreshTable
import Definitions.Def_QuadrantComparisons20261127
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def InfiniteRay {G : Type*} [AddCommGroup G] (q : G) : Prop :=
  Function.Injective fun n : ℕ => n • q

private abbrev ReadRequest (G : Type*) [AddCommGroup G] :=
  {w : G × G × ℕ // InfiniteRay w.2.1}

private abbrev MarkerRequest (G : Type*) [AddCommGroup G] :=
  {w : G × G × G // InfiniteRay w.2.1 ∧ w.2.2 ≠ 0}

theorem exists_rayTables (G : Type*) [AddCommGroup G] [Countable G] :
    ∃ (read : G → ℕ) (marker : G → Bool),
      (∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j) ∧
      (∀ g q, InfiniteRay q → ∀ t, t ≠ 0 → ∀ lower : ℕ,
        ∃ n ≥ lower, marker (g + n • q) ≠ marker (g + n • q + t)) := by
  classical
  let slots (w : ReadRequest G) (n : ℕ) (_ : Fin 1) := w.val.1 + n • w.val.2.1
  let tags (w : ReadRequest G) (_ : Fin 1) := w.val.2.2
  have hs (w : ReadRequest G) (n : ℕ) : Function.Injective (slots w n) :=
    fun _ _ _ => Subsingleton.elim _ _
  have hi (w : ReadRequest G) (i : Fin 1) : Function.Injective (fun n => slots w n i) :=
    fun _ _ h => w.property (add_left_cancel h)
  obtain ⟨read, hr⟩ := exists_table_of_fresh_requests slots tags hs hi
  let pts (w : MarkerRequest G) (n : ℕ) (i : Fin 2) :=
    w.val.1 + n • w.val.2.1 + if i = 0 then 0 else w.val.2.2
  let values (_ : MarkerRequest G) (i : Fin 2) : Bool := decide (i = 0)
  have hpts (w : MarkerRequest G) (n : ℕ) : Function.Injective (pts w n) := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · have eq : (0 : G) = w.val.2.2 := by
        apply add_left_cancel (a := w.val.1 + n • w.val.2.1)
        simpa [pts] using he
      exact (w.property.2 eq.symm).elim
    · have eq : w.val.2.2 = (0 : G) := by
        apply add_left_cancel (a := w.val.1 + n • w.val.2.1)
        simpa [pts] using he
      exact (w.property.2 eq).elim
    · rfl
  have hi' (w : MarkerRequest G) (i : Fin 2) : Function.Injective (fun n => pts w n i) := by
    intro n m he
    change w.val.1 + n • w.val.2.1 + (if i = 0 then 0 else w.val.2.2) =
      w.val.1 + m • w.val.2.1 + (if i = 0 then 0 else w.val.2.2) at he
    exact w.property.1 (add_left_cancel (add_right_cancel he))
  obtain ⟨marker, hm⟩ := exists_table_of_fresh_requests pts values hpts hi'
  refine ⟨read, marker, ?_, ?_⟩
  · intro g q hh j lower
    let req : ReadRequest G := ⟨(g, q, j), hh⟩
    obtain ⟨n, hl, h⟩ := hr req lower
    exact ⟨n, hl, h 0⟩
  · intro g q hh t ht lower
    let req : MarkerRequest G := ⟨(g, q, t), hh, ht⟩
    obtain ⟨n, hl, h⟩ := hm req lower
    refine ⟨n, hl, ?_⟩
    have first : marker (g + n • q) = true := by simpa [pts, values, req] using h 0
    have second : marker (g + n • q + t) = false := by simpa [pts, values, req] using h 1
    rw [first, second]
    decide

theorem exists_continuous_cantorArrayCode (I : Type*) [Countable I] :
    ∃ code : (I → Cantor) → Cantor, Continuous code ∧ Function.Injective code := by
  classical
  letI : Encodable (I × ℕ) := Encodable.ofCountable (I × ℕ)
  let code (x : I → Cantor) (n : ℕ) :=
    ((Encodable.decode n : Option (I × ℕ)).map (fun p => x p.1 p.2)).getD false
  refine ⟨code, ?_, ?_⟩
  · apply continuous_pi
    intro n
    cases he : (Encodable.decode n : Option (I × ℕ)) with
    | none => simpa [code, he] using (continuous_const : Continuous (fun _ : I → Cantor => false))
    | some p => simpa [code, he] using (continuous_apply p.2).comp (continuous_apply p.1)
  · intro x y h
    funext i j
    have he := congrFun h (Encodable.encode (i, j))
    simpa [code, Encodable.encodek] using he

end HypersmoothCounterexamples.Comparisons

