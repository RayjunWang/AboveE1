import ComparisonProof.RamseyWordRegroup
import ComparisonProof.ParametricWordRefinements

set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

private theorem projectionWord_ext {α : Type*} {u v : ProjectionWord α}
    (h : u.val=v.val) : u=v := by
  cases u
  cases v
  cases h
  rfl

def stripLocatedWords (X : LocatedWordSequence FiniteCantorLetter) : WordName FiniteCantorLetter :=
  fun n => ⟨(X.word n).toList.map (fun p => p.2.getD default), by simpa using X.nonempty n⟩

def locatedGrouping (r : ℕ → Cantor) (a : ℕ → ℕ) (ha : StrictMono a) (_h0 : a 0 = 0) :
    LocatedWordSequence FiniteCantorLetter where
  word n := FreeMonoid.ofList ((List.range' (a n) (a (n+1)-a n)).map
    (fun i => (i, some (replacementLetter r i))))
  nonempty n := by
    have h : 0 < a (n+1) - a n := Nat.sub_pos_of_lt (ha (Nat.lt_succ_self _))
    simp only [FreeMonoid.toList_ofList]
    intro he
    have hlen := congrArg List.length he
    simp [h.ne'] at hlen
  ordered n := by
    simpa only [FreeMonoid.toList_ofList, List.pairwise_map] using List.pairwise_lt_range'
  separated i j hij p hp q hq := by
    obtain ⟨s, hsp, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, htq, rfl⟩ := List.mem_map.mp hq
    have h₁ := (List.mem_range'_1.mp hsp).2
    have h₂ := (List.mem_range'_1.mp htq).1
    have hEnd : a i + (a (i+1)-a i) = a (i+1) := Nat.add_sub_of_le (ha.monotone (Nat.le_succ _))
    rw [hEnd] at h₁
    exact h₁.trans_le ((ha.monotone (Nat.succ_le_of_lt hij)).trans h₂)

theorem locatedGrouping_valid (r : ℕ → Cantor) (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 0)
    (n : ℕ) : (locatedGrouping r a ha h0).word n ∈ locatedTail finiteCantorAlphabet n := by
  refine ⟨(locatedGrouping r a ha h0).ordered n, ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  refine ⟨(ha.id_le n).trans (List.mem_range'_1.mp hi).1, ?_⟩
  intro z hz
  cases hz
  exact replacementLetter_mem r i

theorem strip_groupedExpansion (X : LocatedWordSequence FiniteCantorLetter)
    (r : ℕ → Cantor) (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 0) :
    stripLocatedWords (X.expand (locatedGrouping r a ha h0)) = regroupWords (wordFilled X r) a ha := by
  funext n
  apply projectionWord_ext
  simp only [stripLocatedWords, LocatedWordSequence.expand, expandLocated_toList, locatedGrouping,
    FreeMonoid.toList_ofList, regroupWords, wordSegment, List.flatMap_map, List.map_flatMap]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro i _
  simp [specializeLocated, fillLocatedWord, wordFilled, List.map_map, Function.comp_def]

theorem locatedWord_rectangle_covered (X : LocatedWordSequence FiniteCantorLetter)
    (hX : IsVariableWordSequence X) (z : Increasing)
    (hz : z ∈ RamseyCone (range (wordEnds (locatedTemplate X)).val)) (r : ℕ → Cantor) :
    ∃ Y : LocatedWordSequence FiniteCantorLetter, LocatedWordReduction finiteCantorAlphabet X Y ∧
      IsConstantWordSequence Y ∧ wordEnds (stripLocatedWords Y) = z ∧
      namesToTags (stripLocatedWords Y) = fun i => (tagsOfVariableWords X hX).embed i (r i) := by
  let W := wordEnds (locatedTemplate X)
  choose t ht using fun n => hz (mem_range_self n)
  have ht : ∀ n, W.val (t n) = z.val n := ht
  have ht' : StrictMono t := by
    intro i j hij
    exact W.property.lt_iff_lt.mp (by rw [ht, ht]; exact z.property hij)
  let a : ℕ → ℕ | 0 => 0 | n + 1 => t n + 1
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n => exact Nat.succ_lt_succ (ht' (Nat.lt_succ_self _))
  let Z := locatedGrouping r a ha rfl
  let Y := X.expand Z
  have Ystrip := strip_groupedExpansion X r a ha rfl
  refine ⟨Y, ⟨Z, locatedGrouping_valid r a ha rfl, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro n
    apply expandLocated_const
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact Option.some_ne_none _
  · rw [Ystrip]
    apply Subtype.ext
    funext n
    change packedStart (wordLength (regroupWords (wordFilled X r) a ha)) (n+1) = z.val n
    rw [regroupWords_start (wordFilled X r) a ha rfl, wordFilled_length]
    exact ht n
  · rw [Ystrip]
    change namesToTags (regroupWords (wordFilled X r) a ha) = fun i => tagFromTemplate X i (r i)
    rw [← wordFilled_tags X r]
    funext i p
    exact congrArg (fun b : FiniteCantorLetter => b.val i)
      (regroupWords_observation (wordFilled X r) a ha rfl p)

end HypersmoothCounterexamples.Comparisons
