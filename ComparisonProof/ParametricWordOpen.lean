import ComparisonProof.ParametricWordRejection
import ComparisonProof.ParametricWordTopology

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem WordRefinement.weaken {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    {d e : ℕ} (h : WordRefinement L d x y) (he : e≤d) : WordRefinement L e x y :=
  ⟨h.red,h.isVariable,fun i hi => h.same i (hi.trans_le he)⟩

theorem word_fusion_keeps_start {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (U : ℕ → LocatedWordSequence A) (d : ℕ) (hv : IsVariableWordSequence (U d))
    (hStep : ∀ n, WordRefinement L n (U n) (U (n+1))) :
    ∀ n≥d, WordRefinement L d (U d) (U n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact WordRefinement.refl L d _ hv
  | succ n hn ih => exact ih.trans hL ((hStep n).weaken hn)

theorem exists_rejecting_word_refinement {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} (x : LocatedWordSequence A) (hx : IsVariableWordSequence x)
    (s : List (LocatedWord A)) (d₀ : ℕ) (hs : WordCut L s x d₀)
    (hDec : ∀ t d, d₀≤d → WordCut L t x d → WordDecides L C t x)
    (hRej : WordRejects L C s x) :
    ∃ z, WordRefinement L d₀ x z ∧ ∀ y∈wordFreeCone L s z,
      ∀ n≥s.length, WordRejects L C (wordPrefix y n) z := by
  classical
  let Q (d : ℕ) (t : List (LocatedWord A)) (v : LocatedWordSequence A) :=
    WordCut L t v d → (¬ wordFreeCone L t v ⊆ C) →
      ∀ y∈wordFreeCone L t v, WordRejects L C (wordPrefix y (t.length+1)) v
  let P (d : ℕ) (v : LocatedWordSequence A) :=
    WordRefinement L d₀ x v → ∀ t, Q d t v
  have hStage (d : ℕ) (hd : d₀≤d) (u : LocatedWordSequence A)
      (hu : IsVariableWordSequence u) : ∃ v, WordRefinement L d u v ∧ P d v := by
    by_cases hStart : WordRefinement L d₀ x u
    · let S := (finite_wordStems L u d).toFinset
      have hQMono (t : List (LocatedWord A)) {v w : LocatedWordSequence A}
          (hvw : WordRefinement L d v w) (hQ : Q d t v) : Q d t w := by
        intro hcut hN y hy
        have hCut' := wordCut_preserved hcut (fun i hi => (hvw.same i hi).symm)
        have hSub := wordFreeCone_mono (s := t) hL hvw.red
        exact (hQ hCut' (fun h => hN (hSub.trans h)) y (hSub hy)).mono hL hvw.red
      obtain ⟨v,huv,hV⟩ := thin_word_cut hL d (Q d) hQMono S u hu (by
        intro t _ v huv
        by_cases hcut : WordCut L t v d
        · by_cases hA : wordFreeCone L t v⊆C
          · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun _ hn => (hn hA).elim⟩
          · by_cases hY : (wordFreeCone L t v).Nonempty
            · obtain ⟨y,hy⟩ := hY
              have hvBase := hStart.trans hL (huv.weaken hd)
              have hcy : WordCut L (wordPrefix y t.length) v d := hy.2.2.symm ▸ hcut
              have hD := refinement_decides_reader_prefix hL hx hDec hvBase hy.1 hy.2.1 hd hcy le_rfl
              rw [hy.2.2] at hD
              obtain ⟨w,hvw,hW⟩ := wordRejects_one_step hL hAll hx hDec hvBase hd t hcut (hD.resolve_left hA)
              exact ⟨w,hvw,fun _ _ => hW⟩
            · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun _ _ y hy => (hY ⟨y,hy⟩).elim⟩
        · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun h => (hcut h).elim⟩)
      refine ⟨v,huv,fun _ t hcut hn y hy => hV t ((finite_wordStems L u d).mem_toFinset.mpr ?_) hcut hn y hy⟩
      rw [wordStems_eq_of_prefix L u v huv.same]
      exact hcut.1
    · exact ⟨u,WordRefinement.refl L d u hu,fun h => (hStart h).elim⟩
  obtain ⟨U,_,hVar,hU,hP,hInit⟩ := exists_word_fusion_after P d₀ hStage x hx
  let stay (n i : ℕ) (hi : i<n) := ((hU n).same i hi).symm
  let move (n : ℕ) := (hU n).red
  let z := wordFusionLimit U stay
  have hZ (n : ℕ) : LocatedWordReduction L (U n) z :=
    wordFusionLimit_reduces hL U move stay n
  have hz : IsVariableWordSequence z := wordFusionLimit_variable U stay hVar
  have hStart : WordRefinement L d₀ x z := by
    rw [← hInit]
    exact ⟨hZ _,hz,fun i hi => (wordFusionLimit_preserves U stay _ _ hi).symm⟩
  have hXSub (n : ℕ) (hn : d₀≤n) : WordRefinement L d₀ x (U n) := by
    have h := word_fusion_keeps_start hL U d₀ (hVar d₀) hU n hn
    rwa [hInit] at h
  refine ⟨z,hStart,fun y hy n hn => ?_⟩
  have hS : WordCut L s z d₀ := wordCut_preserved hs hStart.same
  induction n, hn using Nat.le_induction with
  | base => simpa only [hy.2.2] using hRej.mono hL hStart.red
  | succ n hn ih =>
    obtain ⟨d,hD⟩ := prefix_cut_exists hz hy.1 hy.2.1 n
    have hd : d₀≤d := by
      apply wordCut_monotone_take hD (n := s.length)
      rw [wordPrefix_take y hn,hy.2.2]
      exact hS
    have hDU : WordCut L (wordPrefix y n) (U (d+1)) d :=
      wordCut_preserved hD (fun i hi => wordFusionLimit_preserves U stay _ _ (hi.trans (Nat.lt_succ_self _)))
    have hSub := wordFreeCone_mono (s := wordPrefix y n) hL (hZ (d+1))
    have hN : ¬ wordFreeCone L (wordPrefix y n) (U (d+1))⊆C :=
      fun h => wordRejects_not_accept hz hD ih (hSub.trans h)
    have hY : y∈wordFreeCone L (wordPrefix y n) z := ⟨hy.1,hy.2.1,by simp⟩
    have h := hP d hd (hXSub (d+1) (hd.trans (Nat.le_succ _))) _ hDU hN y (hSub hY)
    have h' : WordRejects L C (wordPrefix y (n+1)) (U (d+1)) := by
      simpa using h
    exact h'.mono hL (hZ (d+1))

def WordOpenOn {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A))
    (x : LocatedWordSequence A) : Prop :=
  ∀ y∈wordFreeCone L [] x, y∈C →
    ∃ n, ∀ z∈wordFreeCone L [] x, wordPrefix z n=wordPrefix y n → z∈C

theorem WordOpenOn.mono {A : Type*} {L : ℕ → Finset A}
    (hL : Monotone L) {C : Set (LocatedWordSequence A)} {x y : LocatedWordSequence A}
    (h : WordOpenOn L C x) (hxy : LocatedWordReduction L x y) : WordOpenOn L C y := by
  intro z hz hC
  let sub := wordFreeCone_mono (s := []) hL hxy
  obtain ⟨n,hn⟩ := h z (sub hz) hC
  exact ⟨n,fun u hu => hn u (sub hu)⟩

def WordRamsey {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A)) : Prop :=
  ∀ x, IsVariableWordSequence x → ∀ s d, WordCut L s x d →
    ∃ y, WordRefinement L d x y ∧
      (wordFreeCone L s y ⊆ C ∨ wordFreeCone L s y ⊆ Cᶜ)

theorem wordRamsey_relative_open {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} {x : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) {s : List (LocatedWord A)} {d : ℕ}
    (hs : WordCut L s x d) (hOpen : WordOpenOn L C x) :
    ∃ y, WordRefinement L d x y ∧
      (wordFreeCone L s y ⊆ C ∨ wordFreeCone L s y ⊆ Cᶜ) := by
  obtain ⟨u,hxu,hD⟩ := exists_deciding_words hL C x hx d
  have hSu := wordCut_preserved hs hxu.same
  rcases hD s d le_rfl hSu with ha | hr
  · exact ⟨u,hxu,Or.inl ha⟩
  · obtain ⟨v,huv,hRej⟩ := exists_rejecting_word_refinement hL hAll u hxu.isVariable s d hSu hD hr
    have hxv := hxu.trans hL huv
    have hO := hOpen.mono hL hxv.red
    refine ⟨v,hxv,Or.inr fun y hy hyC => ?_⟩
    have hyBase : y∈wordFreeCone L [] v := ⟨hy.1,hy.2.1,by simp [wordPrefix]⟩
    obtain ⟨n,hn⟩ := hO y hyBase hyC
    let m := max n s.length
    obtain ⟨d',hd'⟩ := prefix_cut_exists hxv.isVariable hy.1 hy.2.1 m
    have hN := hRej y hy m (le_max_right _ _)
    apply wordRejects_not_accept hxv.isVariable hd' hN
    intro t ht
    have htBase : t∈wordFreeCone L [] v := ⟨ht.1,ht.2.1,by simp [wordPrefix]⟩
    have he : wordPrefix t m = wordPrefix y m := by simpa using ht.2.2
    apply hn t htBase
    have ht' := congrArg (List.take n) he
    have hnm : n≤m := le_max_left _ _
    rw [wordPrefix_take t hnm,wordPrefix_take y hnm] at ht'
    exact ht'

end HypersmoothCounterexamples.Comparisons
