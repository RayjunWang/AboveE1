import ComparisonProof.ParametricWordOpen

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem wordPrefix_eq_at {A : Type*} {x y : LocatedWordSequence A} {n i : ℕ}
    (h : wordPrefix x n=wordPrefix y n) (hi : i<n) : x.word i=y.word i := by
  have he := congrArg (·[i]?) h
  simpa only [wordPrefix,List.getElem?_ofFn,dif_pos hi,Option.some.injEq] using he

theorem wordOpenOn_of_isOpen {A : Type*} {L : ℕ → Finset A} {C : Set (LocatedWordSequence A)}
    (hC : IsOpen C) (x : LocatedWordSequence A) : WordOpenOn L C x := by
  classical
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hC
  intro y _ hy
  obtain ⟨S,V,hV,hsub⟩ := isOpen_pi_iff.mp hU y.word hy
  refine ⟨S.sup (·+1),fun z _ he => hsub (fun i hi => ?_)⟩
  rw [wordPrefix_eq_at he ((Nat.lt_succ_self i).trans_le (Finset.le_sup hi))]
  exact (hV i hi).2

theorem wordRamsey_open {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} (hC : IsOpen C) : WordRamsey L C :=
  fun x hx _ _ hs => wordRamsey_relative_open hL hAll hx hs (wordOpenOn_of_isOpen hC x)

theorem WordRamsey.compl {A : Type*} {L : ℕ → Finset A} {C : Set (LocatedWordSequence A)}
    (hC : WordRamsey L C) : WordRamsey L Cᶜ := by
  intro x hx s d hs
  obtain ⟨y,hy,h⟩ := hC x hx s d hs
  exact ⟨y,hy,by simpa only [compl_compl] using h.symm⟩

theorem wordRamsey_read_union {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (C : ℕ → Set (LocatedWordSequence A)) (hC : ∀ i, WordRamsey L (C i))
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (d₀ : ℕ) :
    ∃ y, WordRefinement L d₀ x y ∧
      ∀ s d, d₀≤d → WordCut L s y d → ∀ i≤d,
        wordFreeCone L s y ⊆ C i ∨ wordFreeCone L s y ⊆ (C i)ᶜ := by
  classical
  let P (d : ℕ) (u : LocatedWordSequence A) := ∀ s, WordCut L s u d →
    ∀ i≤d, wordFreeCone L s u ⊆ C i ∨ wordFreeCone L s u ⊆ (C i)ᶜ
  have hStep (d : ℕ) (_ : d₀≤d) (u : LocatedWordSequence A) (hu : IsVariableWordSequence u) :
      ∃ v, WordRefinement L d u v ∧ P d v := by
    let S := ((finite_wordStems L u d).toFinset).product (Finset.range (d+1))
    let Q (p : List (LocatedWord A) × ℕ) (v : LocatedWordSequence A) := WordCut L p.1 v d →
      wordFreeCone L p.1 v ⊆ C p.2 ∨ wordFreeCone L p.1 v ⊆ (C p.2)ᶜ
    have hMono (p : List (LocatedWord A) × ℕ) {v w : LocatedWordSequence A}
        (hvw : WordRefinement L d v w) (hQ : Q p v) : Q p w := by
      intro hs
      have hp := hQ (wordCut_preserved hs (fun n hn => (hvw.same n hn).symm))
      exact hp.imp ((wordFreeCone_mono hL hvw.red).trans) ((wordFreeCone_mono hL hvw.red).trans)
    obtain ⟨v,huv,hV⟩ := thin_word_cut hL d Q hMono S u hu (by
      intro p _ v huv
      by_cases hs : WordCut L p.1 v d
      · obtain ⟨w,hW,hD⟩ := hC p.2 v huv.isVariable p.1 d hs
        exact ⟨w,hW,fun _ => hD⟩
      · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun h => (hs h).elim⟩)
    refine ⟨v,huv,fun s hs i hi => hV (s,i)
      (Finset.mem_product.mpr ⟨(finite_wordStems L u d).mem_toFinset.mpr ?_,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩) hs⟩
    rw [wordStems_eq_of_prefix L u v huv.same]
    exact hs.1
  obtain ⟨U,_,hV,hU,hP,hInit⟩ := exists_word_fusion_after P d₀ hStep x hx
  let stay (n i : ℕ) (hi : i<n) := ((hU n).same i hi).symm
  let move (n : ℕ) := (hU n).red
  let y := wordFusionLimit U stay
  have hy : WordRefinement L d₀ x y := by
    rw [← hInit]
    exact ⟨wordFusionLimit_reduces hL U move stay _,wordFusionLimit_variable U stay hV,
      fun i hi => (wordFusionLimit_preserves U stay _ _ hi).symm⟩
  refine ⟨y,hy,fun s d hd hs i hi => ?_⟩
  have hR := wordFusionLimit_reduces hL U move stay (d+1)
  have hCut : WordCut L s (U (d+1)) d := wordCut_preserved hs
    (fun n hn => wordFusionLimit_preserves U stay _ _ (hn.trans (Nat.lt_succ_self _)))
  exact (hP d hd s hCut i hi).imp ((wordFreeCone_mono hL hR).trans) ((wordFreeCone_mono hL hR).trans)

theorem wordRamsey_iUnion {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    (C : ℕ → Set (LocatedWordSequence A)) (hC : ∀ i, WordRamsey L (C i)) :
    WordRamsey L (⋃ i, C i) := by
  intro x hx s d hs
  obtain ⟨y,hy,hRead⟩ := wordRamsey_read_union hL C hC x hx d
  have hO : WordOpenOn L (⋃ i, C i) y := by
    intro z hz hCz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hCz
    let n := max i d
    obtain ⟨e,he⟩ := prefix_cut_exists hy.isVariable hz.1 hz.2.1 (n+1)
    have hLarge := wordCut_read_ge_length hz.2.1 he
    have hN : z∈wordFreeCone L (wordPrefix z (n+1)) y := ⟨hz.1,hz.2.1,by simp⟩
    have hY := hRead (wordPrefix z (n+1)) e (le_trans (le_max_right _ _) hLarge.le)
      he i (le_trans (le_max_left _ _) hLarge.le)
    have hYes := hY.resolve_right fun hn => hn hN hi
    refine ⟨n+1,fun u hu heq => mem_iUnion.mpr ⟨i,hYes ?_⟩⟩
    exact ⟨hu.1,hu.2.1,by simpa using heq⟩
  obtain ⟨z,hZ,hGood⟩ := wordRamsey_relative_open hL hAll hy.isVariable
    (wordCut_preserved hs hy.same) hO
  exact ⟨z,hy.trans hL hZ,hGood⟩

theorem wordRamsey_borel {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} (hC : MeasurableSet C) : WordRamsey L C := by
  induction C,hC using MeasurableSet.induction_on_open with
  | isOpen U hU => exact wordRamsey_open hL hAll hU
  | compl U _ ih => exact ih.compl
  | iUnion U _ _ ih => exact wordRamsey_iUnion hL hAll U ih

theorem locatedWord_borel_homogeneous {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    (q : LocatedWordSequence A → Bool) (hq : Measurable q)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) :
    ∃ y : LocatedWordSequence A, LocatedWordReduction L x y ∧ IsVariableWordSequence y ∧
      ∃ b : Bool, ∀ z : LocatedWordSequence A, LocatedWordReduction L y z →
        IsConstantWordSequence z → q z=b := by
  let C := {z | q z=true}
  have hC : MeasurableSet C := hq (measurableSet_singleton true)
  have hc : WordCut L [] x 0 := ⟨nil_wordStems L x,by omega⟩
  obtain ⟨y,hy,hColor⟩ := wordRamsey_borel hL hAll hC x hx [] 0 hc
  refine ⟨y,hy.red,hy.isVariable,?_⟩
  rcases hColor with ha | hb
  · exact ⟨true,fun z hz hc' => ha ⟨hc',hz,by simp [wordPrefix]⟩⟩
  · refine ⟨false,fun z hz hc' => ?_⟩
    have hh := hb (show z∈wordFreeCone L [] y from ⟨hc',hz,by simp [wordPrefix]⟩)
    cases he : q z <;> simp_all [C]

end HypersmoothCounterexamples.Comparisons
