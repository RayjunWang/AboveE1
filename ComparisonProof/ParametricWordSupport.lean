import ComparisonProof.ParametricWordCuts

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def locatedUses {A : Type*} (x : LocatedWordSequence A) (w : LocatedWord A) (n : ℕ) : Prop :=
  ∃ p ∈ w.toList, ∃ q ∈ (x.word n).toList, p.1=q.1

theorem locatedUses_expand_iff {A : Type*} (x : LocatedWordSequence A) (w : LocatedWord A) (n : ℕ) :
    locatedUses x (expandLocated x.word w) n ↔ ∃ p ∈ w.toList, p.1=n := by
  constructor
  · rintro ⟨p,hp,q,hq,he⟩
    rw [expandLocated_toList,List.mem_flatMap] at hp
    obtain ⟨t,ht,htp⟩ := hp
    obtain ⟨p',hp',hpos⟩ := specializeLocated_position t.2 htp
    refine ⟨t,ht,?_⟩
    rcases lt_trichotomy t.1 n with h | h | h
    · have hlt := x.separated _ _ h p' hp' q hq
      omega
    · exact h
    · have hlt := x.separated _ _ h q hq p' hp'
      omega
  · rintro ⟨p,hp,he⟩
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (specializeLocated_nonempty p.2 (x.nonempty p.1))
    obtain ⟨q',hq',he'⟩ := specializeLocated_position p.2 hq
    refine ⟨q,?_,q',he ▸ hq',he'⟩
    rw [expandLocated_toList,List.mem_flatMap]
    exact ⟨p,hp,hq⟩

theorem locatedUses_reduct_iff {A : Type*}
    (x y z : LocatedWordSequence A) (hEq : ∀ n, expandLocated x.word (z.word n) = y.word n)
    (n i : ℕ) :
    locatedUses x (y.word n) i ↔ ∃ p ∈ (z.word n).toList, p.1=i := by
  rw [← hEq n,locatedUses_expand_iff]

theorem supports_of_reduct_before {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (h : LocatedWordReduction L x y) {n m i j : ℕ} (hnm : n<m)
    (hi : locatedUses x (y.word n) i) (hj : locatedUses x (y.word m) j) :
    i<j := by
  obtain ⟨z,_,hz⟩ := h
  obtain ⟨p,hp,rfl⟩ := (locatedUses_reduct_iff x y z hz n i).mp hi
  obtain ⟨q,hq,rfl⟩ := (locatedUses_reduct_iff x y z hz m j).mp hj
  exact z.separated _ _ hnm _ hp _ hq

theorem locatedUses_has_index {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (h : LocatedWordReduction L x y) (n : ℕ) :
    ∃ i : ℕ, n ≤ i ∧ locatedUses x (y.word n) i := by
  obtain ⟨z,hz,hEq⟩ := h
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (z.nonempty n)
  exact ⟨p.1,((hz n).2 p hp).1,(locatedUses_reduct_iff x y z hEq n p.1).mpr ⟨p,hp,rfl⟩⟩

theorem locatedUses_finite {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (h : LocatedWordReduction L x y) (n : ℕ) :
    {i | locatedUses x (y.word n) i}.Finite := by
  obtain ⟨z,_,hEq⟩ := h
  apply (Set.finite_Iio (wordSupportBound (z.word n))).subset
  intro i hi
  obtain ⟨p,hp,rfl⟩ := (locatedUses_reduct_iff x y z hEq n i).mp hi
  exact lt_wordSupportBound hp

theorem constantBlockChoices {A : Type*} (x : LocatedWordSequence A)
    (hx : IsVariableWordSequence x) {w : LocatedWord A}
    (hc : expandLocated x.word w ∈ locatedConstant) :
    w ∈ locatedConstant := by
  intro p hp hz
  obtain ⟨q,hq,hqz⟩ := hx p.1
  apply hc q _ hqz
  rw [expandLocated_toList,List.mem_flatMap]
  exact ⟨p,hp,by simpa [specializeLocated,hz] using hq⟩

theorem locatedFiniteSpan_of_expansion {A : Type*} {L : ℕ → Finset A}
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (w : LocatedWord A) {n : ℕ}
    (hw : w ∈ locatedTail L n) (hn : w.toList ≠ [])
    (hc : expandLocated x.word w ∈ locatedConstant) :
    expandLocated x.word w ∈ locatedFiniteSpan L x.word n := by
  classical
  have hW := constantBlockChoices x hx hc
  let read (p : ℕ × Option A) := (p.1,p.2.getD (Classical.choice (show Nonempty A from by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hn
    cases ho : t.2 with
    | none => exact (hW t ht ho).elim
    | some a => exact ⟨a⟩)))
  let s := w.toList.map read
  refine ⟨s,by simpa [s] using hn,?_,?_,?_⟩
  · rw [List.pairwise_map]
    exact hw.1
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    refine ⟨(hw.2 r hr).1,?_⟩
    cases hSome : r.2 with
    | none => exact (hW r hr hSome).elim
    | some a => simpa [read,hSome] using (hw.2 r hr).2 a hSome
  · change FreeMonoid.lift (fun q : ℕ × Option A => specializeLocated q.2 (x.word q.1)) w = _
    rw [← FreeMonoid.ofList_toList w,FreeMonoid.lift_ofList]
    simp only [s,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    cases hp' : p.2 with
    | none => exact (hW p hp hp').elim
    | some a =>
      simp [expandLocated,FreeMonoid.lift_eval_of,specializeLocated,read,hp']

end HypersmoothCounterexamples.Comparisons
