import ComparisonProof.ParametricWordCones

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem templateIndex_ge {A : Type*} {L : ℕ → Finset A} {d : ℕ} {raw : List (LocatedWord A)}
    (h : WordStemTemplates L d raw) (n : ℕ) (hn : n<raw.length) :
    ∀ p ∈ (raw[n]).toList, n ≤ p.1 := by
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    intro p hp
    have hn' : n<raw.length := (Nat.lt_succ_self n).trans hn
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _
      (h.2 raw[n] (List.getElem_mem hn')).1
    have hbefore := List.pairwise_iff_getElem.mp h.1 n (n+1) hn' hn (Nat.lt_succ_self n) q hq p hp
    exact (Nat.succ_le_succ (ih hn' q hq)).trans hbefore

theorem prefix_reading_template {A : Type*} {L : ℕ → Finset A}
    {y z : LocatedWordSequence A} {s : List (LocatedWord A)} {d : ℕ}
    (hs : s∈wordStems L y d) (hc : wordPrefix z s.length=s) {n : ℕ} (hn : n<s.length) :
    ∃ w : LocatedWord A, w∈locatedTail L n ∧ w.toList ≠ [] ∧
      expandLocated y.word w = z.word n := by
  obtain ⟨raw,hraw,hEq⟩ := hs
  have hr : n<raw.length := by rw [← List.length_map (f := expandLocated y.word),hEq]; exact hn
  let w := raw[n]
  have hw := hraw.2 w (List.getElem_mem hr)
  have he : expandLocated y.word w = z.word n := by
    have h := congrArg (·[n]?) (hEq.trans hc.symm)
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hr,wordPrefix,
      List.getElem?_ofFn,Option.map_some,Option.some.injEq,dif_pos hn] using h
  exact ⟨w,⟨hw.2.2.1.1,fun p hp => ⟨templateIndex_ge hraw n hr p hp,
    (hw.2.2.1.2 p hp).2⟩⟩,hw.1,he⟩

def spliceWordTail {A : Type*} (x z : LocatedWordSequence A) (d e n : ℕ) : LocatedWord A :=
  if n<d then x.word n else z.word (e+n)

def rawSpliceWordTail {A : Type*} (z : LocatedWordSequence A) (d e : ℕ) : LocatedWordSequence A where
  word := spliceWordTail locatedIdentity z d e
  nonempty n := by
    by_cases hn : n<d
    · simpa [spliceWordTail,hn] using (locatedIdentity (A := A)).nonempty n
    · simpa [spliceWordTail,hn] using z.nonempty (e+n)
  ordered n := by
    by_cases hn : n<d
    · simpa [spliceWordTail,hn] using (locatedIdentity (A := A)).ordered n
    · simpa [spliceWordTail,hn] using z.ordered (e+n)
  separated i j hij := by
    intro p hp q hq
    by_cases hi : i<d
    · have he : p = (i,none) := by simpa [spliceWordTail,hi,locatedIdentity] using hp
      subst p
      by_cases hj : j<d
      · have he : q = (j,none) := by simpa [spliceWordTail,hj,locatedIdentity] using hq
        simpa [he] using hij
      · exact hij.trans_le ((Nat.le_add_left j e).trans
          (z.mem_ge _ (by simpa [spliceWordTail,hj] using hq)))
    · have hj : ¬ j<d := by omega
      exact z.separated _ _ (Nat.add_lt_add_left hij _) p
        (by simpa [spliceWordTail,hi] using hp) q (by simpa [spliceWordTail,hj] using hq)

theorem rawSpliceWordTail_valid {A : Type*} (L : ℕ → Finset A)
    (z : LocatedWordSequence A) (hZ : ∀ n, z.word n ∈ locatedTail L n) (d e : ℕ) :
    ∀ n, (rawSpliceWordTail z d e).word n ∈ locatedTail L n := by
  intro n
  change spliceWordTail locatedIdentity z d e n ∈ _
  by_cases hn : n<d
  · simpa [spliceWordTail,hn] using locatedIdentity_valid L n
  · rw [spliceWordTail,if_neg hn]
    exact ⟨(hZ (e+n)).1,fun p hp => ⟨(Nat.le_add_left n e).trans ((hZ _).2 p hp).1,
      ((hZ _).2 p hp).2⟩⟩

theorem expandLocated_eq_of_above {A : Type*} (x y : LocatedWordSequence A) {d : ℕ}
    (hEq : ∀ n≥d, x.word n = y.word n) (w : LocatedWord A)
    (hw : ∀ p∈w.toList, d≤p.1) : expandLocated x.word w = expandLocated y.word w := by
  apply FreeMonoid.toList.injective
  rw [expandLocated_toList,expandLocated_toList]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [hEq p.1 (hw p hp)]

theorem wordCone_amalgamate {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {x y : LocatedWordSequence A} (hx : IsVariableWordSequence x)
    (hy : IsVariableWordSequence y) (hxy : LocatedWordReduction L x y)
    (s : List (LocatedWord A)) (d e : ℕ) (hs : s∈wordStems L y e) :
    ∃ X : LocatedWordSequence A, LocatedWordReduction L x X ∧ IsVariableWordSequence X ∧
      (∀ n<d, X.word n=x.word n) ∧ wordCone L s X d ⊆ wordCone L s y e := by
  obtain ⟨z,hz,he⟩ := hxy
  let v := rawSpliceWordTail z d e
  let X := x.expand v
  have hRoot (n : ℕ) (hn : n<d) : X.word n = x.word n := by
    change expandLocated x.word (spliceWordTail locatedIdentity z d e n) = _
    simpa only [spliceWordTail,if_pos hn] using expandLocated_identityWord x.word n
  have hTail (n : ℕ) (hn : d≤n) : X.word n = y.word (e+n) := by
    change expandLocated x.word (spliceWordTail locatedIdentity z d e n) = _
    simpa only [spliceWordTail,if_neg (not_lt_of_ge hn)] using he (e+n)
  have hVar : IsVariableWordSequence X := by
    intro n
    by_cases hn : n<d
    · rw [hRoot n hn]; exact hx n
    · rw [hTail n (Nat.le_of_not_gt hn)]; exact hy _
  refine ⟨X,⟨v,rawSpliceWordTail_valid L z hz d e,fun _ => rfl⟩,hVar,hRoot,?_⟩
  intro t ht
  obtain ⟨w,hw,hwEq⟩ := ht.2.1
  have hCut (n : ℕ) (hn : s.length≤n) (p : ℕ×Option A) (hp : p∈(w.word n).toList) : d≤p.1 :=
    ht.2.2.2 n hn p.1 ((locatedUses_reduct_iff X t w hwEq n p.1).mpr ⟨p,hp,rfl⟩)
  have hEval (n : ℕ) (hn : s.length≤n) :
      expandLocated y.word (shiftLocatedWord e (w.word n)) = t.word n := by
    rw [expandLocated_shift,← hwEq n]
    exact expandLocated_eq_of_above (y.drop e) X
      (fun i hi => (hTail i hi).symm) _ (hCut n hn)
  have hTerm (n : ℕ) :
      ∃ u : LocatedWord A, u∈locatedTail L n ∧ u.toList ≠ [] ∧
        expandLocated y.word u=t.word n := by
    by_cases hn : n<s.length
    · exact prefix_reading_template hs ht.2.2.1 hn
    · have hValid : w.word n ∈ locatedTail (fun i => L (e+i)) n :=
        ⟨(hw n).1,fun p hp => ⟨((hw n).2 p hp).1,
          fun a ha => hL (Nat.le_add_left _ _) (((hw n).2 p hp).2 a ha)⟩⟩
      have heq := shiftLocatedWord_valid L e n hValid
      refine ⟨shiftLocatedWord e (w.word n),
        ⟨heq.1,fun p hp => ⟨(Nat.le_add_left _ _).trans (heq.2 p hp).1,(heq.2 p hp).2⟩⟩,
        by simpa [shiftLocatedWord_toList] using w.nonempty n,hEval n (Nat.le_of_not_gt hn)⟩
  have hRed := wordSequence_of_pointwise_reductions hTerm
  refine ⟨ht.1,hRed,ht.2.2.1,fun n hn j hj => ?_⟩
  rw [← hEval n hn,locatedUses_expand_iff] at hj
  obtain ⟨p,hp,rfl⟩ := hj
  rw [shiftLocatedWord_toList,List.mem_map] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  exact Nat.le_add_right _ _

end HypersmoothCounterexamples.Comparisons
