import ComparisonProof.ParametricWordDecision

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem wordPrefix_succ {A : Type*} (x : LocatedWordSequence A) (n : ℕ) :
    wordPrefix x (n+1) = wordPrefix x n ++ [x.word n] := by
  rw [wordPrefix,List.ofFn_succ',List.concat_eq_append]
  rfl

theorem wordPrefix_take {A : Type*} (x : LocatedWordSequence A) {n m : ℕ} (h : n≤m) :
    (wordPrefix x m).take n = wordPrefix x n := by
  induction m with
  | zero =>
    have : n=0 := by omega
    subst n
    simp [wordPrefix]
  | succ m ih =>
    by_cases hn : n≤m
    · rw [wordPrefix_succ,List.take_append_of_le_length (by simpa using hn),ih hn]
    · have : n=m+1 := by omega
      subst n
      simp [List.take_of_length_le]

theorem prefix_cut_exists {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) (hy : IsConstantWordSequence y)
    (hr : LocatedWordReduction L x y) (n : ℕ) :
    ∃ d, WordCut L (wordPrefix y n) x d := by
  apply wordCut_exists
  cases n with
  | zero => exact ⟨0,by simpa [wordPrefix] using nil_wordStems L x⟩
  | succ n =>
    obtain ⟨d,_,hd,_⟩ := wordCone_at_prefix hx hy hr n
    exact ⟨d,hd⟩

theorem wordRejects_not_accept {A : Type*} {L : ℕ → Finset A}
    {C : Set (LocatedWordSequence A)} {s : List (LocatedWord A)} {x : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) {d : ℕ} (hs : WordCut L s x d)
    (hReject : WordRejects L C s x) :
    ¬ wordFreeCone L s x⊆C := by
  rw [wordFreeCone_eq_at_cut hx hs]
  exact hReject x (LocatedWordReduction.refl L x) hx d hs.1

theorem wordCut_read_ge_length {A : Type*} {L : ℕ → Finset A}
    {x y : LocatedWordSequence A} {n d : ℕ} (hr : LocatedWordReduction L x y)
    (hd : WordCut L (wordPrefix y (n+1)) x d) :
    n<d := by
  obtain ⟨u,hU,hEq⟩ := hd.1
  have hu : n<u.length := by
    rw [← List.length_map (f := expandLocated x.word),hEq,wordPrefix_length]
    omega
  have hEq' : expandLocated x.word (u[n]) = y.word n := by
    have h := congrArg (·[n]?) hEq
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hu,wordPrefix,List.getElem?_ofFn,
      Option.map_some,Option.some.injEq,dif_pos (Nat.lt_succ_self n)] using h
  obtain ⟨i,hn,hi⟩ := locatedUses_has_index hr n
  rw [← hEq',locatedUses_expand_iff] at hi
  obtain ⟨p,hp,rfl⟩ := hi
  exact hn.trans_lt ((hU.2 _ (List.getElem_mem hu)).2.2.2 p hp)

theorem refinement_decides_reader_prefix {A : Type*} {L : ℕ → Finset A}
    (hL : Monotone L) {C : Set (LocatedWordSequence A)}
    {base x y : LocatedWordSequence A} {d₀ d n m : ℕ} (hbase : IsVariableWordSequence base)
    (hDec : ∀ s d, d₀≤d → WordCut L s base d → WordDecides L C s base)
    (hx : WordRefinement L d₀ base x) (hy : IsConstantWordSequence y)
    (hxy : LocatedWordReduction L x y)
    (hd : d₀≤d) (hcut : WordCut L (wordPrefix y n) x d) (hnm : n≤m) :
    WordDecides L C (wordPrefix y m) x := by
  have hRed := LocatedWordReduction.trans hL hx.red hxy
  obtain ⟨e,he⟩ := prefix_cut_exists hbase hy hRed m
  have hMin : d₀≤e := by
    by_contra hn
    have he₀ : e<d₀ := by omega
    have hSmall : wordPrefix y n ∈ wordStems L base e := by
      have hGet := wordStems_take he.1 n
      rwa [wordPrefix_take y hnm] at hGet
    apply hcut.2 e (he₀.trans_le hd)
    rw [← wordStems_eq_of_prefix L base x (fun k hk => hx.same k (hk.trans he₀))]
    exact hSmall
  exact (hDec _ _ hMin he).mono hL hx.red

theorem wordRejects_one_step {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} {base x : LocatedWordSequence A} {d₀ d : ℕ}
    (hbase : IsVariableWordSequence base)
    (hDec : ∀ s d, d₀≤d → WordCut L s base d → WordDecides L C s base)
    (hx : WordRefinement L d₀ base x) (hd : d₀≤d)
    (s : List (LocatedWord A)) (hs : WordCut L s x d)
    (hr : WordRejects L C s x) :
    ∃ u, WordRefinement L d x u ∧
      ∀ y∈wordFreeCone L s u, WordRejects L C (wordPrefix y (s.length+1)) u := by
  classical
  let q (w : LocatedWord A) := decide (wordFreeCone L (s++[w]) x ⊆ C)
  obtain ⟨u,b,hRed,hVar,hSame,hSpan⟩ :=
    exists_homogeneous_preserving_word_cut L hL hAll x hx.isVariable d q
  let hu : WordRefinement L d x u := ⟨hRed,hVar,fun n hn => (hSame n hn).symm⟩
  have hCut := wordCut_preserved hs hu.same
  have hNext (y : LocatedWordSequence A) (hy : y∈wordFreeCone L s u) :
      q (y.word s.length) = b := by
    have hCone := (wordFreeCone_eq_at_cut hVar hCut) ▸ hy
    obtain ⟨z,hz,hzEq⟩ := hy.2.1
    have hAt : z.word s.length ∈ locatedTail L d :=
      ⟨(hz _).1,fun p hp => ⟨hCone.2.2.2 _ le_rfl p.1
        ((locatedUses_reduct_iff u y z hzEq _ _).mpr ⟨p,hp,rfl⟩),
        ((hz _).2 p hp).2⟩⟩
    apply hSpan
    rw [← hzEq s.length]
    exact locatedFiniteSpan_of_expansion u hVar _ hAt (z.nonempty _) (by rw [hzEq]; exact hy.1 _)
  have hb : b=false := by
    cases b with
    | false => rfl
    | true =>
      have hAcc : wordFreeCone L s u ⊆ C := by
        intro y hy
        have he := hNext y hy
        have hsub : wordFreeCone L (s++[y.word s.length]) x ⊆ C := of_decide_eq_true he
        have hY : y∈wordFreeCone L (s++[y.word s.length]) x :=
          ⟨hy.1,LocatedWordReduction.trans hL hRed hy.2.1,by
            rw [List.length_append,List.length_singleton,wordPrefix_succ,hy.2.2]⟩
        exact hsub hY
      exact ((wordRejects_not_accept hVar hCut (hr.mono hL hRed)) hAcc).elim
  refine ⟨u,hu,fun y hy => ?_⟩
  have hNo : ¬ wordFreeCone L (s++[y.word s.length]) x⊆C := of_decide_eq_false ((hNext y hy).trans hb)
  have hCut' : WordCut L (wordPrefix y s.length) x d := hy.2.2.symm ▸ hs
  have hD := refinement_decides_reader_prefix hL hbase hDec hx hy.1
    (LocatedWordReduction.trans hL hRed hy.2.1) hd hCut' (Nat.le_succ _)
  rw [wordPrefix_succ,hy.2.2] at hD ⊢
  exact (hD.resolve_left hNo).mono hL hRed

end HypersmoothCounterexamples.Comparisons
