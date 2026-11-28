import ComparisonProof.ParametricWordStems

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def wordPrefix {A : Type*} (x : LocatedWordSequence A) (m : ℕ) : List (LocatedWord A) :=
  List.ofFn fun i : Fin m => x.word i

@[simp] theorem wordPrefix_length {A : Type*} (x : LocatedWordSequence A) (m : ℕ) :
    (wordPrefix x m).length=m := by simp [wordPrefix]

def wordCone {A : Type*} (L : ℕ → Finset A) (s : List (LocatedWord A))
    (x : LocatedWordSequence A) (d : ℕ) : Set (LocatedWordSequence A) :=
  {y | IsConstantWordSequence y ∧ LocatedWordReduction L x y ∧ wordPrefix y s.length=s ∧
    ∀ n≥s.length, ∀ i, locatedUses x (y.word n) i → d ≤ i}

theorem locatedUses_reduction_composition {A : Type*} {L : ℕ → Finset A}
    {x y z : LocatedWordSequence A}
    (_hxy : LocatedWordReduction L x y) (hyz : LocatedWordReduction L y z)
    {n j : ℕ} (hu : locatedUses x (z.word n) j) :
    ∃ i, locatedUses y (z.word n) i ∧ locatedUses x (y.word i) j := by
  obtain ⟨t,_ht,he⟩ := hyz
  obtain ⟨p,hp,q,hq,hpq⟩ := hu
  rw [← he n,expandLocated_toList,List.mem_flatMap] at hp
  obtain ⟨r,hr,hpr⟩ := hp
  obtain ⟨s,hs,he'⟩ := specializeLocated_position r.2 hpr
  exact ⟨r.1,(locatedUses_reduct_iff y z t he n r.1).mpr ⟨r,hr,rfl⟩,
    ⟨s,hs,q,hq,he'.symm.trans hpq⟩⟩

theorem wordCone_mono {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {s : List (LocatedWord A)} {x y : LocatedWordSequence A} {d : ℕ}
    (hxy : LocatedWordReduction L x y) :
    wordCone L s y d ⊆ wordCone L s x d := by
  intro z hz
  refine ⟨hz.1,LocatedWordReduction.trans hL hxy hz.2.1,hz.2.2.1,fun n hn i hi => ?_⟩
  obtain ⟨j,hzy,hyx⟩ := locatedUses_reduction_composition hxy hz.2.1 hi
  obtain ⟨w,hw,he⟩ := hxy
  obtain ⟨p,hp,rfl⟩ := (locatedUses_reduct_iff x y w he j i).mp hyx
  exact (hz.2.2.2 n hn j hzy).trans ((hw j).2 p hp).1

theorem wordCone_stems {A : Type*} {L : ℕ → Finset A} (x y : LocatedWordSequence A)
    (hx : IsVariableWordSequence x) (hy : IsConstantWordSequence y) (hr : LocatedWordReduction L x y)
    (m d : ℕ) (hSupport : ∀ (n : ℕ), n<m → ∀ i, locatedUses x (y.word n) i → i<d) :
    wordPrefix y m ∈ wordStems L x d := by
  obtain ⟨z,hz,he⟩ := hr
  refine ⟨wordPrefix z m,⟨?_,?_⟩,?_⟩
  · rw [wordPrefix,List.pairwise_ofFn]
    intro i j hij
    exact z.separated _ _ hij
  · intro w hw
    unfold wordPrefix at hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    refine ⟨z.nonempty _,constantBlockChoices x hx (by rw [he]; exact hy _),?_,?_⟩
    · refine ⟨(hz j).1,fun p hp => ⟨Nat.zero_le _,((hz j).2 p hp).2⟩⟩
    · intro p hp
      exact hSupport j.val j.isLt p.1 ((locatedUses_reduct_iff x y z he j p.1).mpr ⟨p,hp,rfl⟩)
  · simp [wordPrefix,List.map_ofFn,Function.comp_def,he]

theorem exists_wordCut_after {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (hr : LocatedWordReduction L x y) (j : ℕ) :
    ∃ d : ℕ, j<d ∧
      (∀ n ≤ j, ∀ i, locatedUses x (y.word n) i → i < d) ∧
      (∀ n > j, ∀ i, locatedUses x (y.word n) i → d ≤ i) := by
  classical
  let S := (locatedUses_finite hr j).toFinset
  obtain ⟨i,hj,hi⟩ := locatedUses_has_index hr j
  have hip : i ∈ S := (locatedUses_finite hr j).mem_toFinset.mpr hi
  have hS : S.Nonempty := ⟨i,hip⟩
  let m := S.max' hS
  have hm := Finset.max'_mem S hS
  have hUsed : locatedUses x (y.word j) m := (locatedUses_finite hr j).mem_toFinset.mp hm
  have hjm := hj.trans (Finset.le_max' S i hip)
  refine ⟨m+1,by omega,fun n hn t ht => ?_,fun n hn t ht =>
    supports_of_reduct_before hr hn hUsed ht⟩
  rcases lt_or_eq_of_le hn with hlt | rfl
  · exact (supports_of_reduct_before hr hlt ht hUsed).trans (Nat.lt_succ_self _)
  · exact Nat.lt_succ_of_le (Finset.le_max' S t ((locatedUses_finite hr _).mem_toFinset.mpr ht))

theorem wordCone_at_prefix {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) (hy : IsConstantWordSequence y)
    (hr : LocatedWordReduction L x y) (j : ℕ) :
    ∃ d : ℕ, j<d ∧ wordPrefix y (j+1) ∈ wordStems L x d ∧
      y ∈ wordCone L (wordPrefix y (j+1)) x d := by
  obtain ⟨d,hd,hBelow,hAbove⟩ := exists_wordCut_after hr j
  exact ⟨d,hd,wordCone_stems x y hx hy hr _ _ (fun n hn => hBelow n (Nat.le_of_lt_succ hn)),
    hy,hr,by simp,by simpa using hAbove⟩

end HypersmoothCounterexamples.Comparisons
