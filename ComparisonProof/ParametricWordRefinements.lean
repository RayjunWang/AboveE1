import ComparisonProof.ParametricWordModel

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem specializeLocated_position {A : Type*} (a : Option A) {w : LocatedWord A}
    {p : ℕ × Option A} (hp : p ∈ (specializeLocated a w).toList) :
    ∃ q ∈ w.toList, p.1 = q.1 := by
  have he : p.1 ∈ (specializeLocated a w).toList.map Prod.fst := List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [specializeLocated_positions] at he
  obtain ⟨q,hq,hq'⟩ := List.mem_map.mp he
  exact ⟨q,hq,hq'.symm⟩

theorem specializeLocated_ordered {A : Type*} (a : Option A) (w : LocatedWord A)
    (hw : w.toList.Pairwise (fun p q => p.1 < q.1)) :
    (specializeLocated a w).toList.Pairwise (fun p q => p.1 < q.1) := by
  rw [← List.pairwise_map (f := Prod.fst) (R := (·<·))] at hw ⊢
  simpa only [specializeLocated_positions] using hw

theorem expandLocated_ordered {A : Type*} (x : LocatedWordSequence A) (w : LocatedWord A)
    (hw : w.toList.Pairwise (fun p q => p.1 < q.1)) :
    (expandLocated x.word w).toList.Pairwise (fun p q => p.1 < q.1) := by
  rw [expandLocated_toList]
  generalize w.toList = v at hw ⊢
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.flatMap_cons,List.pairwise_append]
    obtain ⟨hHere,hTail⟩ := List.pairwise_cons.mp hw
    refine ⟨specializeLocated_ordered a.2 _ (x.ordered _),ih hTail,fun p hp q hq => ?_⟩
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p',hp',he₁⟩ := specializeLocated_position a.2 hp
    obtain ⟨q',hq',he₂⟩ := specializeLocated_position b.2 hq
    rw [he₁,he₂]
    exact x.separated _ _ (hHere b hb) p' hp' q' hq'

theorem expandLocated_before {A : Type*} (x : LocatedWordSequence A) {v w : LocatedWord A}
    (h : locatedWordBefore v w) :
    locatedWordBefore (expandLocated x.word v) (expandLocated x.word w) := by
  intro p hp q hq
  rw [expandLocated_toList,List.mem_flatMap] at hp hq
  obtain ⟨a,ha,hp⟩ := hp
  obtain ⟨b,hb,hq⟩ := hq
  obtain ⟨p',hp',he₁⟩ := specializeLocated_position a.2 hp
  obtain ⟨q',hq',he₂⟩ := specializeLocated_position b.2 hq
  rw [he₁,he₂]
  exact x.separated _ _ (h a ha b hb) p' hp' q' hq'

def LocatedWordSequence.expand {A : Type*} (x y : LocatedWordSequence A) :
    LocatedWordSequence A where
  word n := expandLocated x.word (y.word n)
  nonempty n := expandLocated_nonempty x.nonempty (y.nonempty n)
  ordered n := expandLocated_ordered x _ (y.ordered n)
  separated i j h := expandLocated_before x (y.separated i j h)

theorem LocatedWordSequence.mem_ge {A : Type*} (x : LocatedWordSequence A)
    (n : ℕ) {p : ℕ × Option A} (hp : p ∈ (x.word n).toList) : n ≤ p.1 := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (x.nonempty n)
    exact (Nat.succ_le_succ (ih hq)).trans (x.separated _ _ (Nat.lt_succ_self _) q hq p hp)

theorem expandLocated_valid {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (x : LocatedWordSequence A) (hx : ∀ n, x.word n ∈ locatedTail L n)
    {n : ℕ} {v : LocatedWord A} (hv : v ∈ locatedTail L n) :
    expandLocated x.word v ∈ locatedTail L n := by
  refine ⟨expandLocated_ordered x _ hv.1,fun p hp => ?_⟩
  rw [expandLocated_toList,List.mem_flatMap] at hp
  obtain ⟨q,hq,hp⟩ := hp
  have hqA := hv.2 q hq
  cases hSome : q.2 with
  | none =>
    have hp' : p ∈ (x.word q.1).toList := by simpa [specializeLocated,hSome] using hp
    exact ⟨hqA.1.trans ((hx _).2 _ hp').1,((hx _).2 _ hp').2⟩
  | some a =>
    rw [specializeLocated,hSome] at hp
    change p ∈ (fillLocatedWord a (x.word q.1)).toList at hp
    rw [show (fillLocatedWord a (x.word q.1)).toList =
      (x.word q.1).toList.map (fun p => (p.1,some (p.2.getD a))) by rfl] at hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have hrA := (hx q.1).2 r hr
    refine ⟨hqA.1.trans hrA.1,fun b hb => ?_⟩
    simp only [Option.some.injEq] at hb
    subst b
    cases ho : r.2 with
    | none => simpa only [ho,Option.getD_none] using hL hrA.1 (hqA.2 a hSome)
    | some z => simpa only [ho,Option.getD_some] using hrA.2 z ho

theorem LocatedWordReduction.trans {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {x y z : LocatedWordSequence A} (hxy : LocatedWordReduction L x y)
    (hyz : LocatedWordReduction L y z) : LocatedWordReduction L x z := by
  obtain ⟨p,hp,hxy⟩ := hxy
  obtain ⟨q,hq,hyz⟩ := hyz
  refine ⟨p.expand q,fun n => expandLocated_valid hL p hp (hq n),fun n => ?_⟩
  rw [← hyz n]
  change expandLocated x.word (expandLocated p.word (q.word n)) = _
  rw [expandLocated_expand,show (fun n => expandLocated x.word (p.word n)) = y.word from funext hxy]

theorem expandLocated_span {A : Type*} {L : ℕ → Finset A}
    (x y : LocatedWordSequence A) {w : LocatedWord A} {n : ℕ}
    (h : w ∈ locatedFiniteSpan L (x.expand y).word n) :
    ∃ v ∈ locatedFiniteSpan L y.word n, expandLocated x.word v = w := by
  obtain ⟨s,hs,hOrder,hL,rfl⟩ := h
  refine ⟨(s.map fun p => fillLocatedWord p.2 (y.word p.1)).prod,⟨s,hs,hOrder,hL,rfl⟩,?_⟩
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact (fillLocatedWord_expand p.2 x.word _).symm

theorem exists_homogeneous_locatedReduction {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x)
    (lower : ℕ) (f : LocatedWord A → Bool) :
    ∃ (z : LocatedWordSequence A) (b : Bool),
      (∀ n, z.word n ∈ locatedTail L (lower+n)) ∧
      IsVariableWordSequence (x.expand z) ∧
      ∀ w ∈ locatedFiniteSpan L (x.expand z).word 0, f w = b := by
  obtain ⟨z,b,hz,hOrder,hColor⟩ :=
    exists_located_homogeneous_span L hL hAll (f ∘ expandLocated x.word) lower
  let Z : LocatedWordSequence A :=
    ⟨z,fun n h => by simpa [h,locatedVariables] using (hz n).2,
      fun n => (hz n).1.1,hOrder⟩
  refine ⟨Z,b,fun n => (hz n).1,fun n => expandLocated_variables hx (hz n).2,fun w hw => ?_⟩
  obtain ⟨v,hv,he⟩ := expandLocated_span x Z hw
  exact he ▸ hColor v hv

end HypersmoothCounterexamples.Comparisons
