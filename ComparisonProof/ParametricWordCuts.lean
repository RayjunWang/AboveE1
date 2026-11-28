import ComparisonProof.ParametricWordRefinements

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def LocatedWordSequence.drop {A : Type*} (x : LocatedWordSequence A) (d : ℕ) : LocatedWordSequence A :=
  ⟨fun n => x.word (d+n),fun _ => x.nonempty _,fun _ => x.ordered _,
    fun _ _ h => x.separated _ _ (Nat.add_lt_add_left h _)⟩

def locatedIdentity {A : Type*} : LocatedWordSequence A where
  word n := FreeMonoid.of (n,none)
  nonempty _ := by simp
  ordered _ := by simp
  separated i j h := by
    intro p hp q hq
    have hp' : p = (i,none) := by simpa using hp
    have hq' : q = (j,none) := by simpa using hq
    simpa [hp',hq'] using h

theorem locatedIdentity_valid {A : Type*} (L : ℕ → Finset A) (n : ℕ) :
    (locatedIdentity (A := A)).word n ∈ locatedTail L n := by
  simp [locatedIdentity,locatedTail]

theorem expandLocated_identityWord {A : Type*} (x : ℕ → LocatedWord A) (n : ℕ) :
    expandLocated x (locatedIdentity.word n) = x n := by
  simp [locatedIdentity,expandLocated,specializeLocated]

theorem LocatedWordReduction.refl {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A) :
    LocatedWordReduction L x x :=
  ⟨locatedIdentity,locatedIdentity_valid L,expandLocated_identityWord x.word⟩

def shiftLocatedWord {A : Type*} (n : ℕ) : LocatedWord A →* LocatedWord A :=
  FreeMonoid.map (fun p => (n+p.1,p.2))

theorem shiftLocatedWord_toList {A : Type*} (n : ℕ) (w : LocatedWord A) :
    (shiftLocatedWord n w).toList = w.toList.map (fun p => (n+p.1,p.2)) := rfl

theorem shiftLocatedWord_valid {A : Type*} (L : ℕ → Finset A) (d n : ℕ)
    {w : LocatedWord A} (hw : w ∈ locatedTail (fun i => L (d+i)) n) :
    shiftLocatedWord d w ∈ locatedTail L (d+n) := by
  refine ⟨?_,fun p hp => ?_⟩
  · rw [shiftLocatedWord_toList,List.pairwise_map]
    exact hw.1.imp (fun h => Nat.add_lt_add_left h _)
  · rw [shiftLocatedWord_toList,List.mem_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨Nat.add_le_add_left (hw.2 q hq).1 _,(hw.2 q hq).2⟩

theorem expandLocated_shift {A : Type*} (x : LocatedWordSequence A) (d : ℕ)
    (w : LocatedWord A) :
    expandLocated x.word (shiftLocatedWord d w) = expandLocated (x.drop d).word w := by
  have hx : (expandLocated x.word).comp (shiftLocatedWord d) = expandLocated (x.drop d).word := by
    apply FreeMonoid.hom_eq
    intro p
    simp [expandLocated,shiftLocatedWord,LocatedWordSequence.drop]
  exact congrFun (congrArg DFunLike.coe hx) w

def precutWord {A : Type*} (d : ℕ) (z : LocatedWordSequence A) (n : ℕ) : LocatedWord A :=
  if n<d then locatedIdentity.word n else shiftLocatedWord d (z.word (n-d))

def precutSequence {A : Type*} (d : ℕ) (z : LocatedWordSequence A) :
    LocatedWordSequence A where
  word := precutWord d z
  nonempty n := by
    by_cases hn : n<d
    · simpa [precutWord,hn] using (locatedIdentity (A := A)).nonempty n
    · simpa [precutWord,hn,shiftLocatedWord_toList] using z.nonempty (n-d)
  ordered n := by
    by_cases hn : n<d
    · simpa [precutWord,hn] using (locatedIdentity (A := A)).ordered n
    · simp only [precutWord,if_neg hn,shiftLocatedWord_toList,List.pairwise_map]
      exact (z.ordered (n-d)).imp (fun h => Nat.add_lt_add_left h _)
  separated i j hij := by
    intro p hp q hq
    by_cases hj : j<d
    · have hi := hij.trans hj
      exact (locatedIdentity (A := A)).separated _ _ hij p
        (by simpa [precutWord,hi] using hp) q (by simpa [precutWord,hj] using hq)
    · simp only [precutWord,if_neg hj,shiftLocatedWord_toList,List.mem_map] at hq
      obtain ⟨q',hq',rfl⟩ := hq
      by_cases hi : i<d
      · have hp' : p = (i,none) := by simpa [precutWord,hi,locatedIdentity] using hp
        subst p
        exact hi.trans_le (Nat.le_add_right _ _)
      · simp only [precutWord,if_neg hi,shiftLocatedWord_toList,List.mem_map] at hp
        obtain ⟨p',hp',rfl⟩ := hp
        exact Nat.add_lt_add_left (z.separated _ _ (by omega) p' hp' q' hq') _

theorem precutSequence_valid {A : Type*} (L : ℕ → Finset A)
    (d : ℕ) {z : LocatedWordSequence A} (hz : ∀ n, z.word n ∈ locatedTail (fun i => L (d+i)) n) :
    ∀ n, (precutSequence d z).word n ∈ locatedTail L n := by
  intro n
  by_cases hn : n<d
  · simpa [precutSequence,precutWord,hn] using locatedIdentity_valid L n
  · have he : d+(n-d)=n := by omega
    simpa [precutSequence,precutWord,hn,he] using shiftLocatedWord_valid L d _ (hz (n-d))

theorem precutSequence_eq_before {A : Type*} (x z : LocatedWordSequence A)
    (d n : ℕ) (hn : n<d) :
    (x.expand (precutSequence d z)).word n = x.word n := by
  change expandLocated x.word (precutWord d z n) = _
  simp [precutWord,hn,expandLocated_identityWord]

theorem precutSequence_eq_drop {A : Type*} (x z : LocatedWordSequence A) (d n : ℕ) :
    (x.expand (precutSequence d z)).word (d+n) = ((x.drop d).expand z).word n := by
  change expandLocated x.word (precutWord d z (d+n)) =
    expandLocated (x.drop d).word (z.word n)
  simp [precutWord,show ¬d+n<d by omega,expandLocated_shift]

theorem precutSequence_reduction {A : Type*} (L : ℕ → Finset A)
    (x : LocatedWordSequence A) (d : ℕ) {z : LocatedWordSequence A}
    (hz : ∀ n, z.word n ∈ locatedTail (fun i => L (d+i)) n) :
    LocatedWordReduction L x (x.expand (precutSequence d z)) :=
  ⟨precutSequence d z,precutSequence_valid L d hz,fun _ => rfl⟩

theorem precutSequence_variable {A : Type*} {x : LocatedWordSequence A} (hx : IsVariableWordSequence x)
    (d : ℕ) {z : LocatedWordSequence A} (hz : IsVariableWordSequence ((x.drop d).expand z)) :
    IsVariableWordSequence (x.expand (precutSequence d z)) := by
  intro n
  by_cases hn : n<d
  · rw [precutSequence_eq_before x z d n hn]
    exact hx n
  · have h : n = d+(n-d) := by omega
    rw [h,precutSequence_eq_drop]
    exact hz _

theorem tail_span_shift {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A)
    (d : ℕ) {w : LocatedWord A} :
    w ∈ locatedFiniteSpan L x.word d →
    w ∈ locatedFiniteSpan (fun i => L (d+i)) (x.drop d).word 0 := by
  rintro ⟨s,hs,hOrder,hValid,rfl⟩
  let r := s.map (fun p => (p.1-d,p.2))
  refine ⟨r,by simpa [r] using hs,?_,?_,?_⟩
  · unfold r
    rw [List.pairwise_map]
    rw [List.pairwise_iff_getElem] at hOrder ⊢
    intro i j hi hj hij
    have hd := (hValid s[i] (List.getElem_mem hi)).1
    have := hOrder i j hi hj hij
    omega
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have he : d+(q.1-d)=q.1 := by have := (hValid q hq).1; omega
    exact ⟨Nat.zero_le _,by simpa only [he] using (hValid q hq).2⟩
  · simp only [r,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have he : d+(p.1-d)=p.1 := by have := (hValid p hp).1; omega
    simp [LocatedWordSequence.drop,he]

theorem exists_homogeneous_preserving_word_cut {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (d : ℕ) (q : LocatedWord A → Bool) :
    ∃ (y : LocatedWordSequence A) (b : Bool), LocatedWordReduction L x y ∧
      IsVariableWordSequence y ∧ (∀ n<d, y.word n=x.word n) ∧
      ∀ w ∈ locatedFiniteSpan L y.word d, q w=b := by
  let L' (n : ℕ) := L (d+n)
  have hL' : Monotone L' := fun i j h => hL (Nat.add_le_add_left h _)
  have hAll' (a : A) : ∃ n, a∈L' n := by
    obtain ⟨n,hn⟩ := hAll a
    exact ⟨n,hL (Nat.le_add_left _ _) hn⟩
  obtain ⟨z,b,hz,hVariable,hSpan⟩ := exists_homogeneous_locatedReduction L' hL' hAll' (x.drop d)
    (fun n => hx (d+n)) 0 q
  have hValid (n : ℕ) : z.word n ∈ locatedTail L' n := by simpa using hz n
  let y := x.expand (precutSequence d z)
  refine ⟨y,b,precutSequence_reduction L x d hValid,precutSequence_variable hx d hVariable,
    fun n hn => precutSequence_eq_before x z d n hn,fun w hw => ?_⟩
  have hh := tail_span_shift L y d hw
  have he : (y.drop d).word = ((x.drop d).expand z).word :=
    funext (precutSequence_eq_drop x z d)
  rw [he] at hh
  exact hSpan w hh

end HypersmoothCounterexamples.Comparisons
