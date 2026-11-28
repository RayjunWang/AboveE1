import ComparisonProof.ParametricWordAmalgamation

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def wordFreeCone {A : Type*} (L : ℕ → Finset A) (s : List (LocatedWord A))
    (x : LocatedWordSequence A) : Set (LocatedWordSequence A) :=
  {y | IsConstantWordSequence y ∧ LocatedWordReduction L x y ∧ wordPrefix y s.length=s}

def WordCut {A : Type*} (L : ℕ → Finset A) (s : List (LocatedWord A))
    (x : LocatedWordSequence A) (d : ℕ) : Prop :=
  s ∈ wordStems L x d ∧ ∀ e : ℕ, e < d → s ∉ wordStems L x e

theorem wordCut_exists {A : Type*} {L : ℕ → Finset A} (s : List (LocatedWord A))
    (x : LocatedWordSequence A) (h : ∃ d, s ∈ wordStems L x d) :
    ∃ d, WordCut L s x d := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hlt => Nat.find_min h hlt⟩

theorem wordCut_preserved {A : Type*} {L : ℕ → Finset A} {s : List (LocatedWord A)}
    {x y : LocatedWordSequence A} {d : ℕ} (h : WordCut L s x d)
    (hEq : ∀ n<d, x.word n=y.word n) : WordCut L s y d := by
  refine ⟨(wordStems_eq_of_prefix L x y hEq) ▸ h.1,fun e he => ?_⟩
  rw [← wordStems_eq_of_prefix L x y (fun n hn => hEq n (hn.trans he))]
  exact h.2 e he

theorem nil_wordStems {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A) :
    [] ∈ wordStems L x 0 :=
  ⟨[],⟨List.Pairwise.nil,by simp⟩,rfl⟩

theorem wordFreeCone_eq_at_cut {A : Type*} {L : ℕ → Finset A} {s : List (LocatedWord A)}
    {x : LocatedWordSequence A} (hx : IsVariableWordSequence x) {d : ℕ}
    (hs : WordCut L s x d) : wordFreeCone L s x = wordCone L s x d := by
  ext y
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2,?_⟩,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩
  intro n hn i hi
  by_cases sz : s=[]
  · have hd : d=0 := by
      by_contra hd
      exact hs.2 0 (Nat.pos_of_ne_zero hd) (sz.symm ▸ nil_wordStems L x)
    omega
  · let j := s.length-1
    have hLen : j+1=s.length := by
      have h := List.length_pos_of_ne_nil sz
      omega
    obtain ⟨e,_,hStem,hCone⟩ := wordCone_at_prefix hx h.1 h.2.1 j
    rw [hLen,h.2.2] at hStem hCone
    have hde : d≤e := by
      by_contra hde
      exact hs.2 e (by omega) hStem
    exact hde.trans (hCone.2.2.2 n hn i hi)

theorem wordFreeCone_mono {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {s : List (LocatedWord A)} {x y : LocatedWordSequence A} (hxy : LocatedWordReduction L x y) :
    wordFreeCone L s y ⊆ wordFreeCone L s x :=
  fun _ h => ⟨h.1,LocatedWordReduction.trans hL hxy h.2.1,h.2.2⟩

def WordRejects {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A))
    (s : List (LocatedWord A)) (x : LocatedWordSequence A) : Prop :=
  ∀ y, LocatedWordReduction L x y → IsVariableWordSequence y → ∀ d,
    s ∈ wordStems L y d → ¬ wordCone L s y d ⊆ C

def WordDecides {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A))
    (s : List (LocatedWord A)) (x : LocatedWordSequence A) : Prop :=
  wordFreeCone L s x ⊆ C ∨ WordRejects L C s x

theorem WordRejects.mono {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {C : Set (LocatedWordSequence A)} {s : List (LocatedWord A)} {x y : LocatedWordSequence A}
    (h : WordRejects L C s x) (hxy : LocatedWordReduction L x y) : WordRejects L C s y :=
  fun z hyz => h z (LocatedWordReduction.trans hL hxy hyz)

theorem WordDecides.mono {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {C : Set (LocatedWordSequence A)} {s : List (LocatedWord A)} {x y : LocatedWordSequence A}
    (h : WordDecides L C s x) (hxy : LocatedWordReduction L x y) : WordDecides L C s y :=
  h.imp ((wordFreeCone_mono hL hxy).trans) (fun hr => hr.mono hL hxy)

structure WordRefinement {A : Type*} (L : ℕ → Finset A) (d : ℕ)
    (x y : LocatedWordSequence A) : Prop where
  red : LocatedWordReduction L x y
  isVariable : IsVariableWordSequence y
  same : ∀ n<d, x.word n=y.word n

theorem WordRefinement.refl {A : Type*} (L : ℕ → Finset A) (d : ℕ)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) : WordRefinement L d x x :=
  ⟨LocatedWordReduction.refl L x,hx,fun _ _ => rfl⟩

theorem WordRefinement.trans {A : Type*} {L : ℕ → Finset A} (hL : Monotone L) {d : ℕ}
    {x y z : LocatedWordSequence A} (h : WordRefinement L d x y) (h' : WordRefinement L d y z) :
    WordRefinement L d x z :=
  ⟨LocatedWordReduction.trans hL h.red h'.red,h'.isVariable,fun n hn => (h.same n hn).trans (h'.same n hn)⟩

theorem exists_deciding_word_cut {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (C : Set (LocatedWordSequence A)) (s : List (LocatedWord A)) (x : LocatedWordSequence A)
    (hx : IsVariableWordSequence x) (d : ℕ) (hs : WordCut L s x d) :
    ∃ y, WordRefinement L d x y ∧ WordDecides L C s y := by
  classical
  by_cases h : WordRejects L C s x
  · exact ⟨x,WordRefinement.refl L d x hx,Or.inr h⟩
  · have he : ∃ y, LocatedWordReduction L x y ∧ IsVariableWordSequence y ∧
        ∃ e, s∈wordStems L y e ∧ wordCone L s y e⊆C := by
      unfold WordRejects at h
      push Not at h
      exact h
    obtain ⟨y,hxy,hy,e,hs',ha⟩ := he
    obtain ⟨z,hxz,hz,hSame,hSub⟩ := wordCone_amalgamate hL hx hy hxy s d e hs'
    have hCut := wordCut_preserved hs (fun n hn => (hSame n hn).symm)
    refine ⟨z,⟨hxz,hz,fun n hn => (hSame n hn).symm⟩,Or.inl ?_⟩
    rw [wordFreeCone_eq_at_cut hz hCut]
    exact hSub.trans ha

theorem thin_word_cut {A J : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (d : ℕ) (P : J → LocatedWordSequence A → Prop)
    (hMono : ∀ j {x y}, WordRefinement L d x y → P j x → P j y)
    (S : Finset J) (x : LocatedWordSequence A) (hx : IsVariableWordSequence x)
    (hStep : ∀ j∈S, ∀ y, WordRefinement L d x y → ∃ z, WordRefinement L d y z ∧ P j z) :
    ∃ y, WordRefinement L d x y ∧ ∀ j∈S, P j y := by
  classical
  have h (T : Finset J) (hTS : T⊆S) : ∃ y, WordRefinement L d x y ∧ ∀ j∈T, P j y := by
    induction T using Finset.induction with
    | empty => exact ⟨x,WordRefinement.refl L d x hx,by simp⟩
    | insert j T hj ih =>
      obtain ⟨y,hxy,hY⟩ := ih (fun k hk => hTS (Finset.mem_insert_of_mem hk))
      obtain ⟨z,hyz,hZ⟩ := hStep j (hTS (Finset.mem_insert_self _ _)) y hxy
      refine ⟨z,hxy.trans hL hyz,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hZ
      · exact hMono k hyz (hY k hk)
  exact h S subset_rfl

theorem exists_word_fusion {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (P : ℕ → LocatedWordSequence A → Prop)
    (hStep : ∀ n x, IsVariableWordSequence x →
      ∃ y, WordRefinement L n x y ∧ P n y)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) :
    ∃ U : ℕ → LocatedWordSequence A, U 0 = x ∧
      (∀ n, IsVariableWordSequence (U n)) ∧
      (∀ n, WordRefinement L n (U n) (U (n+1)) ∧ P n (U (n+1))) := by
  classical
  let S := {x : LocatedWordSequence A // IsVariableWordSequence x}
  let step (n : ℕ) (x : S) : S :=
    ⟨(hStep n x.val x.property).choose,(hStep n x.val x.property).choose_spec.1.isVariable⟩
  let U : ℕ → S := Nat.rec ⟨x,hx⟩ step
  exact ⟨fun n => (U n).val,rfl,fun n => (U n).property,fun n => (hStep n _ (U n).property).choose_spec⟩

theorem exists_word_fusion_after {A : Type*} {L : ℕ → Finset A}
    (P : ℕ → LocatedWordSequence A → Prop) (d₀ : ℕ)
    (hStep : ∀ n ≥ d₀, ∀ x, IsVariableWordSequence x →
      ∃ y, WordRefinement L n x y ∧ P n y)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) :
    ∃ U : ℕ → LocatedWordSequence A, U 0 = x ∧
      (∀ n, IsVariableWordSequence (U n)) ∧
      (∀ n, WordRefinement L n (U n) (U (n+1))) ∧
      (∀ n ≥ d₀, P n (U (n+1))) ∧ U d₀ = x := by
  classical
  let S := {x : LocatedWordSequence A // IsVariableWordSequence x}
  let step (n : ℕ) (x : S) : S :=
    if hn : d₀≤n then
      ⟨(hStep n hn x.val x.property).choose,(hStep n hn x.val x.property).choose_spec.1.isVariable⟩
    else x
  let U : ℕ → S := Nat.rec ⟨x,hx⟩ step
  have hEarly (n : ℕ) (hn : n≤d₀) : U n = ⟨x,hx⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step n (U n) = _
      simpa only [step,dif_neg (by omega : ¬d₀≤n)] using ih (Nat.le_of_succ_le hn)
  refine ⟨fun n => (U n).val,rfl,fun n => (U n).property,fun n => ?_,fun n hn => ?_,?_⟩
  · change WordRefinement L n (U n).val (step n (U n)).val
    by_cases hn : d₀≤n
    · simpa only [step,dif_pos hn] using (hStep n hn _ (U n).property).choose_spec.1
    · simpa only [step,dif_neg hn] using WordRefinement.refl L n _ (U n).property
  · change P n (step n (U n)).val
    simpa only [step,dif_pos hn] using (hStep n hn _ (U n).property).choose_spec.2
  · exact congrArg Subtype.val (hEarly d₀ le_rfl)

theorem wordStems_take {A : Type*} {L : ℕ → Finset A} {x : LocatedWordSequence A}
    {d : ℕ} {s : List (LocatedWord A)} (hs : s∈wordStems L x d) (n : ℕ) :
    s.take n ∈ wordStems L x d := by
  obtain ⟨raw,hraw,rfl⟩ := hs
  refine ⟨raw.take n,⟨hraw.1.sublist (List.take_sublist n raw),
    fun w hw => hraw.2 w (List.mem_of_mem_take hw)⟩,?_⟩
  exact List.map_take

theorem wordCut_monotone_take {A : Type*} {L : ℕ → Finset A} {x : LocatedWordSequence A}
    {d e n : ℕ} {s : List (LocatedWord A)} (he : WordCut L s x e)
    (hd : WordCut L (s.take n) x d) : d≤e := by
  by_contra ho
  exact hd.2 e (by omega) (wordStems_take he.1 n)

theorem exists_deciding_words {A : Type*} {L : ℕ → Finset A}
    (hL : Monotone L) (C : Set (LocatedWordSequence A))
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (d₀ : ℕ) :
    ∃ y, WordRefinement L d₀ x y ∧
      ∀ (s : List (LocatedWord A)) (d : ℕ), d₀≤d → WordCut L s y d → WordDecides L C s y := by
  classical
  let P (d : ℕ) (x : LocatedWordSequence A) :=
    ∀ s : List (LocatedWord A), WordCut L s x d → WordDecides L C s x
  have hStage (d : ℕ) (_ : d₀≤d) (u : LocatedWordSequence A)
      (hu : IsVariableWordSequence u) : ∃ v, WordRefinement L d u v ∧ P d v := by
    let S := (finite_wordStems L u d).toFinset
    let Q (s : List (LocatedWord A)) (v : LocatedWordSequence A) :=
      WordCut L s v d → WordDecides L C s v
    have hMono (s : List (LocatedWord A)) {v w : LocatedWordSequence A}
        (hv : WordRefinement L d v w) (hQ : Q s v) : Q s w :=
      fun hc => (hQ (wordCut_preserved hc (fun n hn => (hv.same n hn).symm))).mono hL hv.red
    obtain ⟨v,huv,hQ⟩ := thin_word_cut hL d Q hMono S u hu (by
      intro s _ v huv
      by_cases hs : WordCut L s v d
      · obtain ⟨w,hvw,hD⟩ := exists_deciding_word_cut hL C s v huv.isVariable d hs
        exact ⟨w,hvw,fun _ => hD⟩
      · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun h => (hs h).elim⟩)
    refine ⟨v,huv,fun s hs => hQ s ((finite_wordStems L u d).mem_toFinset.mpr ?_) hs⟩
    rw [wordStems_eq_of_prefix L u v huv.same]
    exact hs.1
  obtain ⟨U,hU0,hUv,hU,hP,hInitial⟩ := exists_word_fusion_after P d₀ hStage x hx
  let move (n : ℕ) := (hU n).red
  let stay (n i : ℕ) (hi : i<n) := ((hU n).same i hi).symm
  let y := wordFusionLimit U stay
  have hy : IsVariableWordSequence y := wordFusionLimit_variable U stay hUv
  have hStart : WordRefinement L d₀ x y := by
    rw [← hInitial]
    exact ⟨wordFusionLimit_reduces hL U move stay _,hy,
      fun n hn => (wordFusionLimit_preserves U stay _ _ hn).symm⟩
  refine ⟨y,hStart,fun s d hd hs => ?_⟩
  have hCut : WordCut L s (U (d+1)) d := wordCut_preserved hs (fun n hn =>
    wordFusionLimit_preserves U stay _ _ (hn.trans (Nat.lt_succ_self _)))
  exact (hP d hd s hCut).mono hL (wordFusionLimit_reduces hL U move stay _)

end HypersmoothCounterexamples.Comparisons
