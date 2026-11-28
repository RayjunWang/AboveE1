import ComparisonProof.ParametricWordSpan

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def locatedWordBefore {A : Type*} (u v : LocatedWord A) : Prop :=
  ∀ a ∈ u.toList, ∀ b ∈ v.toList, a.1<b.1

def locatedConstant {A : Type*} : Set (LocatedWord A) :=
  {w | ∀ p ∈ w.toList, p.2 ≠ none}

def specializeLocated {A : Type*} (a : Option A) (w : LocatedWord A) : LocatedWord A :=
  a.elim w (fun z => fillLocatedWord z w)

def expandLocated {A : Type*} (x : ℕ → LocatedWord A) :
    LocatedWord A →* LocatedWord A :=
  FreeMonoid.lift (fun q : ℕ × Option A => specializeLocated q.2 (x q.1))

theorem expandLocated_toList {A : Type*} (x : ℕ → LocatedWord A) (w : LocatedWord A) :
    (expandLocated x w).toList =
      w.toList.flatMap (fun p => (specializeLocated p.2 (x p.1)).toList) := by
  have h (v : List (ℕ × Option A)) :
      (expandLocated x (FreeMonoid.ofList v)).toList =
        v.flatMap (fun p => (specializeLocated p.2 (x p.1)).toList) := by
    induction v with
    | nil => simp [expandLocated]
    | cons p ps ih =>
      change (expandLocated x (FreeMonoid.of p * FreeMonoid.ofList ps)).toList = _
      rw [map_mul,FreeMonoid.toList_mul,ih]
      rfl
  simpa using h w.toList

theorem specializeLocated_positions {A : Type*} (a : Option A) (w : LocatedWord A) :
    (specializeLocated a w).toList.map Prod.fst = w.toList.map Prod.fst := by
  cases a <;> simp [specializeLocated,fillLocatedWord,List.map_map,Function.comp_def]

theorem fillLocatedWord_has_no_variable {A : Type*} (a : A) (w : LocatedWord A) :
    fillLocatedWord a w ∈ locatedConstant := by
  intro p hp
  rw [show (fillLocatedWord a w).toList = w.toList.map (fun p => (p.1,some (p.2.getD a))) by rfl] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  simp

theorem specializeLocated_nonempty {A : Type*} (a : Option A) {w : LocatedWord A}
    (h : w.toList ≠ []) : (specializeLocated a w).toList ≠ [] := by
  intro he
  have heq := specializeLocated_positions a w
  rw [he,List.map_nil,eq_comm,List.map_eq_nil_iff] at heq
  exact h heq

theorem expandLocated_nonempty {A : Type*} {x : ℕ → LocatedWord A}
    (hx : ∀ n, (x n).toList ≠ []) {w : LocatedWord A}
    (hw : w.toList ≠ []) : (expandLocated x w).toList ≠ [] := by
  intro he
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hw
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (specializeLocated_nonempty p.2 (hx p.1))
  have h : q ∈ (expandLocated x w).toList := by
    rw [expandLocated_toList,List.mem_flatMap]
    exact ⟨p,hp,hq⟩
  simp [he] at h

theorem expandLocated_variables {A : Type*} {x : ℕ → LocatedWord A}
    (hx : ∀ i, x i ∈ locatedVariables) {w : LocatedWord A}
    (hw : w ∈ locatedVariables) : expandLocated x w ∈ locatedVariables := by
  obtain ⟨a,ha,ha0⟩ := hw
  obtain ⟨b,hb,hb0⟩ := hx a.1
  refine ⟨b,?_,hb0⟩
  rw [expandLocated_toList,List.mem_flatMap]
  exact ⟨a,ha,by simpa [specializeLocated,ha0] using hb⟩

theorem expandLocated_const {A : Type*} (x : ℕ → LocatedWord A) {w : LocatedWord A}
    (hw : w ∈ locatedConstant) : expandLocated x w ∈ locatedConstant := by
  intro q hq
  rw [expandLocated_toList,List.mem_flatMap] at hq
  obtain ⟨p,hp,hq⟩ := hq
  have hp0 := hw p hp
  cases ho : p.2 with
  | none => exact (hp0 ho).elim
  | some a =>
    exact fillLocatedWord_has_no_variable a (x p.1) q (by simpa [specializeLocated,ho] using hq)

theorem fillLocatedWord_idem {A : Type*} (a b : A) (w : LocatedWord A) :
    fillLocatedWord a (fillLocatedWord b w) = fillLocatedWord b w := by
  apply FreeMonoid.toList.injective
  simp [fillLocatedWord,List.map_map,Function.comp_def]

theorem fillLocatedWord_expand {A : Type*} (a : A) (x : ℕ → LocatedWord A) (w : LocatedWord A) :
    fillLocatedWord a (expandLocated x w) = expandLocated x (fillLocatedWord a w) := by
  have h : (fillLocatedWord a).comp (expandLocated x) =
      (expandLocated x).comp (fillLocatedWord a) := by
    apply FreeMonoid.hom_eq
    intro p
    simp only [MonoidHom.comp_apply,expandLocated,FreeMonoid.lift_eval_of,fillLocatedWord,
      FreeMonoid.map_of]
    change fillLocatedWord a (specializeLocated p.2 (x p.1)) =
      specializeLocated (some (p.2.getD a)) (x p.1)
    cases p.2 <;> simp [specializeLocated,fillLocatedWord_idem]
  exact congrFun (congrArg DFunLike.coe h) w

theorem expandLocated_expand {A : Type*} (x y : ℕ → LocatedWord A) (w : LocatedWord A) :
    expandLocated x (expandLocated y w) = expandLocated (fun n => expandLocated x (y n)) w := by
  have h : (expandLocated x).comp (expandLocated y) =
      expandLocated (fun n => expandLocated x (y n)) := by
    apply FreeMonoid.hom_eq
    intro p
    simp only [MonoidHom.comp_apply,expandLocated,FreeMonoid.lift_eval_of]
    change expandLocated x (specializeLocated p.2 (y p.1)) =
      specializeLocated p.2 (expandLocated x (y p.1))
    cases p.2 <;> simp [specializeLocated,fillLocatedWord_expand]
  exact congrFun (congrArg DFunLike.coe h) w

structure LocatedWordSequence (A : Type*) where
  word : ℕ → LocatedWord A
  nonempty : ∀ n, (word n).toList ≠ []
  ordered : ∀ n, (word n).toList.Pairwise (fun a b => a.1 < b.1)
  separated : ∀ i j, i<j → locatedWordBefore (word i) (word j)

def IsVariableWordSequence {A : Type*} (x : LocatedWordSequence A) : Prop :=
  ∀ n, x.word n ∈ locatedVariables

def IsConstantWordSequence {A : Type*} (x : LocatedWordSequence A) : Prop :=
  ∀ n, x.word n ∈ locatedConstant

def LocatedWordReduction {A : Type*} (L : ℕ → Finset A) (x y : LocatedWordSequence A) : Prop :=
  ∃ z : LocatedWordSequence A, (∀ n, z.word n ∈ locatedTail L n) ∧
    ∀ n, expandLocated x.word (z.word n) = y.word n

end HypersmoothCounterexamples.Comparisons
