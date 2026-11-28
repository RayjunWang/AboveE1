import ComparisonProof.ParametricWordSupport

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem expandLocated_saturates {A : Type*} (x : LocatedWordSequence A) {u : LocatedWord A}
    {p q : ℕ × Option A} (hp : p ∈ u.toList) (hq : q ∈ (x.word p.1).toList) :
    ∃ r ∈ (expandLocated x.word u).toList, r.1=q.1 := by
  have he : q.1 ∈ (specializeLocated p.2 (x.word p.1)).toList.map Prod.fst := by
    rw [specializeLocated_positions]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  obtain ⟨r,hr,hrq⟩ := List.mem_map.mp he
  refine ⟨r,?_,hrq⟩
  rw [expandLocated_toList,List.mem_flatMap]
  exact ⟨p,hp,hr⟩

theorem expandLocated_before_inv {A : Type*} (x : LocatedWordSequence A) {u v : LocatedWord A}
    (h : locatedWordBefore (expandLocated x.word u) (expandLocated x.word v)) :
    locatedWordBefore u v := by
  intro p hp q hq
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (x.nonempty p.1)
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact hlt
  · have hA : a ∈ (x.word q.1).toList := heq ▸ ha
    obtain ⟨r,hr,hrA⟩ := expandLocated_saturates x hp ha
    obtain ⟨s,hs,hsA⟩ := expandLocated_saturates x hq hA
    have hlt := h r hr s hs
    omega
  · obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (x.nonempty q.1)
    obtain ⟨r,hr,hrA⟩ := expandLocated_saturates x hp ha
    obtain ⟨s,hs,hsB⟩ := expandLocated_saturates x hq hb
    have hlt := h r hr s hs
    have hgt' := x.separated _ _ hgt b hb a ha
    omega

theorem wordSequence_of_pointwise_reductions {A : Type*} {L : ℕ → Finset A}
    {x y : LocatedWordSequence A}
    (h : ∀ n, ∃ w, w ∈ locatedTail L n ∧ w.toList ≠ [] ∧ expandLocated x.word w = y.word n) :
    LocatedWordReduction L x y := by
  classical
  choose w hw hn he using h
  let z : LocatedWordSequence A :=
    ⟨w,hn,fun n => (hw n).1,fun i j hij => by
      apply expandLocated_before_inv x
      simpa only [he] using y.separated i j hij⟩
  exact ⟨z,hw,he⟩

theorem wordSequence_prefix_stable {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) {a b n : ℕ}
    (hab : a≤b) (hn : n<a) : (X b).word n=(X a).word n := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => exact (hStay b n (hn.trans_le hb)).trans ih

def wordFusionLimit {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) :
    LocatedWordSequence A where
  word n := (X (n+1)).word n
  nonempty n := (X (n+1)).nonempty n
  ordered n := (X (n+1)).ordered n
  separated i j hij := by
    have hi : (X (j+1)).word i = (X (i+1)).word i :=
      wordSequence_prefix_stable X hStay (Nat.succ_le_succ hij.le) (Nat.lt_succ_self i)
    simpa only [hi] using (X (j+1)).separated i j hij

theorem wordFusionLimit_preserves {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) (i n : ℕ) (hn : n < i) :
    (wordFusionLimit X hStay).word n = (X i).word n :=
  (wordSequence_prefix_stable X hStay (Nat.succ_le_of_lt hn) (Nat.lt_succ_self n)).symm

theorem wordFusionLimit_reduces {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (X : ℕ → LocatedWordSequence A)
    (hStep : ∀ i, LocatedWordReduction L (X i) (X (i+1)))
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) (i : ℕ) :
    LocatedWordReduction L (X i) (wordFusionLimit X hStay) := by
  have hChain (j : ℕ) (hij : i≤j) : LocatedWordReduction L (X i) (X j) := by
    induction j, hij using Nat.le_induction with
    | base => exact LocatedWordReduction.refl L (X i)
    | succ j _ ih => exact LocatedWordReduction.trans hL ih (hStep j)
  apply wordSequence_of_pointwise_reductions
  intro n
  let j := max i (n+1)
  have he : (X j).word n = (wordFusionLimit X hStay).word n :=
    wordSequence_prefix_stable X hStay (le_max_right _ _) (Nat.lt_succ_self n)
  obtain ⟨z,hz,hz'⟩ := hChain j (le_max_left _ _)
  exact ⟨z.word n,hz n,z.nonempty n,(hz' n).trans he⟩

theorem wordFusionLimit_variable {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n)
    (hX : ∀ i, IsVariableWordSequence (X i)) :
    IsVariableWordSequence (wordFusionLimit X hStay) :=
  fun n => hX (n+1) n

end HypersmoothCounterexamples.Comparisons
