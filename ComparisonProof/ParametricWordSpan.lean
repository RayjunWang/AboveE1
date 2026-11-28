import ComparisonProof.ParametricWordUltrafilters
import Mathlib.Tactic

set_option autoImplicit false

open Set Filter

namespace HypersmoothCounterexamples.Comparisons

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

def wordSupportBound {A : Type*} (w : LocatedWord A) : ℕ :=
  (w.toList.map Prod.fst).foldr max 0+1

theorem lt_wordSupportBound {A : Type*} {w : LocatedWord A}
    {p : ℕ × Option A} (h : p ∈ w.toList) : p.1 < wordSupportBound w := by
  have hh : ∀ l : List ℕ, ∀ j ∈ l, j ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_max_left _ _
      · exact (ih j hj).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le <| hh _ _ (List.mem_map.mpr ⟨p,h,rfl⟩)

def locatedFiniteSpan {A : Type*} (L : ℕ → Finset A) (x : ℕ → LocatedWord A) (n : ℕ) :
    Set (LocatedWord A) :=
  {w | ∃ s : List (ℕ × A), s ≠ [] ∧ s.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ p ∈ s, n ≤ p.1 ∧ p.2 ∈ L p.1) ∧
    w = (s.map fun p => fillLocatedWord p.2 (x p.1)).prod}

theorem exists_located_homogeneous_span {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n)
    (q : LocatedWord A → Bool) (lower : ℕ) :
    ∃ (x : ℕ → LocatedWord A) (b : Bool),
      (∀ n, x n ∈ locatedTail L (lower+n) ∧ x n ∈ locatedVariables) ∧
      (∀ i j, i<j → ∀ a ∈ (x i).toList, ∀ b ∈ (x j).toList, a.1 < b.1) ∧
      ∀ w ∈ locatedFiniteSpan L x 0, q w = b := by
  classical
  obtain ⟨V,W,hVt,hVv,hMaps,hWW⟩ := exists_located_substitution_ultrafilters L hL hAll
  let good (b : Bool) : Set (LocatedWord A) := {w | q w=b}
  have hB : ∃ b : Bool, good b ∈ W := by
    by_cases h : good false ∈ W
    · exact ⟨false,h⟩
    · refine ⟨true,mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr h) ?_⟩
      intro w hw
      change ¬ q w = false at hw
      cases hq : q w <;> simp_all [good]
  obtain ⟨b,hB⟩ := hB
  let GoodState := ℕ × {C : Set (LocatedWord A) // C ∈ W}
  have pick (n : ℕ) (s : GoodState) :
      ∃ x : LocatedWord A, x ∈ locatedTail L (max (lower+n) s.1) ∧ x ∈ locatedVariables ∧
      ∀ a ∈ L n, (fillLocatedWord a x ∈ s.2.val ∧
        {t | fillLocatedWord a x*t ∈ s.2.val} ∈ W) := by
    let D := {u : LocatedWord A | u∈s.2.val ∧ {t | u*t∈s.2.val}∈W}
    have hTail : {u | {t | u*t∈s.2.val}∈W} ∈ W := by
      exact (congrArg (fun U : Ultrafilter (LocatedWord A) => s.2.val ∈ U) hWW).mpr s.2.property
    have hD : D∈W := inter_mem s.2.property hTail
    have hAll : {x | ∀ a ∈ L n, fillLocatedWord a x∈D} ∈ V := by
      apply (Filter.eventually_all_finset (L n)).mpr
      intro a _
      change D ∈ V.map (fillLocatedWord a)
      rwa [hMaps]
    exact Ultrafilter.nonempty_of_mem (inter_mem (hVt _) (inter_mem hVv hAll))
  let elm (n : ℕ) (s : GoodState) := (pick n s).choose
  have hElm (n : ℕ) (s : GoodState) := (pick n s).choose_spec
  let step (n : ℕ) (s : GoodState) : GoodState := ⟨
    max s.1 (wordSupportBound (elm n s)),
    ⟨s.2.val ∩ {t | ∀ a ∈ L n, fillLocatedWord a (elm n s)*t ∈ s.2.val}, by
      apply inter_mem s.2.property
      apply (Filter.eventually_all_finset (L n)).mpr
      exact fun a ha => (hElm n s).2.2 a ha |>.2⟩⟩
  let S : ℕ → GoodState := Nat.rec (lower,⟨good b,hB⟩) step
  let x (n : ℕ) := elm n (S n)
  let P (n : ℕ) : Set (LocatedWord A) := (S n).2.val
  have hMono : Monotone (fun n => (S n).1) := monotone_nat_of_le_succ fun _ => le_max_left _ _
  have hP : Antitone P := antitone_nat_of_succ_le fun _ => inter_subset_left
  have hStep (n : ℕ) {t : LocatedWord A} (ht : t ∈ P (n+1)) (a : A) (ha : a∈L n) :
      fillLocatedWord a (x n)*t ∈ P n := ht.2 a ha
  have hX (n : ℕ) (a : A) (ha : a∈L n) : fillLocatedWord a (x n) ∈ P n :=
    (hElm n (S n)).2.2 a ha |>.1
  refine ⟨x,b,fun n => ?_,fun i j hij a ha d hd => ?_,?_⟩
  · obtain ⟨ht,hv,_⟩ := hElm n (S n)
    exact ⟨⟨ht.1,fun p hp => ⟨(le_max_left _ _).trans (ht.2 p hp).1,(ht.2 p hp).2⟩⟩,hv⟩
  · have hNext : wordSupportBound (x i) ≤ (S (i+1)).1 := le_max_right _ _
    have hJ := (le_max_right (lower+j) (S j).1).trans ((hElm j (S j)).1.2 d hd).1
    exact (lt_wordSupportBound ha).trans_le (hNext.trans ((hMono (Nat.succ_le_of_lt hij)).trans hJ))
  · intro w hw
    obtain ⟨s,hs,hOrder,hAllow,rfl⟩ := hw
    have claim (s : List (ℕ × A)) (hs : s≠[]) (hOrder : s.Pairwise (fun p q => p.1<q.1))
        (n : ℕ) (hAllow : ∀ p ∈ s, n ≤ p.1 ∧ p.2∈L p.1) :
        (s.map fun p => fillLocatedWord p.2 (x p.1)).prod ∈ P n := by
      induction s generalizing n with
      | nil => exact (hs rfl).elim
      | cons p s ih =>
        have hAt := hAllow p List.mem_cons_self
        apply hP hAt.1
        by_cases hs' : s=[]
        · subst s
          simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
          exact hX p.1 p.2 hAt.2
        · rw [List.map_cons,List.prod_cons]
          have hTail (q : ℕ × A) (hq : q ∈ s) : p.1+1 ≤ q.1 ∧ q.2 ∈ L q.1 :=
            ⟨Nat.succ_le_of_lt ((List.pairwise_cons.mp hOrder).1 q hq),
              (hAllow q (List.mem_cons_of_mem _ hq)).2⟩
          exact hStep p.1 (ih hs' (List.pairwise_cons.mp hOrder).2 (p.1+1) hTail) p.2 hAt.2
    exact claim s hs hOrder 0 hAllow

end HypersmoothCounterexamples.Comparisons
