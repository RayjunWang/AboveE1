import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Hindman
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Order.Filter.Finite

set_option autoImplicit false

open Set Filter

namespace HypersmoothCounterexamples.Comparisons

abbrev LocatedWord (A : Type*) := FreeMonoid (ℕ × Option A)

def fillLocatedWord {A : Type*} (a : A) : LocatedWord A →* LocatedWord A :=
  FreeMonoid.map fun p => (p.1,some (p.2.getD a))

def locatedTail {A : Type*} (L : ℕ → Finset A) (n : ℕ) : Set (LocatedWord A) :=
  {w | w.toList.Pairwise (fun p q => p.1 < q.1) ∧
    ∀ p ∈ w.toList, n ≤ p.1 ∧ ∀ a, p.2 = some a → a ∈ L p.1}

def locatedVariables {A : Type*} : Set (LocatedWord A) :=
  {w | ∃ p ∈ w.toList, p.2 = none}

def locatedTest {A : Type*} (L : ℕ → Finset A) (n : ℕ)
    (F : Finset A) (T : Finset (Set (LocatedWord A))) : Set (LocatedWord A) :=
  {w | w ∈ locatedTail L n ∧ w ∈ locatedVariables ∧
    ∀ a ∈ F, ∀ b ∈ F, ∀ C ∈ T, (fillLocatedWord a w ∈ C ↔ fillLocatedWord b w ∈ C)}

theorem eventually_available_letters {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (hAll : ∀ a, ∃ n, a ∈ L n) (F : Finset A) : ∃ n, F ⊆ L n := by
  choose n hn using hAll
  exact ⟨F.sup n,fun a ha => hL (Finset.le_sup ha) (hn a)⟩

theorem locatedTest_nonempty {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (hAll : ∀ a, ∃ n, a ∈ L n) (n : ℕ) (F : Finset A) (T : Finset (Set (LocatedWord A))) :
    (locatedTest L n F T).Nonempty := by
  classical
  obtain ⟨m,hm⟩ := eventually_available_letters hL hAll F
  obtain ⟨ι,hι,hLine⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension F (T → Bool)
  let e := Fintype.equivFin ι
  let B := max m n
  let mk (v : ι → Option F) : LocatedWord A :=
    FreeMonoid.ofList (List.ofFn (fun i : Fin (Fintype.card ι) =>
      (B+i.val,(v (e.symm i)).map Subtype.val)))
  let C (v : ι → F) (U : T) : Bool := decide (mk (some ∘ v) ∈ U.val)
  obtain ⟨l,c,hc⟩ := hLine C
  let w := mk l.idxFun
  have hLoc : w ∈ locatedTail L n := by
    constructor
    · change (List.ofFn _).Pairwise _
      rw [List.pairwise_ofFn]
      intro i j hij
      change B+i.val < B+j.val
      exact Nat.add_lt_add_left hij _
    · intro p hp
      change p ∈ List.ofFn _ at hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      constructor
      · have := le_max_right m n
        omega
      · intro a ha
        cases hvi : l.idxFun (e.symm i) with
        | none =>
          simp [hvi] at ha
        | some f =>
          simp only [hvi,Option.map_some,Option.some.injEq] at ha
          subst a
          exact hL (by have := le_max_left m n; omega) (hm f.property)
  have hVar : w ∈ locatedVariables := by
    obtain ⟨i,hi⟩ := l.proper
    let u := e i
    refine ⟨(B+u.val,(l.idxFun (e.symm u)).map Subtype.val),
      List.mem_ofFn.mpr ⟨u,rfl⟩,?_⟩
    simp [u,hi]
  have hFill (a : F) : fillLocatedWord a.val w = mk (some ∘ l a) := by
    apply FreeMonoid.toList.injective
    simp only [fillLocatedWord,FreeMonoid.toList_map,w,mk,FreeMonoid.toList_ofList,
      List.map_ofFn,List.ofFn_inj]
    funext i
    cases hli : l.idxFun (e.symm i) <;> simp [hli]
  refine ⟨w,hLoc,hVar,fun a ha b hb U hU => ?_⟩
  rw [hFill ⟨a,ha⟩,hFill ⟨b,hb⟩]
  have hcol := congrFun ((hc ⟨a,ha⟩).trans (hc ⟨b,hb⟩).symm) ⟨U,hU⟩
  simpa only [C,decide_eq_decide] using hcol

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

theorem ultrafilter_map_mul_of_monoidHom {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (U V : Ultrafilter M) :
    (U*V).map f = U.map f * V.map f := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  simp only [Ultrafilter.coe_map,Filter.eventually_map,Ultrafilter.eventually_mul,map_mul]

theorem locatedTail_mul_large {A : Type*} (L : ℕ → Finset A)
    (U V : Ultrafilter (LocatedWord A))
    (hU : ∀ n, locatedTail L n ∈ U) (hV : ∀ n, locatedTail L n ∈ V) :
    ∀ n, locatedTail L n ∈ U*V := by
  intro n
  change ∀ᶠ w in ((U*V : Ultrafilter _) : Filter _), w ∈ locatedTail L n
  rw [Ultrafilter.eventually_mul]
  filter_upwards [hU n] with x hx
  let m := max n ((x.toList.map Prod.fst).foldr max 0 + 1)
  have hbound {i : ℕ × Option A} (hi : i ∈ x.toList) :
      i.1 ≤ (x.toList.map Prod.fst).foldr max 0 := by
    suffices hh : ∀ j ∈ x.toList.map Prod.fst, j ≤ (x.toList.map Prod.fst).foldr max 0 by
      exact hh _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    generalize x.toList.map Prod.fst = l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_max_left _ _
      · exact (ih j hj).trans (le_max_right _ _)
  filter_upwards [hV m] with y hy
  change _ ∧ _ at hx hy ⊢
  rw [FreeMonoid.toList_mul,List.pairwise_append]
  refine ⟨⟨hx.1,hy.1,fun i hi j hj => ?_⟩,fun p hp => ?_⟩
  · have hi' := hbound hi
    have hJ := (le_max_right n _).trans (hy.2 j hj).1
    omega
  · rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact hx.2 p hp
    · exact ⟨(le_max_left _ _).trans (hy.2 p hp).1,(hy.2 p hp).2⟩

theorem exists_located_substitution_ultrafilters {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n) :
    ∃ V W : Ultrafilter (LocatedWord A), (∀ n, locatedTail L n ∈ V) ∧
      locatedVariables ∈ V ∧ (∀ a, V.map (fillLocatedWord a) = W) ∧ W*W = W := by
  classical
  let Z (n : ℕ × Finset A × Finset (Set (LocatedWord A))) : Set (Ultrafilter (LocatedWord A)) :=
    {U | locatedTest L n.1 n.2.1 n.2.2 ∈ U}
  have hZ i : IsClosed (Z i) := ultrafilter_isClosed_basic _
  have hd : Directed (· ⊇ ·) Z := by
    rintro ⟨i,F,C⟩ ⟨j,G,D⟩
    refine ⟨⟨max i j,F∪G,C∪D⟩,fun U h => ?_,fun U h => ?_⟩
    · apply mem_of_superset h
      intro x hx
      exact ⟨⟨hx.1.1,fun p hp => ⟨(le_max_left _ _).trans (hx.1.2 p hp).1,(hx.1.2 p hp).2⟩⟩,
        hx.2.1,fun a ha b hb S hS => hx.2.2 a (Finset.mem_union_left _ ha) b
          (Finset.mem_union_left _ hb) S (Finset.mem_union_left _ hS)⟩
    · apply mem_of_superset h
      intro x hx
      exact ⟨⟨hx.1.1,fun p hp => ⟨(le_max_right _ _).trans (hx.1.2 p hp).1,(hx.1.2 p hp).2⟩⟩,
        hx.2.1,fun a ha b hb S hS => hx.2.2 a (Finset.mem_union_right _ ha) b
          (Finset.mem_union_right _ hb) S (Finset.mem_union_right _ hS)⟩
  have hz : (⋂ i, Z i).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z hd
      (fun i => let ⟨w,hw⟩ := locatedTest_nonempty hL hAll i.1 i.2.1 i.2.2; ⟨pure w,mem_pure.mpr hw⟩)
      (fun i => (hZ i).isCompact) hZ
  let S : Set (Ultrafilter (LocatedWord A)) :=
    {U | (∀ n, locatedTail L n ∈ U) ∧ locatedVariables ∈ U ∧
      ∀ a b : A, U.map (fillLocatedWord a) = U.map (fillLocatedWord b)}
  have hEq : S = ⋂ i, Z i := by
    ext U
    rw [Set.mem_iInter]
    constructor
    · intro h i
      have hTests : ∀ a b : A, ∀ C : Set (LocatedWord A),
          {w | (fillLocatedWord a w ∈ C ↔ fillLocatedWord b w ∈ C)} ∈ U := by
        intro a b C
        have he : (fillLocatedWord a ⁻¹' C ∈ U) ↔ (fillLocatedWord b ⁻¹' C ∈ U) := by
          change C ∈ U.map (fillLocatedWord a) ↔ C ∈ U.map (fillLocatedWord b)
          rw [h.2.2 a b]
        by_cases hA : fillLocatedWord a ⁻¹' C ∈ U
        · exact mem_of_superset (inter_mem hA (he.mp hA)) (fun w hw => iff_of_true hw.1 hw.2)
        · exact mem_of_superset (inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr hA)
            (Ultrafilter.compl_mem_iff_notMem.mpr (mt he.mpr hA))) (fun w hw => iff_of_false hw.1 hw.2)
      have hF : {w | ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, ∀ C ∈ i.2.2,
          fillLocatedWord a w ∈ C ↔ fillLocatedWord b w ∈ C} ∈ U := by
        apply (Filter.eventually_all_finset i.2.1).mpr
        intro a ha
        apply (Filter.eventually_all_finset i.2.1).mpr
        intro b hb
        apply (Filter.eventually_all_finset i.2.2).mpr
        intro C hC
        exact hTests a b C
      exact inter_mem (h.1 i.1) (inter_mem h.2.1 hF)
    · intro h
      refine ⟨fun n => mem_of_superset (h ⟨n,∅,∅⟩) (fun _ hx => hx.1),
        mem_of_superset (h ⟨0,∅,∅⟩) (fun _ hx => hx.2.1),fun a b => ?_⟩
      apply Ultrafilter.coe_inj.mp
      ext C
      change fillLocatedWord a ⁻¹' C ∈ U ↔ fillLocatedWord b ⁻¹' C ∈ U
      have he := h ⟨0,{a,b},{C}⟩
      constructor
      · intro hA
        exact mem_of_superset (inter_mem he hA) (fun w hw =>
          (hw.1.2.2 a (by simp) b (by simp) C (by simp)).mp hw.2)
      · intro hB
        exact mem_of_superset (inter_mem he hB) (fun w hw =>
          (hw.1.2.2 a (by simp) b (by simp) C (by simp)).mpr hw.2)
  have hC : IsClosed S := hEq ▸ isClosed_iInter hZ
  have hMul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S := by
    intro x hx y hy
    refine ⟨locatedTail_mul_large L x y hx.1 hy.1,?_,fun a b => ?_⟩
    · change ∀ᶠ w in (x*y).toFilter, w ∈ locatedVariables (A := A)
      rw [Ultrafilter.eventually_mul]
      filter_upwards [hx.2.1] with p hp
      exact Filter.Eventually.of_forall fun q => by
        obtain ⟨i,hi,hv⟩ := hp
        exact ⟨i,by simpa [FreeMonoid.toList_mul] using (List.mem_append_left q.toList hi),hv⟩
    · rw [ultrafilter_map_mul_of_monoidHom,ultrafilter_map_mul_of_monoidHom,hx.2.2 a b,hy.2.2 a b]
  obtain ⟨V,hV,hVV⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left S (hEq.symm ▸ hz) hC.isCompact hMul
  let a₀ : A := Classical.choice inferInstance
  let W := V.map (fillLocatedWord a₀)
  refine ⟨V,W,hV.1,hV.2.1,fun a => hV.2.2 a a₀,?_⟩
  rw [← ultrafilter_map_mul_of_monoidHom,hVV]

end HypersmoothCounterexamples.Comparisons
