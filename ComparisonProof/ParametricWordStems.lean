import ComparisonProof.ParametricWordFusion

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def WordStemTemplates {A : Type*} (L : ℕ → Finset A) (d : ℕ) (raw : List (LocatedWord A)) : Prop :=
  raw.Pairwise locatedWordBefore ∧
    ∀ w ∈ raw, w.toList ≠ [] ∧ w ∈ locatedConstant ∧ w ∈ locatedTail L 0 ∧
      ∀ p ∈ w.toList, p.1 < d

def wordStems {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A) (d : ℕ) :
    Set (List (LocatedWord A)) :=
  (List.map (expandLocated x.word)) '' {raw | WordStemTemplates L d raw}

theorem finite_lists_of_finite {A : Type*} {S : Set A} (hS : S.Finite) (d : ℕ) :
    {l : List A | l.length≤d ∧ ∀ x ∈ l, x∈S}.Finite := by
  classical
  letI : Finite S := hS.to_subtype
  let c (p : Σ i : Fin (d+1), Fin i.val → S) := List.ofFn p.2
  have hFinite : {l : List S | l.length ≤ d}.Finite := (finite_range c).subset <| by
    intro l hl
    exact ⟨⟨⟨l.length,Nat.lt_succ_of_le hl⟩,l.get⟩,List.ofFn_get l⟩
  refine (hFinite.image (List.map Subtype.val)).subset ?_
  intro l hl
  have read (p : List A) (hp : ∀ a∈p, a∈S) :
      ∃ r : List S, r.length=p.length ∧ r.map Subtype.val = p := by
    induction p with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons a p ih =>
      obtain ⟨r,hr,he⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
      exact ⟨⟨a,hp a List.mem_cons_self⟩ :: r,by simp [hr],by simp [he]⟩
  obtain ⟨r,hr,he⟩ := read l hl.2
  exact ⟨r,hr.trans_le hl.1,he⟩

theorem list_length_le_of_bounded_indices {A : Type*} {l : List A} (g : A → ℕ)
    (h : l.Pairwise (fun p q => g p < g q)) {d : ℕ} (hb : ∀ a ∈ l, g a<d) :
    l.length≤d := by
  have hPair : (l.map g).Pairwise (·<·) := List.pairwise_map.mpr h
  have hNo : (l.map g).Nodup := hPair.imp (fun h => ne_of_lt h)
  have hsub : (l.map g).toFinset ⊆ Finset.range d := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_range.mpr (hb p hp)
  have hCard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hNo,List.length_map,Finset.card_range] at hCard
  exact hCard

def locatedHeadIndex {A : Type*} (w : LocatedWord A) : ℕ :=
  ((w.toList.head?).map Prod.fst).getD 0

theorem locatedHeadIndex_some {A : Type*} (w : LocatedWord A) (hw : w.toList ≠ []) :
    ∃ p ∈ w.toList, p.1 = locatedHeadIndex w := by
  cases he : w.toList with
  | nil => exact (hw he).elim
  | cons p l => exact ⟨p,List.mem_cons_self,by simp [locatedHeadIndex,he]⟩

theorem finite_wordStemTemplates {A : Type*} (L : ℕ → Finset A) (d : ℕ) :
    {raw | WordStemTemplates L d raw}.Finite := by
  classical
  let letters := (Finset.range d).biUnion fun i => (L i).image some
  let S : Finset (ℕ × Option A) := (Finset.range d).product letters
  let F : Set (LocatedWord A) :=
    FreeMonoid.ofList '' {l : List (ℕ × Option A) | l.length≤d ∧ ∀ p∈l, p∈(S:Set _)}
  have hF : F.Finite := (finite_lists_of_finite S.finite_toSet d).image _
  apply (finite_lists_of_finite hF d).subset
  intro raw hraw
  have hHead (w : LocatedWord A) (hw : w∈raw) :
      ∃ p ∈ w.toList, p.1 = locatedHeadIndex w :=
    locatedHeadIndex_some w (hraw.2 w hw).1
  refine ⟨?_,fun w hw => ?_⟩
  · apply list_length_le_of_bounded_indices locatedHeadIndex
    · replace hRaw := List.pairwise_iff_getElem.mp hraw.1
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      obtain ⟨p,hp,he⟩ := hHead raw[i] (List.getElem_mem hi)
      obtain ⟨q,hq,he'⟩ := hHead raw[j] (List.getElem_mem hj)
      rw [← he,← he']
      exact hRaw i j hi hj hij p hp q hq
    · intro w hw
      obtain ⟨p,hp,he⟩ := hHead w hw
      exact he ▸ (hraw.2 w hw).2.2.2 p hp
  · refine ⟨w.toList,⟨list_length_le_of_bounded_indices Prod.fst (hraw.2 w hw).2.2.1.1
      (hraw.2 w hw).2.2.2,fun p hp => ?_⟩,FreeMonoid.ofList_toList w⟩
    have hpt : p.1 < d := (hraw.2 w hw).2.2.2 p hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr hpt,Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_range.mpr hpt,?_⟩⟩
    cases ho : p.2 with
    | none => exact ((hraw.2 w hw).2.1 p hp ho).elim
    | some a => exact Finset.mem_image.mpr ⟨a,((hraw.2 w hw).2.2.1.2 p hp).2 a ho,rfl⟩

theorem finite_wordStems {A : Type*} (L : ℕ → Finset A)
    (x : LocatedWordSequence A) (d : ℕ) : (wordStems L x d).Finite :=
  (finite_wordStemTemplates L d).image _

theorem expandLocated_eq_of_below {A : Type*} (x y : LocatedWordSequence A) {d : ℕ}
    (hEq : ∀ n<d, x.word n = y.word n) (w : LocatedWord A)
    (hw : ∀ p ∈ w.toList, p.1<d) : expandLocated x.word w = expandLocated y.word w := by
  apply FreeMonoid.toList.injective
  rw [expandLocated_toList,expandLocated_toList]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [hEq p.1 (hw p hp)]

theorem wordStems_eq_of_prefix {A : Type*} (L : ℕ → Finset A)
    (x y : LocatedWordSequence A) {d : ℕ}
    (hEq : ∀ n<d, x.word n = y.word n) : wordStems L x d = wordStems L y d := by
  have hc (raw : List (LocatedWord A)) (hraw : WordStemTemplates L d raw) :
      raw.map (expandLocated x.word) = raw.map (expandLocated y.word) := by
    apply List.map_congr_left
    exact fun w hw => expandLocated_eq_of_below x y hEq w (hraw.2 w hw).2.2.2
  ext stem
  constructor
  · rintro ⟨raw,hraw,rfl⟩
    exact ⟨raw,hraw,(hc raw hraw).symm⟩
  · rintro ⟨raw,hraw,rfl⟩
    exact ⟨raw,hraw,hc raw hraw⟩

end HypersmoothCounterexamples.Comparisons
