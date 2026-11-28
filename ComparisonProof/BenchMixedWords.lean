import ComparisonProof.BenchMixedBadColors

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def MixedInterior {A : Type u} (x : FreeArray 2 A) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j = mixedRadius x ∧ mixedDefect x.val (mixedSite i j)

theorem measurableSet_mixedInterior {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedInterior x} := by
  have he : {x : FreeArray 2 A | MixedInterior x} =
    ⋃ (i : ℕ), ⋃ (j : ℕ), ⋃ (_ : 0 < i), ⋃ (_ : 0 < j),
      {x | i+j = mixedRadius x} ∩ Subtype.val ⁻¹' {x | mixedDefect x (mixedSite i j)} := by
    ext x
    simp only [MixedInterior,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    exact ⟨fun ⟨i,j,hi,hj,hr,hd⟩ => ⟨i,j,hi,hj,hr,hd⟩,
      fun ⟨i,j,hi,hj,hr,hd⟩ => ⟨i,j,hi,hj,hr,hd⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (measurableSet_eq_fun measurable_const measurable_mixedRadius).inter
      ((measurableSet_mixedDefect (mixedSite i j)).preimage measurable_subtype_coe)

theorem mixedArrow_site {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y) (i j : ℕ) :
    x.val (mixedSite (i+1) j) = y.val (mixedSite i (j+1)) := by
  have hh := congrFun (congrArg Subtype.val h) (mixedSite i j)
  change x.val (mixedSite i j + mixedSite 1 0) = y.val (mixedSite i j + mixedSite 0 1) at hh
  simpa only [mixedSite_add,add_zero] using hh

theorem mixedArrow_defect {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y) (i j : ℕ) :
    mixedDefect x.val (mixedSite (i+1) j) ↔ mixedDefect y.val (mixedSite i (j+1)) := by
  unfold mixedDefect
  change x.val (mixedSite (i+1) j+mixedSite 1 0) ≠ x.val (mixedSite (i+1) j+mixedSite 0 1) ↔
    y.val (mixedSite i (j+1)+mixedSite 1 0) ≠ y.val (mixedSite i (j+1)+mixedSite 0 1)
  simp only [mixedSite_add,add_zero]
  rw [mixedArrow_site h (i+1) j,mixedArrow_site h i (j+1)]

theorem mixedInterior_radius_eq {A : Type u} {x y : FreeArray 2 A}
    (hx : MixedInterior x) (hy : MixedInterior y) (h : MixedArrow x y) :
    mixedRadius x = mixedRadius y := by
  obtain ⟨i,j,hi,hj,hr,hd⟩ := hx
  obtain ⟨p,q,hp,hq,hs,hD⟩ := hy
  obtain ⟨i',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨q',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h₁ := mixedRadius_le ((mixedArrow_defect h i' j).mp hd)
  have h₂ := mixedRadius_le ((mixedArrow_defect h p q').mpr hD)
  simp only [mixedSite_zero_coord,mixedSite_one_coord] at h₁ h₂
  omega

private theorem exists_firstMixedIndex {A : Type u} (x : FreeArray 2 A) :
    ∃ i : ℕ, i ≤ mixedRadius x ∧ mixedDefect x.val (mixedSite i (mixedRadius x-i)) := by
  obtain ⟨p,hp,hd⟩ := mixedRadius_spec x
  refine ⟨p 0,by omega,?_⟩
  rwa [show mixedRadius x-p 0 = p 1 by omega,mixedSite_reconstruct]

noncomputable def firstMixedIndex {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact Nat.find (exists_firstMixedIndex x)

theorem firstMixedIndex_spec {A : Type u} (x : FreeArray 2 A) :
    firstMixedIndex x ≤ mixedRadius x ∧
      mixedDefect x.val (mixedSite (firstMixedIndex x) (mixedRadius x-firstMixedIndex x)) := by
  classical
  exact Nat.find_spec (exists_firstMixedIndex x)

theorem firstMixedIndex_le {A : Type u} {x : FreeArray 2 A} {i : ℕ}
    (hi : i ≤ mixedRadius x) (hd : mixedDefect x.val (mixedSite i (mixedRadius x-i))) :
    firstMixedIndex x ≤ i := by
  classical
  exact Nat.find_min' (exists_firstMixedIndex x) ⟨hi,hd⟩

theorem measurable_firstMixedIndex {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (firstMixedIndex : FreeArray 2 A → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : FreeArray 2 A) => n)
    (fun _ => measurable_const) ?_ exists_firstMixedIndex
  intro n
  have he : {x : FreeArray 2 A | n ≤ mixedRadius x ∧
      mixedDefect x.val (mixedSite n (mixedRadius x-n))} =
      ⋃ (k : ℕ) (_ : n ≤ k), {x | mixedRadius x = k} ∩
        Subtype.val ⁻¹' {x | mixedDefect x (mixedSite n (k-n))} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    constructor
    · exact fun ⟨h,hd⟩ => ⟨_,h,rfl,hd⟩
    · rintro ⟨k,h,rfl,hd⟩
      exact ⟨h,hd⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (measurableSet_eq_fun measurable_mixedRadius measurable_const).inter
      ((measurableSet_mixedDefect _).preimage measurable_subtype_coe)

noncomputable def mixedFirstLetter {A : Type u} (x : FreeArray 2 A) : A :=
  x.val (mixedSite 0 (mixedRadius x+1))

theorem measurable_mixedFirstLetter {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedFirstLetter : FreeArray 2 A → A) := by
  have hf : Measurable (fun p : ℕ × FreeArray 2 A => p.2.val (mixedSite 0 (p.1+1))) :=
    measurable_from_prod_countable_right (fun n =>
      (measurable_pi_apply (mixedSite 0 (n+1)) : Measurable
        (fun x : MixedArray A => x (mixedSite 0 (n+1)))).comp measurable_subtype_coe)
  exact hf.comp (measurable_mixedRadius.prodMk measurable_id)

theorem mixedWordColor_proper {A : Type u} {x y : FreeArray 2 A}
    (hr : mixedRadius x = mixedRadius y) (h : MixedArrow x y) :
    (mixedFirstLetter x, firstMixedIndex x % 2) ≠
      (mixedFirstLetter y, firstMixedIndex y % 2) := by
  let r := mixedRadius x
  let i := firstMixedIndex x
  let j := firstMixedIndex y
  have hi : i ≤ r := (firstMixedIndex_spec x).1
  have hj : j ≤ r := by
    change j ≤ mixedRadius x
    rw [hr]
    exact (firstMixedIndex_spec y).1
  have hxD : mixedDefect x.val (mixedSite i (r-i)) := (firstMixedIndex_spec x).2
  have hyD : mixedDefect y.val (mixedSite j (r-j)) := by
    change mixedDefect y.val (mixedSite j (mixedRadius x-j))
    rw [hr]
    exact (firstMixedIndex_spec y).2
  intro he
  by_cases hzero : i = 0
  · rw [hzero, Nat.sub_zero] at hxD
    unfold mixedDefect at hxD
    change x.val (mixedSite 0 r+mixedSite 1 0) ≠ x.val (mixedSite 0 r+mixedSite 0 1) at hxD
    simp only [mixedSite_add,zero_add,add_zero] at hxD
    have hf := congrArg Prod.fst he
    change x.val (mixedSite 0 (r+1)) = y.val (mixedSite 0 (mixedRadius y+1)) at hf
    rw [← hr, ← mixedArrow_site h 0 r] at hf
    exact hxD hf.symm
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    rw [Nat.succ_eq_add_one] at hk
    have hxD' : mixedDefect x.val (mixedSite (k+1) (r-i)) := by rwa [← hk]
    have hyD' := (mixedArrow_defect h k (r-i)).mp hxD'
    have hyD'' : mixedDefect y.val (mixedSite k (mixedRadius y-k)) := by
      rw [← hr]
      change mixedDefect y.val (mixedSite k (r-k))
      rwa [show r-k = r-i+1 by omega]
    have hmin : j ≤ k := firstMixedIndex_le (by rw [← hr]; change k ≤ r; omega) hyD''
    have hyD₁ : mixedDefect y.val (mixedSite j ((r-j-1)+1)) := by
      rw [show r-j-1+1 = r-j by omega]
      exact hyD
    have hxD₁ := (mixedArrow_defect h j (r-j-1)).mpr hyD₁
    have hxD₂ : mixedDefect x.val (mixedSite (j+1) (mixedRadius x-(j+1))) := by
      change mixedDefect x.val (mixedSite (j+1) (r-(j+1)))
      rwa [show r-(j+1)=r-j-1 by omega]
    have hmax : i ≤ j+1 := firstMixedIndex_le (by change j+1 ≤ r; omega) hxD₂
    have hf := congrArg Prod.snd he
    change i%2 = j%2 at hf
    omega

end HypersmoothCounterexamples.Comparisons
