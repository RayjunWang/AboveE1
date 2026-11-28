import ComparisonProof.BenchMixedWide

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Function

universe u

def mixedSite (i j : ℕ) : Quadrant 2 := ![i,j]

@[simp] theorem mixedSite_zero_coord (i j : ℕ) : mixedSite i j 0 = i := rfl
@[simp] theorem mixedSite_one_coord (i j : ℕ) : mixedSite i j 1 = j := rfl

theorem mixedSite_add (i j k l : ℕ) : mixedSite i j + mixedSite k l = mixedSite (i+k) (j+l) := by
  funext v
  fin_cases v <;> rfl

theorem mixedSite_reconstruct (p : Quadrant 2) : mixedSite (p 0) (p 1) = p := by
  funext i
  fin_cases i <;> rfl

def mixedCrop {A : Type u} (p : Quadrant 2) (x : FreeArray 2 A) : FreeArray 2 A :=
  ⟨forward p x.val, fun a b h => by
    have hh : forward (a+p) x.val = forward (b+p) x.val :=
      (quadrantForward_add a p x.val).symm.trans (h.trans (quadrantForward_add b p x.val))
    exact add_right_cancel (x.property hh)⟩

theorem measurable_mixedCrop {A : Type u} [MeasurableSpace A] (p : Quadrant 2) :
    Measurable (mixedCrop p : FreeArray 2 A → FreeArray 2 A) :=
  ((measurable_quadrantForward p).comp measurable_subtype_coe).subtype_mk

theorem mixedCrop_add {A : Type u} (a b : Quadrant 2) (x : FreeArray 2 A) :
    mixedCrop a (mixedCrop b x) = mixedCrop (a+b) x :=
  Subtype.ext (quadrantForward_add a b x.val)

@[simp] theorem mixedCrop_zero {A : Type u} (x : FreeArray 2 A) : mixedCrop 0 x = x :=
  Subtype.ext (quadrantForward_zero x.val)

theorem mixedDefect_crop {A : Type u} (x : FreeArray 2 A) (p q : Quadrant 2) :
    mixedDefect (mixedCrop p x).val q ↔ mixedDefect x.val (p+q) := by
  unfold mixedDefect
  change (x.val (q+mixedEast+p) ≠ x.val (q+mixedNorth+p)) ↔
    (x.val (p+q+mixedEast) ≠ x.val (p+q+mixedNorth))
  rw [show q+mixedEast+p = p+q+mixedEast by abel,
    show q+mixedNorth+p = p+q+mixedNorth by abel]

private theorem exists_mixedDefect {A : Type u} (x : FreeArray 2 A) :
    ∃ n : ℕ, ∃ p : Quadrant 2, p 0 + p 1 = n ∧ mixedDefect x.val p := by
  by_contra! h
  have he : forward mixedEast x.val = forward mixedNorth x.val := by
    funext p
    exact not_ne_iff.mp (fun hp => h (p 0+p 1) p rfl hp)
  have ha := congrFun (x.property he) (0 : Fin 2)
  change 1 = 0 at ha
  omega

noncomputable def mixedRadius {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact Nat.find (exists_mixedDefect x)

theorem mixedRadius_spec {A : Type u} (x : FreeArray 2 A) :
    ∃ p : Quadrant 2, p 0+p 1 = mixedRadius x ∧ mixedDefect x.val p := by
  classical
  exact Nat.find_spec (exists_mixedDefect x)

theorem mixedRadius_le {A : Type u} {x : FreeArray 2 A} {p : Quadrant 2}
    (h : mixedDefect x.val p) : mixedRadius x ≤ p 0+p 1 := by
  classical
  exact Nat.find_min' (exists_mixedDefect x) ⟨p,rfl,h⟩

theorem measurable_mixedRadius {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedRadius : FreeArray 2 A → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : FreeArray 2 A) => n)
    (fun _ => measurable_const) ?_ exists_mixedDefect
  intro n
  rw [show {x : FreeArray 2 A | ∃ p : Quadrant 2, p 0+p 1=n ∧ mixedDefect x.val p} =
    ⋃ (p : Quadrant 2) (_ : p 0+p 1=n), Subtype.val ⁻¹' {x | mixedDefect x p} by
      ext x; simp]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    (measurableSet_mixedDefect p).preimage measurable_subtype_coe

theorem mixedRadius_le_crop {A : Type u} (x : FreeArray 2 A) (p : Quadrant 2) :
    mixedRadius x ≤ mixedRadius (mixedCrop p x) + p 0 + p 1 := by
  obtain ⟨q,hq,hD⟩ := mixedRadius_spec (mixedCrop p x)
  have h := mixedRadius_le ((mixedDefect_crop x p q).mp hD)
  change mixedRadius x ≤ (p 0 + q 0) + (p 1 + q 1) at h
  omega

theorem mixedRadius_diag_escapes {A : Type u} (x : FreeArray 2 A)
    (h : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < mixedRadius (mixedCrop (mixedSite k k) x)) :
    MixedWide x.val := by
  intro M
  obtain ⟨K,hK⟩ := h M
  refine ⟨K,fun p hp₀ hp₁ hg₀ hg₁ hDef => ?_⟩
  let k := min (p 0) (p 1)
  let q := mixedSite (p 0-k) (p 1-k)
  have hk : K ≤ k := le_min hp₀ hp₁
  have hP : mixedSite k k + q = p := by
    unfold q
    rw [mixedSite_add,Nat.add_sub_of_le (min_le_left _ _),
      Nat.add_sub_of_le (min_le_right _ _),mixedSite_reconstruct]
  have he := hK k hk
  have hr := mixedRadius_le ((mixedDefect_crop x (mixedSite k k) q).mpr (hP ▸ hDef))
  change mixedRadius (mixedCrop (mixedSite k k) x) ≤ (p 0-k)+(p 1-k) at hr
  dsimp only [k] at he hr
  omega

def MixedLeft {A : Type u} (x : FreeArray 2 A) : Prop :=
  2 ≤ mixedRadius x ∧ ∀ p, p 0+p 1 = mixedRadius x → mixedDefect x.val p → p 0 = 0

theorem measurableSet_mixedLeft {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedLeft x} := by
  have h : {x : FreeArray 2 A | MixedLeft x} =
    {x | 2 ≤ mixedRadius x} ∩ ⋂ (p : Quadrant 2) (_ : p 0 ≠ 0),
      ({x | p 0+p 1 = mixedRadius x} ∩ Subtype.val ⁻¹' {x | mixedDefect x p})ᶜ := by
    ext x
    simp only [MixedLeft,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_compl_iff,mem_preimage]
    exact and_congr_right fun _ => ⟨fun hx p hp hh => hp (hx p hh.1 hh.2),
      fun hx p hr hd => not_not.mp fun hp => hx p hp ⟨hr,hd⟩⟩
  rw [h]
  refine (measurableSet_le measurable_const measurable_mixedRadius).inter ?_
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    ((measurableSet_eq_fun measurable_const measurable_mixedRadius).inter
      ((measurableSet_mixedDefect p).preimage measurable_subtype_coe)).compl

theorem mixedLeft_boundary {A : Type u} {x : FreeArray 2 A} (h : MixedLeft x) :
    mixedDefect x.val (mixedSite 0 (mixedRadius x)) := by
  obtain ⟨p,hr,hd⟩ := mixedRadius_spec x
  have hp₀ := h.2 p hr hd
  have hp₁ : p 1 = mixedRadius x := by omega
  simpa only [← hp₀,← hp₁,mixedSite_reconstruct] using hd

theorem mixedLeft_crop_north {A : Type u} {x : FreeArray 2 A} (h : MixedLeft x)
    {k : ℕ} (hk : k ≤ mixedRadius x) :
    mixedRadius (mixedCrop (mixedSite 0 k) x) = mixedRadius x-k ∧
    (MixedLeft (mixedCrop (mixedSite 0 k) x) ↔ k+2 ≤ mixedRadius x) := by
  let y := mixedCrop (mixedSite 0 k) x
  let q := mixedSite 0 (mixedRadius x-k)
  have hq : mixedDefect y.val q := (mixedDefect_crop x _ q).mpr (by
    rw [show mixedSite 0 k+q = mixedSite 0 (mixedRadius x) by
      unfold q; rw [mixedSite_add,zero_add,Nat.add_sub_of_le hk]]
    exact mixedLeft_boundary h)
  have hl := mixedRadius_le_crop x (mixedSite 0 k)
  have hu := mixedRadius_le hq
  change mixedRadius x ≤ mixedRadius y+0+k at hl
  change mixedRadius y ≤ 0+(mixedRadius x-k) at hu
  have he : mixedRadius y = mixedRadius x-k := by omega
  change mixedRadius y = mixedRadius x-k ∧ (MixedLeft y ↔ k+2 ≤ mixedRadius x)
  refine ⟨he,⟨fun hY => by have h := hY.1; omega,fun hY => ⟨by omega,?_⟩⟩⟩
  intro p hp hd
  have h := h.2 (mixedSite 0 k+p) (by
    change 0+p 0+(k+p 1) = mixedRadius x
    omega) ((mixedDefect_crop x _ p).mp hd)
  change 0+p 0 = 0 at h
  simpa only [zero_add] using h

theorem mixedLeft_east_radius_ge {A : Type u} {x : FreeArray 2 A} (h : MixedLeft x) :
    mixedRadius x ≤ mixedRadius (mixedCrop mixedEast x) := by
  obtain ⟨q,hq,hD⟩ := mixedRadius_spec (mixedCrop mixedEast x)
  have hd := (mixedDefect_crop x mixedEast q).mp hD
  have hl := mixedRadius_le hd
  change mixedRadius x ≤ 1+q 0+(0+q 1) at hl
  by_contra! hb
  have he : (mixedEast+q) 0+(mixedEast+q) 1 = mixedRadius x := by
    change 1+q 0+(0+q 1) = mixedRadius x
    omega
  have hh := h.2 _ he hd
  change 1+q 0=0 at hh
  omega

end HypersmoothCounterexamples.Comparisons
