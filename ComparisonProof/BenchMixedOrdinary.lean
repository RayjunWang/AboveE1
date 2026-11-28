import ComparisonProof.BenchMixedWords

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def mixedSwapSite (p : Quadrant 2) := mixedSite (p 1) (p 0)

@[simp] theorem mixedSwapSite_swap (p : Quadrant 2) : mixedSwapSite (mixedSwapSite p) = p :=
  mixedSite_reconstruct p

theorem mixedSwapSite_add (p q : Quadrant 2) :
    mixedSwapSite (p+q) = mixedSwapSite p+mixedSwapSite q := by
  rw [mixedSwapSite,mixedSwapSite,mixedSwapSite,mixedSite_add]
  rfl

def mixedSwap {A : Type u} (x : FreeArray 2 A) : FreeArray 2 A :=
  ⟨fun p => x.val (mixedSwapSite p),fun a b h => by
    have he : forward (mixedSwapSite a) x.val = forward (mixedSwapSite b) x.val := by
      funext p
      have h₀ := congrFun h (mixedSwapSite p)
      change x.val (mixedSwapSite (mixedSwapSite p+a)) =
        x.val (mixedSwapSite (mixedSwapSite p+b)) at h₀
      simpa only [mixedSwapSite_add,mixedSwapSite_swap] using h₀
    simpa only [mixedSwapSite_swap] using congrArg mixedSwapSite (x.property he)⟩

theorem measurable_mixedSwap {A : Type u} [MeasurableSpace A] :
    Measurable (mixedSwap : FreeArray 2 A → FreeArray 2 A) := by
  have hm : Measurable (fun x : FreeArray 2 A => fun p => x.val (mixedSwapSite p)) :=
    measurable_pi_lambda _ (fun p => (measurable_pi_apply (mixedSwapSite p)).comp measurable_subtype_coe)
  exact hm.subtype_mk

@[simp] theorem mixedSwap_swap {A : Type u} (x : FreeArray 2 A) : mixedSwap (mixedSwap x) = x := by
  apply Subtype.ext
  funext p
  exact congrArg x.val (mixedSwapSite_swap p)

theorem mixedSwap_defect {A : Type u} (x : FreeArray 2 A) (p : Quadrant 2) :
    mixedDefect (mixedSwap x).val p ↔ mixedDefect x.val (mixedSwapSite p) := by
  unfold mixedDefect
  change x.val (mixedSwapSite (p+mixedEast)) ≠ x.val (mixedSwapSite (p+mixedNorth)) ↔ _
  simpa only [mixedSwapSite_add,show mixedSwapSite mixedEast=mixedNorth by rfl,
    show mixedSwapSite mixedNorth=mixedEast by rfl] using
    (ne_comm : x.val (mixedSwapSite p+mixedNorth) ≠ x.val (mixedSwapSite p+mixedEast) ↔ _)

theorem mixedSwap_radius {A : Type u} (x : FreeArray 2 A) : mixedRadius (mixedSwap x) = mixedRadius x := by
  have bound (z : FreeArray 2 A) : mixedRadius z ≤ mixedRadius (mixedSwap z) := by
    obtain ⟨p,he,hd⟩ := mixedRadius_spec (mixedSwap z)
    have h := mixedRadius_le ((mixedSwap_defect z p).mp hd)
    change mixedRadius z ≤ p 1+p 0 at h
    omega
  apply le_antisymm _ (bound x)
  simpa only [mixedSwap_swap] using bound (mixedSwap x)

theorem mixedSwap_wide {A : Type u} (x : FreeArray 2 A) : MixedWide (mixedSwap x).val ↔ MixedWide x.val := by
  have preserve (z : FreeArray 2 A) (h : MixedWide z.val) : MixedWide (mixedSwap z).val := by
    intro M
    obtain ⟨K,hK⟩ := h M
    refine ⟨K,fun p p₀ p₁ g₀ g₁ hD => ?_⟩
    exact hK (mixedSwapSite p) p₁ p₀ g₁ g₀ ((mixedSwap_defect z p).mp hD)
  exact ⟨fun h => (mixedSwap_swap x) ▸ preserve (mixedSwap x) h,preserve x⟩

def mixedGoodSwap {A : Type u} (x : MixedGood (A := A)) : MixedGood (A := A) :=
  ⟨mixedSwap x.val,fun h => x.property ((mixedSwap_wide x.val).mp h)⟩

theorem measurable_mixedGoodSwap {A : Type u} [MeasurableSpace A] :
    Measurable (mixedGoodSwap : MixedGood (A := A) → MixedGood (A := A)) :=
  (measurable_mixedSwap.comp measurable_subtype_coe).subtype_mk

theorem mixedSwap_arrow {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y) :
    MixedArrow (mixedSwap y) (mixedSwap x) := by
  apply Subtype.ext
  funext p
  have e := congrFun (congrArg Subtype.val h) (mixedSwapSite p)
  change x.val (mixedSwapSite p+mixedEast) = y.val (mixedSwapSite p+mixedNorth) at e
  change y.val (mixedSwapSite (p+mixedEast)) = x.val (mixedSwapSite (p+mixedNorth))
  simpa only [mixedSwapSite_add,show mixedSwapSite mixedEast=mixedNorth by rfl,
    show mixedSwapSite mixedNorth=mixedEast by rfl] using e.symm

theorem mixedLeft_regular_separates {A : Type u} {x y : FreeArray 2 A}
    (hx : MixedLeft x) (hy : MixedLeft y) (hbad : ¬ MixedBad x) (h : MixedArrow x y) :
    mixedRadius x % 4 ≠ mixedRadius y % 4 := by
  have hbigY := hy.1
  have he : mixedHorizontal 1 x = mixedVertical 1 y := h
  have hen := (mixedLeft_crop_north hy (k := 1) (by omega)).1
  change mixedRadius (mixedVertical 1 y) = mixedRadius y-1 at hen
  have hlow := mixedLeft_east_radius_ge hx
  change mixedRadius x ≤ mixedRadius (mixedHorizontal 1 x) at hlow
  rw [he,hen] at hlow
  have hu : mixedRadius y ≤ mixedRadius x+3 := by
    by_contra! hg
    have hnn := mixedLeft_crop_north hy (k := 2) hy.1
    change mixedRadius (mixedVertical 2 y) = mixedRadius y-2 ∧
      (MixedLeft (mixedVertical 2 y) ↔ 2+2≤mixedRadius y) at hnn
    have hd : mixedDiagonal 1 x = mixedVertical 2 y := by
      rw [mixedDiagonal_one,he,mixedVertical_two]
    exact hbad ⟨hx,hd.symm ▸ hnn.2.mpr (by omega), by rw [hd,hnn.1]; omega⟩
  omega

theorem mixedBoundary_pair_no_arrow {A : Type u} {x y : FreeArray 2 A}
    (hx : 2 ≤ mixedRadius x) (hy : 2 ≤ mixedRadius y)
    (hxL : ¬ MixedLeft x) (hyR : ¬ MixedLeft (mixedSwap y))
    (hxI : ¬ MixedInterior x) (hyI : ¬ MixedInterior y) (h : MixedArrow x y) : False := by
  have cornerR {z : FreeArray 2 A} (hz : 2 ≤ mixedRadius z)
      (hL : ¬ MixedLeft z) (hI : ¬ MixedInterior z) :
      mixedDefect z.val (mixedSite (mixedRadius z) 0) := by
    obtain ⟨p,hp,hD,h₀⟩ : ∃ p : Quadrant 2,
        p 0+p 1=mixedRadius z ∧ mixedDefect z.val p ∧ p 0≠0 := by
      have h := hL
      unfold MixedLeft at h
      push Not at h
      exact h hz
    have h₁ : p 1 = 0 := by
      by_contra hh
      apply hI
      exact ⟨p 0,p 1,by omega,by omega,hp,by simpa only [mixedSite_reconstruct] using hD⟩
    have hpR : p 0 = mixedRadius z := by omega
    simpa only [← hpR,← h₁,mixedSite_reconstruct] using hD
  have cornerL {z : FreeArray 2 A} (hz : 2 ≤ mixedRadius z)
      (hR : ¬ MixedLeft (mixedSwap z)) (hI : ¬ MixedInterior z) :
      mixedDefect z.val (mixedSite 0 (mixedRadius z)) := by
    have hS : ¬ MixedInterior (mixedSwap z) := by
      rintro ⟨i,j,hi,hj,hr,hd⟩
      have hD := (mixedSwap_defect z (mixedSite i j)).mp hd
      rw [mixedSwap_radius] at hr
      exact hI ⟨j,i,hj,hi,by omega,hD⟩
    have hr := cornerR (z := mixedSwap z) (by rw [mixedSwap_radius]; exact hz) hR hS
    have hR₀ := (mixedSwap_defect z (mixedSite (mixedRadius (mixedSwap z)) 0)).mp hr
    rw [mixedSwap_radius] at hR₀
    exact hR₀
  let r := mixedRadius x
  let s := mixedRadius y
  have hdx : mixedDefect x.val (mixedSite (r-1+1) 0) := by
    rw [Nat.sub_add_cancel (show 1≤r by omega)]
    exact cornerR hx hxL hxI
  have hdy : mixedDefect y.val (mixedSite 0 (s-1+1)) := by
    rw [Nat.sub_add_cancel (show 1≤s by omega)]
    exact cornerL hy hyR hyI
  have hdxy := (mixedArrow_defect h (r-1) 0).mp hdx
  have hdyx := (mixedArrow_defect h 0 (s-1)).mpr hdy
  have hxy := mixedRadius_le hdxy
  have hyx := mixedRadius_le hdyx
  change s ≤ (r-1)+1 at hxy
  change r ≤ 1+(s-1) at hyx
  have he : r=s := by omega
  exact hxI ⟨1,s-1,by omega,by omega,by change 1+(s-1)=r; omega,hdyx⟩

end HypersmoothCounterexamples.Comparisons
