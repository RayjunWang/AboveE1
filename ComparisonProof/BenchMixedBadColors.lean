import ComparisonProof.BenchMixedScheduler

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def MixedArrow {A : Type u} (x y : FreeArray 2 A) : Prop :=
  mixedHorizontal 1 x = mixedVertical 1 y

theorem mixedArrow_horizontal {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y)
    (n : ℕ) : MixedArrow (mixedHorizontal n x) (mixedHorizontal n y) := by
  unfold MixedArrow at h ⊢
  have hh := congrArg (mixedHorizontal n) h
  unfold mixedHorizontal mixedVertical at hh ⊢
  simpa only [mixedCrop_add,mixedSite_add,add_comm] using hh

theorem mixedArrow_bad_succ {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y)
    (hx : MixedBad x) (hy : MixedBad y) :
    MixedBad (mixedHorizontal 1 x) := by
  have hd : mixedDiagonal 1 x = mixedVertical 2 y := by
    rw [mixedDiagonal_one,show mixedHorizontal 1 x = mixedVertical 1 y from h,mixedVertical_two]
  have hyL := hy.1
  have hyR := hyL.1
  have atTwo := mixedLeft_crop_north hyL (k := 2) hyR
  change _ ∧ (MixedLeft (mixedVertical 2 y) ↔ 2+2 ≤ mixedRadius y) at atTwo
  have hyBig := atTwo.2.mp (hd ▸ hx.2.1)
  have atOne := mixedLeft_crop_north hyL (k := 1) (by omega)
  change mixedRadius (mixedVertical 1 y) = mixedRadius y-1 ∧
    (MixedLeft (mixedVertical 1 y) ↔ 1+2 ≤ mixedRadius y) at atOne
  have atDiag := mixedLeft_crop_north hy.2.1 (k := 1) (by have := hy.2.1.1; omega)
  change mixedRadius (mixedVertical 1 (mixedDiagonal 1 y)) = mixedRadius (mixedDiagonal 1 y)-1 ∧
    (MixedLeft (mixedVertical 1 (mixedDiagonal 1 y)) ↔ 1+2 ≤ mixedRadius (mixedDiagonal 1 y)) at atDiag
  unfold MixedBad
  rw [show mixedHorizontal 1 x = mixedVertical 1 y from h,mixedDiag_vert_comm]
  have hh := hy.2.2
  refine ⟨atOne.2.mpr (by omega),atDiag.2.mpr (by omega),?_⟩
  rw [atOne.1,atDiag.1]
  omega

theorem mixedBridge_of_crops {A : Type u} (x : FreeArray 2 A) (hx : ¬ MixedBad x)
    (hV : MixedBad (mixedVertical 1 x)) (hD : MixedBad (mixedDiagonal 1 x)) :
    MixedBridge x := by
  refine ⟨hx,hV,?_⟩
  have hV₀ := mixedRadius_le_crop x (mixedSite 0 1)
  change mixedRadius x ≤ mixedRadius (mixedVertical 1 x)+1 at hV₀
  have hV₁ := hV.2.2
  rw [mixedDiag_vert_comm] at hV₁
  have hh := (mixedLeft_crop_north hD.1 (k := 1) (by have := hD.1.1; omega)).1
  change mixedRadius (mixedVertical 1 (mixedDiagonal 1 x)) = mixedRadius (mixedDiagonal 1 x)-1 at hh
  omega

abbrev MixedGood {A : Type u} := {x : FreeArray 2 A // ¬ MixedWide x.val}

noncomputable def mixedHorizontalExit {A : Type u} (x : MixedGood (A := A)) : ℕ := by
  classical
  exact Nat.find (mixedHorizontal_exits x.val x.property)

noncomputable def mixedSigmaExit {A : Type u} (x : MixedGood (A := A)) : ℕ := by
  classical
  exact Nat.find (mixedSigma_halts x.val x.property)

theorem mixedHorizontalExit_spec {A : Type u} (x : MixedGood (A := A)) :
    ¬ MixedBad (mixedHorizontal (mixedHorizontalExit x) x.val) := by
  classical
  exact Nat.find_spec (mixedHorizontal_exits x.val x.property)

theorem mixedHorizontalExit_before {A : Type u} {x : MixedGood (A := A)} {n : ℕ}
    (h : n < mixedHorizontalExit x) : MixedBad (mixedHorizontal n x.val) := by
  classical
  exact not_not.mp (Nat.find_min (mixedHorizontal_exits x.val x.property) h)

theorem mixedHorizontalExit_le {A : Type u} {x : MixedGood (A := A)} {n : ℕ}
    (h : ¬ MixedBad (mixedHorizontal n x.val)) : mixedHorizontalExit x ≤ n := by
  classical
  exact Nat.find_min' (mixedHorizontal_exits x.val x.property) h

theorem measurable_mixedHorizontalExit {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedHorizontalExit : MixedGood (A := A) → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : MixedGood (A := A)) => n)
    (fun _ => measurable_const) ?_ (fun x => mixedHorizontal_exits x.val x.property)
  intro n
  exact measurableSet_mixedBad.compl.preimage ((measurable_mixedCrop (mixedSite n 0)).comp measurable_subtype_coe)

theorem measurable_mixedSigmaExit {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedSigmaExit : MixedGood (A := A) → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : MixedGood (A := A)) => n)
    (fun _ => measurable_const) ?_ (fun x => mixedSigma_halts x.val x.property)
  intro n
  exact measurableSet_mixedLive.compl.preimage ((measurable_mixedSigma.iterate n).comp measurable_subtype_coe)

private theorem sigma_eq_horizontal_before {A : Type u} (x : MixedGood (A := A))
    {n : ℕ} (hn : n ≤ mixedHorizontalExit x) :
    mixedSigma^[n] x.val = mixedHorizontal n x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := mixedHorizontalExit_before (show n < mixedHorizontalExit x by omega)
    rw [Function.iterate_succ_apply',ih (by omega),mixedHorizontal_succ]
    simp [mixedSigma,hb]

private theorem horizontalExit_comparison {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedBad x.val) (h : MixedArrow x.val y.val) :
    mixedHorizontalExit y < mixedHorizontalExit x := by
  have hl (n : ℕ) (hn : n ≤ mixedHorizontalExit y) : MixedBad (mixedHorizontal n x.val) := by
    induction n with
    | zero => simpa only [mixedHorizontal_zero] using hx
    | succ n ih =>
      rw [mixedHorizontal_succ]
      exact mixedArrow_bad_succ (mixedArrow_horizontal h n) (ih (by omega))
        (mixedHorizontalExit_before (by omega))
  by_contra! hne
  exact mixedHorizontalExit_spec x (hl _ hne)

private theorem horizontalCrops_at_exit {A : Type u} {x y : MixedGood (A := A)}
    (h : MixedArrow x.val y.val) :
    let m := mixedHorizontalExit y
    let z := mixedHorizontal m y.val
    mixedHorizontal (m+1) x.val = mixedVertical 1 z ∧
      mixedHorizontal (m+2) x.val = mixedDiagonal 1 z := by
  intro m z
  have e₁ : mixedHorizontal (m+1) x.val = mixedVertical 1 z := by
    rw [mixedHorizontal_succ]
    exact mixedArrow_horizontal h m
  have e₂ : mixedHorizontal (m+2) x.val = mixedDiagonal 1 z := by
    rw [show m+2 = (m+1)+1 by omega,mixedHorizontal_succ,e₁]
    unfold mixedHorizontal mixedVertical mixedDiagonal
    rw [mixedCrop_add,mixedSite_add]
  exact ⟨e₁,e₂⟩

private theorem horizontalExit_bounded {A : Type u} {x y : MixedGood (A := A)}
    (h : MixedArrow x.val y.val)
    (hy : ¬ MixedBridge (mixedHorizontal (mixedHorizontalExit y) y.val)) :
    mixedHorizontalExit x ≤ mixedHorizontalExit y+2 := by
  by_contra! hlt
  let m := mixedHorizontalExit y
  let z := mixedHorizontal m y.val
  have hc₁ : m+1 < mixedHorizontalExit x := by omega
  have e := horizontalCrops_at_exit h
  change mixedHorizontal (m+1) x.val = mixedVertical 1 z ∧
    mixedHorizontal (m+2) x.val = mixedDiagonal 1 z at e
  exact hy (mixedBridge_of_crops z (mixedHorizontalExit_spec y)
    (e.1 ▸ mixedHorizontalExit_before hc₁) (e.2 ▸ mixedHorizontalExit_before hlt))

private theorem sigmaExit_offset {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedBad x.val) (h : MixedArrow x.val y.val)
    (hy : MixedBridge (mixedHorizontal (mixedHorizontalExit y) y.val)) :
    mixedSigmaExit x = mixedSigmaExit y+1 := by
  classical
  let m := mixedHorizontalExit y
  let z := mixedHorizontal m y.val
  change MixedBridge z at hy
  have hmx : m < mixedHorizontalExit x := horizontalExit_comparison hx h
  have he := horizontalCrops_at_exit h
  change mixedHorizontal (m+1) x.val = mixedVertical 1 z ∧
    mixedHorizontal (m+2) x.val = mixedDiagonal 1 z at he
  have hyEq : mixedSigma^[m] y.val = z := sigma_eq_horizontal_before y le_rfl
  have hxEq : mixedSigma^[m+1] x.val = mixedVertical 1 z :=
    (sigma_eq_horizontal_before x hmx).trans he.1
  have hJoin : mixedSigma^[m+2] x.val = mixedSigma^[m+1] y.val := by
    rw [show m+2 = (m+1)+1 by omega,Function.iterate_succ_apply',hxEq,
      Function.iterate_succ_apply',hyEq]
    simp only [mixedSigma,if_pos hy.2.1,if_neg hy.1]
    unfold mixedHorizontal mixedVertical mixedDiagonal
    rw [mixedCrop_add,mixedSite_add]
  have hTail (k : ℕ) : mixedSigma^[k+(m+2)] x.val = mixedSigma^[k+(m+1)] y.val := by
    rw [Function.iterate_add_apply mixedSigma k (m+2) x.val,
      Function.iterate_add_apply mixedSigma k (m+1) y.val,hJoin]
  have hspec (v : MixedGood (A := A)) :
      ¬ MixedLive (mixedSigma^[mixedSigmaExit v] v.val) :=
    Nat.find_spec (mixedSigma_halts v.val v.property)
  have hle (v : MixedGood (A := A)) (n : ℕ) (hf : ¬ MixedLive (mixedSigma^[n] v.val)) :
      mixedSigmaExit v ≤ n := Nat.find_min' (mixedSigma_halts v.val v.property) hf
  have hly : m+1 ≤ mixedSigmaExit y := by
    by_contra! hsmall
    have hb : mixedSigmaExit y ≤ m := by omega
    have hs := hspec y
    rw [sigma_eq_horizontal_before y hb] at hs
    rcases lt_or_eq_of_le hb with hlt|heq
    · exact hs (Or.inl (mixedHorizontalExit_before hlt))
    · exact hs (Or.inr (heq.symm ▸ hy))
  have hlx : m+2 ≤ mixedSigmaExit x := by
    by_contra! hsmall
    have hb : mixedSigmaExit x ≤ m+1 := by omega
    have hs := hspec x
    rw [sigma_eq_horizontal_before x (hb.trans hmx)] at hs
    rcases lt_or_eq_of_le hb with hlt|heq
    · exact hs (Or.inl (mixedHorizontalExit_before (hlt.trans_le hmx)))
    · exact hs (Or.inl (heq.symm ▸ he.1.symm ▸ hy.2.1))
  have hX := hTail (mixedSigmaExit x-(m+2))
  have hY := hTail (mixedSigmaExit y-(m+1))
  rw [Nat.sub_add_cancel hlx] at hX
  rw [Nat.sub_add_cancel hly] at hY
  have hxy := hle y _ (hX ▸ hspec x)
  have hyx := hle x _ (hY.symm ▸ hspec y)
  omega

noncomputable def mixedBadColor {A : Type u} (x : MixedGood (A := A)) : Fin 3 ⊕ Fin 2 := by
  classical
  exact if MixedBridge (mixedHorizontal (mixedHorizontalExit x) x.val) then
    Sum.inr ⟨mixedSigmaExit x % 2,Nat.mod_lt _ (by decide)⟩
  else Sum.inl ⟨mixedHorizontalExit x % 3,Nat.mod_lt _ (by decide)⟩

theorem measurable_mixedBadColor {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedBadColor : MixedGood (A := A) → Fin 3 ⊕ Fin 2) := by
  classical
  have hCrop : Measurable (fun p : ℕ × FreeArray 2 A => mixedHorizontal p.1 p.2) :=
    measurable_from_prod_countable_right (fun n => measurable_mixedCrop (mixedSite n 0))
  have hB : MeasurableSet {x : MixedGood (A := A) |
      MixedBridge (mixedHorizontal (mixedHorizontalExit x) x.val)} :=
    measurableSet_mixedBridge.preimage
      (hCrop.comp (measurable_mixedHorizontalExit.prodMk measurable_subtype_coe))
  exact ((measurable_of_countable (fun n : ℕ => Sum.inr
    (α := Fin 3) (⟨n%2,Nat.mod_lt _ (by decide)⟩ : Fin 2))).comp measurable_mixedSigmaExit).ite
    hB ((measurable_of_countable (fun n : ℕ => Sum.inl
    (β := Fin 2) (⟨n%3,Nat.mod_lt _ (by decide)⟩ : Fin 3))).comp measurable_mixedHorizontalExit)

theorem mixedBadColor_proper {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedBad x.val) (_hy : MixedBad y.val) (h : MixedArrow x.val y.val) :
    mixedBadColor x ≠ mixedBadColor y := by
  classical
  by_cases hX : MixedBridge (mixedHorizontal (mixedHorizontalExit x) x.val) <;>
    by_cases hY : MixedBridge (mixedHorizontal (mixedHorizontalExit y) y.val)
  · have hn := sigmaExit_offset hx h hY
    intro he
    have hc := congrArg Fin.val (Sum.inr.inj (by simpa only [mixedBadColor,if_pos hX,if_pos hY] using he :
      Sum.inr (α := Fin 3) (⟨mixedSigmaExit x%2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
      Sum.inr (⟨mixedSigmaExit y%2, Nat.mod_lt _ (by decide)⟩ : Fin 2)))
    change mixedSigmaExit x%2 = mixedSigmaExit y%2 at hc
    omega
  · simp only [mixedBadColor,if_pos hX,if_neg hY]
    intro e
    cases e
  · simp only [mixedBadColor,if_neg hX,if_pos hY]
    intro e
    cases e
  · have hg := horizontalExit_comparison hx h
    have hl := horizontalExit_bounded h hY
    intro he
    have hc := congrArg Fin.val (Sum.inl.inj (by simpa only [mixedBadColor,if_neg hX,if_neg hY] using he :
      Sum.inl (β := Fin 2) (⟨mixedHorizontalExit x%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      Sum.inl (⟨mixedHorizontalExit y%3, Nat.mod_lt _ (by decide)⟩ : Fin 3)))
    change mixedHorizontalExit x%3 = mixedHorizontalExit y%3 at hc
    omega

end HypersmoothCounterexamples.Comparisons
