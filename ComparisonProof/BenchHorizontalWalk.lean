import ComparisonProof.BenchAxisColors
import ComparisonProof.BenchRowWalkAction
import ComparisonProof.BenchSchneiderCropDirection

set_option autoImplicit false
open Set Function

namespace HypersmoothCounterexamples.Comparisons

universe u

def axisChart : (ℕ × ℕ) →+ Quadrant 2 where
  toFun v := axisSite (0 : Fin 2) v.1 + axisSite (1 : Fin 2) v.2
  map_zero' := by funext i; fin_cases i <;> simp [axisSite]
  map_add' p q := by funext i; fin_cases i <;> simp [axisSite]

theorem axisChart_fst (v : ℕ × ℕ) : axisChart v 0 = v.1 := by simp [axisChart, axisSite]

theorem axisChart_snd (v : ℕ × ℕ) : axisChart v 1 = v.2 := by simp [axisChart, axisSite]

theorem axisChart_injective : Injective axisChart := fun x y e =>
  Prod.ext (by simpa only [axisChart_fst] using congrFun e 0)
    (by simpa only [axisChart_snd] using congrFun e 1)

theorem axisChart_surjective : Surjective axisChart := fun a =>
  ⟨(a 0,a 1),by funext i; fin_cases i <;> simp [axisChart_fst, axisChart_snd]⟩

private theorem horizontal_row_unbounded {A : Type u} (x : FreeArray 2 A) :
    RowEndsUnbounded (horizontalRow x.val) := by
  classical
  by_contra h
  unfold RowEndsUnbounded at h
  push Not at h
  obtain ⟨a,b,h⟩ := h
  let t := axisChart (a,b+1)
  let p := axisSite (0 : Fin 2) 1
  have he : forward t x.val = forward (t+p) x.val := by
    funext z
    have hrow := h (z 1+b+1) (by omega) (z 0+a) (Nat.le_add_left _ _)
    have hr₁ : z + t = axisSite 0 (z 0+a) + axisSite 1 (z 1+b+1) := by
      funext i
      fin_cases i <;> simp [t, axisSite, axisChart, Nat.add_assoc]
    have hr₂ : z + (t+p) = axisSite 0 (z 0+a+1) + axisSite 1 (z 1+b+1) := by
      funext i
      fin_cases i <;> simp [t, p, axisSite, axisChart, Nat.add_assoc]
    simpa only [forward, hr₁, hr₂, horizontalRow] using hrow
  have hn := congrFun (x.property he) 0
  simp [p,axisSite] at hn

private def HorizontalWalkDomain {A : Type u} (x : Quadrant 2 → A) : Prop :=
  HasFreeTranslates x ∧ RowsAdmitWalk (horizontalRow x)

private theorem horizontalWalkDomain_measurable {A : Type u} [MeasurableSpace A]
    [StandardBorelSpace A] : MeasurableSet {x : Quadrant 2 → A | HorizontalWalkDomain x} :=
  measurableSet_hasFreeTranslates.inter (measurableSet_rowsAdmitWalk.preimage measurable_horizontalRows)

private theorem horizontalWalkDomain_forward {A : Type u} (a : Quadrant 2)
    (x : Quadrant 2 → A) (h : HorizontalWalkDomain x) : HorizontalWalkDomain (forward a x) := by
  refine ⟨freeTranslates_forward a h.1, ?_, ?_⟩
  · intro j
    obtain ⟨k,hk⟩ := h.2.1 (j+a 1)
    refine ⟨k, ?_⟩
    have e : horizontalRow (forward a x) j = fun i => horizontalRow x (j+a 1) (i+a 0) :=
      funext (horizontalRow_forward x a j)
    rw [e]
    exact (stableRowFrom_shift _ _ _).mpr (stableRowFrom_mono (Nat.le_add_right _ _) hk)
  · exact horizontal_row_unbounded
      ⟨forward a x,freeTranslates_forward a h.1⟩

theorem horizontalUnitCropDichotomy (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    [Finite A] : UnitDirectionCropDichotomy A (axisSite (0 : Fin 2) 1) 0 := by
  classical
  let W : Set (FreeArray 2 A) := {x | ¬ HasHighNonconstantRows x.val}
  have hW : MeasurableSet W :=
    measurableSet_highNonconstantRows.compl.preimage measurable_subtype_coe
  have hInv (x y : FreeArray 2 A) (h : FreeShiftRel 2 A x y) : x ∈ W ↔ y ∈ W :=
    not_congr (highNonconstantRows_shiftRel h)
  refine ⟨W,hW,hInv,?_,?_⟩
  · let X := {x : Quadrant 2 → A // HorizontalWalkDomain x}
    letI : StandardBorelSpace X := horizontalWalkDomain_measurable.standardBorel
    letI : AddAction (Quadrant 2) X :=
      bench_subtypeShiftAction HorizontalWalkDomain horizontalWalkDomain_forward (AddMonoidHom.id _)
    let trace (x : X) : RowWalkInput A := ⟨horizontalRow x.val,x.property.2⟩
    have hTrace : Measurable trace :=
      (measurable_horizontalRows.comp measurable_subtype_coe).subtype_mk
    have hT (a : Quadrant 2) : Measurable (fun x : X => a +ᵥ x) :=
      bench_subtypeShift_measurable HorizontalWalkDomain horizontalWalkDomain_forward (AddMonoidHom.id _) a
    have hF (x : X) : Injective (fun a : Quadrant 2 => a +ᵥ x) :=
      fun a b h => x.property.1 (congrArg Subtype.val h)
    have hC (x : X) (p : ℕ × ℕ) (j i : ℕ) :
        (trace (axisChart p +ᵥ x)).val j i = (trace x).val (j+p.2) (i+p.1) := by
      change horizontalRow (forward (axisChart p) x.val) j i = _
      rw [horizontalRow_forward, axisChart_snd, axisChart_fst]
    have hMeet (x y : X) (h : ActionRel (d := 2) x y) :
        ∃ p q : ℕ × ℕ, axisChart p +ᵥ x = axisChart q +ᵥ y := by
      obtain ⟨a,b,h⟩ := h
      obtain ⟨p,rfl⟩ := axisChart_surjective a
      obtain ⟨q,rfl⟩ := axisChart_surjective b
      exact ⟨p,q,h⟩
    obtain ⟨c,hc,hSync⟩ := synchronizedCrops_of_sheared_row_walk hT hF axisChart axisChart_injective
      trace hTrace hC hMeet
    let ok (x : W) (b : ℕ) := ∀ j : ℕ, ∃ a, StableRowFrom (horizontalRow x.val.val (j+b+1)) a
    have hex (x : W) : ∃ b, ok x b := by
      obtain ⟨b,hb⟩ := exists_eventuallyConstantRows x.property
      refine ⟨b,fun j => ?_⟩
      obtain ⟨a,ha⟩ := hb (j+b+1) (by omega)
      exact ⟨a,stableRowFrom_iff_same.mpr ha⟩
    have hOk (b : ℕ) : MeasurableSet {x : W | ok x b} := by
      dsimp only [ok]
      simp only [setOf_forall, setOf_exists]
      exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun a =>
        (measurableSet_stableRowFrom a).preimage
          ((measurable_pi_apply (j+b+1)).comp (measurable_horizontalRows.comp
            (measurable_subtype_coe.comp measurable_subtype_coe)))
    let depth (x : W) := Nat.find (hex x)
    let start (x : W) := axisChart (0,depth x+1)
    have hStart : Measurable start :=
      (measurable_of_countable (fun b => axisChart (0,b+1))).comp (measurable_find hex hOk)
    have hP (x : W) : HorizontalWalkDomain (forward (start x) x.val.val) := by
      refine ⟨freeTranslates_forward _ x.val.property, ?_, ?_⟩
      · intro j
        obtain ⟨a,ha⟩ := Nat.find_spec (hex x) j
        refine ⟨a,?_⟩
        have e : horizontalRow (forward (start x) x.val.val) j =
            horizontalRow x.val.val (j+depth x+1) := by
          funext i
          simp only [horizontalRow_forward,start,axisChart_snd,axisChart_fst,add_zero,Nat.add_assoc]
        rw [e]
        simpa only [Nat.add_assoc] using ha
      · exact horizontal_row_unbounded ⟨_,freeTranslates_forward _ x.val.property⟩
    let G (x : W) : X := ⟨forward (start x) x.val.val,hP x⟩
    have hG : Measurable G := by
      apply Measurable.subtype_mk
      have hEval : Measurable (fun p : (Quadrant 2 → A) × Quadrant 2 => forward p.2 p.1) :=
        measurable_from_prod_countable_left (fun a : Quadrant 2 => forward_measurable (A := A) a)
      exact hEval.comp ((measurable_subtype_coe.comp measurable_subtype_coe).prodMk hStart)
    have hRel (x y : W) (h : FreeShiftRel 2 A x.val y.val) : ActionRel (d := 2) (G x) (G y) := by
      obtain ⟨a,b,hab⟩ := h
      refine ⟨a+start y,b+start x,Subtype.ext ?_⟩
      change forward (a+start y) (forward (start x) x.val.val) =
        forward (b+start x) (forward (start y) y.val.val)
      simp only [forward_add_eq]
      have hx : a+start y+start x = (start x+start y)+a := by abel
      have hy : b+start x+start y = (start x+start y)+b := by abel
      rw [hx,hy,← forward_add_eq (start x+start y) a, ← forward_add_eq (start x+start y) b,hab]
    refine ⟨fun n x => c n (G x)+start x,fun n => ((hc n).comp hG).add hStart, ?_⟩
    intro x y h
    obtain ⟨N,hN⟩ := hSync (G x) (G y) (hRel x y h)
    refine ⟨N, fun n hn => ?_⟩
    have e := congrArg Subtype.val (hN n hn)
    change forward (c n (G x)) (forward (start x) x.val.val) =
      forward (c n (G y)) (forward (start y) y.val.val) at e
    simpa only [forward_add_eq] using e
  · obtain ⟨c,hc,hProper⟩ := exists_highNonconstantRows_palette A
    let included (x : ↥(Wᶜ)) : HighNonconstantRowArray A := ⟨x.val.val,not_not.mp x.property⟩
    letI : Fintype (A × Fin 2) := Fintype.ofFinite _
    let convert := Fintype.equivFin (A × Fin 2)
    have hInc : Measurable included := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    refine ⟨_,convert ∘ c ∘ included,(measurable_of_countable convert).comp (hc.comp hInc),?_⟩
    intro x y eq hc'
    exact hProper (included x) (included y) (by simpa only [quadrantForward_zero] using eq.symm)
      (convert.injective hc')

end HypersmoothCounterexamples.Comparisons
