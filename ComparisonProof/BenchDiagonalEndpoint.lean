import ComparisonProof.BenchDiagonalDirection
import ComparisonProof.BenchRowWalkAction

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem diagonalShear_injective (flip : Bool) : Function.Injective (diagonalShear flip) := by
  rintro ⟨a,b⟩ ⟨i,j⟩ he
  have h₀ := congrFun he (0:Fin 2)
  have h₁ := congrFun he (1:Fin 2)
  cases flip with
  | false =>
    simp only [diagonalShear_false_apply,diagonalPoint_first,diagonalPoint_second] at h₀ h₁
    exact Prod.ext h₀ (by omega)
  | true =>
    simp only [diagonalShear_true_apply,diagonalPoint_first,diagonalPoint_second] at h₀ h₁
    exact Prod.ext h₁ (by omega)

theorem diagonalSide_synchronizedCrops (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (flip : Bool) : DiagonalSideCrops A flip := by
  let X := DiagonalWalkArray A flip
  let pred := DiagonalWalkDomain (A := A) flip
  letI : StandardBorelSpace X := (measurableSet_diagonalWalkDomain A flip).standardBorel
  letI : AddAction (Quadrant 2) X :=
    bench_subtypeShiftAction pred (diagonalWalkDomain_forward flip) (AddMonoidHom.id _)
  have hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x) :=
    bench_subtypeShift_measurable pred (diagonalWalkDomain_forward flip) (AddMonoidHom.id _)
  have hFree (x : X) : Function.Injective (fun a : Quadrant 2 => a +ᵥ x) :=
    fun _ _ e => x.property.1 (congrArg Subtype.val e)
  let trace := diagonalWalkInput (A := A) flip
  have hTrace : Measurable trace := measurable_diagonalWalkInput flip
  let e := diagonalShear flip
  have crop (x : X) (p : ℕ × ℕ) (j i : ℕ) :
      (trace (e p +ᵥ x)).val j i = (trace x).val (j+p.2) (i+p.1) :=
    congrFun (congrFun (diagonalRows_crop flip x.val p) j) i
  have meet (x y : X) (h : ActionRel (d := 2) x y) : ∃ p q : ℕ × ℕ, e p +ᵥ x = e q +ᵥ y := by
    obtain ⟨a,b,hab⟩ := h
    have heq : forward a x.val = forward b y.val := congrArg Subtype.val hab
    obtain ⟨t,p,q,hp,hq⟩ := exists_diagonalShear_crops flip a b
    refine ⟨p,q,Subtype.ext ?_⟩
    change forward (diagonalShear flip p) x.val = forward (diagonalShear flip q) y.val
    rw [hp,hq,add_comm a t,add_comm b t,← forward_add_eq,← forward_add_eq,heq]
  obtain ⟨C,hC,hSync⟩ := synchronizedCrops_of_sheared_row_walk hT hFree e (diagonalShear_injective flip)
    trace hTrace crop meet
  refine ⟨C,hC,fun x y hr => ?_⟩
  have hAct := (bench_subtypeShift_actionRel pred (diagonalWalkDomain_forward flip) x y).mpr hr
  obtain ⟨N,hN⟩ := hSync x y hAct
  exact ⟨N,fun n hn => congrArg Subtype.val (hN n hn)⟩

theorem diagonal_unitDirectionCropDichotomy (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] [Finite A] :
    UnitDirectionCropDichotomy A diagonalUnit 0 :=
  diagonal_unitDirectionCropDichotomy_of_sides A (diagonalSide_synchronizedCrops A)

end HypersmoothCounterexamples.Comparisons
