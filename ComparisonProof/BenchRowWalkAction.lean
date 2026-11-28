import ComparisonProof.BenchRowWalkAligned
import ComparisonProof.BenchOneMapLag
import ComparisonProof.BenchSynchronizedCrops

set_option autoImplicit false
open Function

namespace HypersmoothCounterexamples.Comparisons

/-- A measurable family of sheared row traces yields a one-map presentation
when common futures can be witnessed inside the same shear. -/
theorem synchronizedCrops_of_sheared_row_walk {X A : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace A] [MeasurableEq A] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hFree : ∀ x : X, Injective (fun a : Quadrant 2 => a +ᵥ x))
    (e : (ℕ × ℕ) →+ Quadrant 2) (hInjective : Injective e)
    (trace : X → RowWalkInput A) (hTrace : Measurable trace)
    (crop : ∀ (x : X) (p : ℕ × ℕ) (j i : ℕ),
      (trace (e p +ᵥ x)).val j i = (trace x).val (j+p.2) (i+p.1))
    (meet : ∀ x y : X, ActionRel (d := 2) x y → ∃ p q : ℕ × ℕ, e p +ᵥ x = e q +ᵥ y) :
    ∃ C : ℕ → X → Quadrant 2, (∀ n, Measurable (C n)) ∧
      ∀ x y : X, ActionRel (d := 2) x y →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x = C n y +ᵥ y := by
  let S (x : X) := e (rowWalk (trace x) 1) +ᵥ x
  have hStep : Measurable (fun x : X => e (rowWalk (trace x) 1)) :=
    (measurable_of_countable e).comp ((rowWalk_measurable 1).comp hTrace)
  have hS : Measurable S := measurable_variable_vadd hT hStep
  have iter (x : X) (n : ℕ) : S^[n] x = e (rowWalk (trace x) n) +ᵥ x := by
    induction n with
    | zero =>
      change x = e 0 +ᵥ x
      rw [map_zero, zero_vadd]
    | succ n ih =>
      rw [iterate_succ_apply', ih]
      unfold S
      rw [← add_vadd, ← map_add, ← rowWalk_next_crop (trace x)
        (trace (e (rowWalk (trace x) n) +ᵥ x)) n (crop x _)]
  have equiv (x y : X) : ActionRel (d := 2) x y ↔ IteratedFuture S x y := by
    constructor
    · intro h
      obtain ⟨p,q,hpq⟩ := meet x y h
      have hCrop (j i : ℕ) : (trace x).val (j+p.2) (i+p.1) = (trace y).val (j+q.2) (i+q.1) := by
        rw [← crop x p j i, hpq, crop y q j i]
      obtain ⟨m,n,t,hx,hy⟩ := rowWalk_aligned (trace x) (trace y) p q hCrop
      exact ⟨m,n,by rw [iter, iter, hx, hy, map_add, map_add, add_vadd, add_vadd, hpq]⟩
    · rintro ⟨m,n,h⟩
      rw [iter, iter] at h
      exact ⟨_,_,h⟩
  have aperiodic (x : X) : Injective (fun n : ℕ => S^[n] x) := by
    intro m n h
    change S^[m] x = S^[n] x at h
    rw [iter, iter] at h
    exact (rowWalk_strict (trace x)).1.injective (congrArg Prod.fst (hInjective (hFree x h)))
  obtain ⟨k,hk,hs⟩ := exists_aperiodicIterationSynchronization S hS aperiodic
  let C (n : ℕ) (x : X) := e (rowWalk (trace x) (k n x))
  have hCm (n : ℕ) : Measurable (C n) := by
    have hEval : Measurable (fun p : RowWalkInput A × ℕ => rowWalk p.1 p.2) :=
      measurable_from_prod_countable_left (fun j => rowWalk_measurable (A := A) j)
    exact (measurable_of_countable e).comp (hEval.comp (hTrace.prodMk (hk n)))
  refine ⟨C,hCm,fun x y h => ?_⟩
  obtain ⟨m,n,h⟩ := (equiv x y).mp h
  obtain ⟨N,hN⟩ := hs x y m n h
  exact ⟨N,fun j hj => by simpa only [C, ← iter] using (hN j hj).2⟩

end HypersmoothCounterexamples.Comparisons
