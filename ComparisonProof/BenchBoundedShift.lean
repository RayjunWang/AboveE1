import ComparisonProof.BenchBoundedApprox
import ComparisonProof.Core

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private def shortCrop {d : ℕ} (v : Fin d → Fin 2) : Quadrant d := fun i => (v i).val

private def CropEdge (d : ℕ) (x y : Quadrant d → Cantor) : Prop :=
  ∃ a b : Fin d → Fin 2, forward (shortCrop a) x = forward (shortCrop b) y

private theorem cropEdge_reflexive (d : ℕ) : ∀ x, CropEdge d x x :=
  fun _ => ⟨0, 0, rfl⟩

private theorem cropEdge_symmetric (d : ℕ) : Symmetric (CropEdge d) := by
  rintro x y ⟨a, b, h⟩
  exact ⟨b, a, h.symm⟩

private theorem isClosed_cropEdge (d : ℕ) :
    IsClosed {p : (Quadrant d → Cantor) × (Quadrant d → Cantor) | CropEdge d p.1 p.2} := by
  have heq : {p : (Quadrant d → Cantor) × (Quadrant d → Cantor) | CropEdge d p.1 p.2} =
      ⋃ a : Fin d → Fin 2, ⋃ b : Fin d → Fin 2,
        {p | forward (shortCrop a) p.1 = forward (shortCrop b) p.2} := by
    ext p
    simp [CropEdge]
  rw [heq]
  exact isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b =>
    isClosed_eq ((forward_continuous (shortCrop a)).comp continuous_fst)
      ((forward_continuous (shortCrop b)).comp continuous_snd)

private theorem cropEdge_forward {d : ℕ} (a : Fin d → Fin 2) (x : Quadrant d → Cantor) :
    CropEdge d x (forward (shortCrop a) x) := by
  refine ⟨a, 0, ?_⟩
  have h0 : shortCrop (0 : Fin d → Fin 2) = 0 := rfl
  funext i
  simp [h0, forward]

private theorem cropChain_forward {d : ℕ} (a : Quadrant d) (x : Quadrant d → Cantor) :
    Relation.ReflTransGen (CropEdge d) x (forward a x) := by
  classical
  have h (n : ℕ) :
      ∀ (a : Quadrant d) (x : Quadrant d → Cantor), (∀ i, a i ≤ n) →
        Relation.ReflTransGen (CropEdge d) x (forward a x) := by
    induction n with
    | zero =>
      intro a x ha
      have ha0 : a = 0 := funext fun i => Nat.eq_zero_of_le_zero (ha i)
      subst a
      have hx : forward (0 : Quadrant d) x = x := by funext i; simp [forward]
      rw [hx]
    | succ n ih =>
      intro a x ha
      let first : Fin d → Fin 2 := fun i => if a i = 0 then 0 else 1
      let rest : Quadrant d := fun i => a i - shortCrop first i
      have hb (i : Fin d) : rest i ≤ n := by
        have hi := ha i
        by_cases hz : a i = 0
        · simp [rest, shortCrop, first, hz]
        · simp only [rest, shortCrop, first, if_neg hz, Fin.val_one]
          omega
      have haEq : rest + shortCrop first = a := by
        funext i
        change (a i - shortCrop first i) + shortCrop first i = a i
        apply Nat.sub_add_cancel
        by_cases h : a i = 0
        · simp [shortCrop, first, h]
        · simp [shortCrop, first, h, Nat.one_le_iff_ne_zero]
      have hf := (Relation.ReflTransGen.single (cropEdge_forward first x)).trans
        (ih rest (forward (shortCrop first) x) hb)
      rwa [forward_add_eq, haEq] at hf
  exact h (Finset.univ.sup a) a x (fun i => Finset.le_sup (f := a) (Finset.mem_univ i))

private theorem cropChain_iff_shiftRel {d : ℕ} (x y : Quadrant d → Cantor) :
    Relation.ReflTransGen (CropEdge d) x y ↔ ShiftRel d Cantor x y := by
  constructor
  · intro h
    induction h with
    | refl => exact commonFuture_refl x
    | @tail y z hxy hyz ih =>
      obtain ⟨a, b, h⟩ := hyz
      exact commonFuture_trans ih ⟨shortCrop a, shortCrop b, h⟩
  · rintro ⟨a, b, h⟩
    exact (cropChain_forward a x).trans ((Relation.ReflTransGen.symmetric
      (cropEdge_symmetric d)) (h ▸ cropChain_forward b y : _))

private noncomputable def arrayBits (d : ℕ) : ℕ ≃ (Quadrant d × ℕ) := by
  letI : Infinite (Quadrant d × ℕ) :=
    Infinite.of_injective (fun n : ℕ => ((0 : Quadrant d), n))
      (fun _ _ h => congrArg Prod.snd h)
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ (Quadrant d × ℕ)))

private noncomputable def initialArrayBits (d n : ℕ) (x : Quadrant d → Cantor) :
    Fin n → Bool :=
  fun i => x (arrayBits d i.val).1 (arrayBits d i.val).2

theorem bench_shift_borelReducible_boundedDifference (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) BoundedDifference := by
  obtain ⟨f, hf, hred⟩ := bench_compact_chain_borelReducible_boundedDifference
    (CropEdge d) (cropEdge_reflexive d) (cropEdge_symmetric d) (isClosed_cropEdge d)
    (initialArrayBits d)
    (fun n => continuous_pi fun i => (continuous_apply (arrayBits d i.val).2).comp
      (continuous_apply (arrayBits d i.val).1))
    (fun m n h x y hxy => funext fun i => congrFun hxy (Fin.castLE h i))
    (fun x y hxy => funext fun u => funext fun j => by
      obtain ⟨i, hi⟩ := (arrayBits d).surjective (u, j)
      simpa [initialArrayBits, hi] using congrFun (hxy (i + 1)) (⟨i, by omega⟩ : Fin (i + 1)))
  exact ⟨f, hf, fun x y => (cropChain_iff_shiftRel x y).symm.trans (hred x y)⟩

theorem bench_action_borelReducible_boundedDifference {d : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X)) BoundedDifference :=
  (bench_actionRel_cantor hT).trans (bench_shift_borelReducible_boundedDifference d)

end HypersmoothCounterexamples.Comparisons
