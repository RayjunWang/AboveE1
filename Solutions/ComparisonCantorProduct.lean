import ComparisonProof.FiniteProduct
import ComparisonProof.InfiniteProduct
import ComparisonProof.PartitionGluing
import Solutions.ComparisonPeriods

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem cantorProductToBinary (d : ℕ) (hd : 1 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) := by
  let X := FreeArray d Cantor × (ℕ → Cantor)
  let E := ProdRel (FreeShiftRel d Cantor) E1
  let P : Set X := {p | (tailOrbitLimit p.1.val).Infinite}
  have hP : MeasurableSet P := by
    have hi := measurableSet_tailOrbitInfinite (cantorArrayProbe (d := d))
      cantorArrayProbe_continuous cantorArrayProbe_separates isClopen_univ
    simpa only [Set.inter_univ] using
      hi.preimage (measurable_subtype_coe.comp (measurable_fst : Measurable (Prod.fst : X → _)))
  have invariant (x y : X) (h : E x y) : x ∈ P ↔ y ∈ P := by
    change (tailOrbitLimit x.1.val).Infinite ↔ (tailOrbitLimit y.1.val).Infinite
    rw [tailOrbitLimit_commonFuture_eq h.1]
  have inf : BorelReducible (fun x y : P => E x.val y.val) (ShiftRel (d + 1) Bool) := by
    let g (x : P) : InfiniteTailOrbitArray d Cantor × (ℕ → Cantor) :=
      (⟨x.val.1.val, x.property⟩, x.val.2)
    have hg : Measurable g :=
      (((measurable_subtype_coe.comp measurable_fst).comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have reduction : BorelReducible (fun x y : P => E x.val y.val)
        (ProdRel (InfiniteCantorRel d) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
    exact reduction.trans (infiniteCantorProduct_to_binary d)
  have fin : BorelReducible (fun x y : (Pᶜ : Set X) => E x.val y.val)
      (ShiftRel (d + 1) Bool) := by
    classical
    let g (x : (Pᶜ : Set X)) : FiniteFreeCantor d × (ℕ → Cantor) :=
      (⟨x.val.1.val, Classical.not_not.mp x.property, x.val.1.property⟩, x.val.2)
    have hg : Measurable g :=
      (((measurable_subtype_coe.comp measurable_fst).comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have reduction : BorelReducible (fun x y : (Pᶜ : Set X) => E x.val y.val)
        (ProdRel (FiniteFreeCantorRel d) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
    exact reduction.trans ((finiteFreeProduct_to_cantor ⟨0, by omega⟩).trans
      (cantorShift_to_successorBinary d))
  exact (borelReducible_product_left E1 ((freeReplacement Cantor).1 d hd)).trans
    ((borelReducible_complement_split E P hP invariant).trans
      ((borelReducible_sum_map inf fin).trans (binaryShift_absorbs_sum (Fin.last d))))

end HypersmoothCounterexamples.Comparisons

