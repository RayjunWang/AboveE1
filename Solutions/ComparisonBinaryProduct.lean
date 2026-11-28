import ComparisonProof.VerticalProduct
import ComparisonProof.ResidualSplit
import Solutions.ComparisonCantorProduct

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem binaryProductToResidual (d : ℕ) (hd : 2 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (StrongResidualRel (d + 1)) ∧
    BorelReducible (StrongResidualRel (d + 1)) (ResidualRel (d + 1)) := by
  cases d with
  | zero => omega
  | succ r =>
    let P := defectiveArrays (d := r + 1) (fun _ _ => True)
    have measP : MeasurableSet P := measurableSet_defectiveArrays _
    have inv (x y : Quadrant (r + 1) → Bool) (h : ShiftRel (r + 1) Bool x y) : x ∈ P ↔ y ∈ P :=
      exists_congr (markDefect_commonFuture _ h)
    have good (x : (Pᶜ : Set _)) : HasStrongResidualDisagreements x.val := by
      by_contra hn
      exact x.property ((strong_defective_iff hd x.val).mpr hn)
    have bad : BorelReducible (fun x y : P => CommonFuture x.val y.val) (ShiftRel r Cantor) :=
      defectiveArrays_reduce hd _ (failedLevel_reduce hd)
    let fGood (x : (Pᶜ : Set _)) : StrongResidualArray (r + 1) := ⟨x.val, good x⟩
    have fGoodMeas : Measurable fGood := measurable_subtype_coe.subtype_mk
    have goodReducible : BorelReducible (fun x y : (Pᶜ : Set _) => CommonFuture x.val y.val)
        (StrongResidualRel (r + 1)) := ⟨fGood, fGoodMeas, fun _ _ => Iff.rfl⟩
    have canSplit := borelReducible_complement_split (ShiftRel (r + 1) Bool) P measP inv
    have absorb := strongResidual_absorbs_sum (Fin.last (r + 1))
    have base : BorelReducible (ShiftRel (r + 1) Bool) (StrongResidualRel (r + 2)) :=
      canSplit.trans ((borelReducible_sum_map (bad.trans (residualPolygonEmbedding r (by omega)).2)
        (goodReducible.trans (strongBinary_to_successorStrong hd))).trans absorb)
    let EP := ProdRel (ShiftRel (r + 1) Bool) E1
    let Q : Set ((Quadrant (r + 1) → Bool) × (ℕ → Cantor)) := {p | p.1 ∈ P}
    have measQ : MeasurableSet Q := measP.preimage measurable_fst
    have split := borelReducible_complement_split EP Q measQ
      (fun x y h => inv x.1 y.1 h.1)
    have left : BorelReducible (fun x y : Q => EP x.val y.val) (StrongResidualRel (r + 2)) := by
      let g (x : Q) : P × (ℕ → Cantor) := (⟨x.val.1, x.property⟩, x.val.2)
      have hg : Measurable g := ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
      have first : BorelReducible (fun x y : Q => EP x.val y.val)
          (ProdRel (fun x y : P => CommonFuture x.val y.val) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
      exact first.trans ((borelReducible_product_left E1 bad).trans ((cantorProductToBinary r (by omega)).trans base))
    have right : BorelReducible (fun x y : (Qᶜ : Set _) => EP x.val y.val) (StrongResidualRel (r + 2)) := by
      let p (x : (Qᶜ : Set _)) : (Pᶜ : Set _) := ⟨x.val.1, x.property⟩
      let g (x : (Qᶜ : Set _)) : StrongResidualArray (r + 1) × (ℕ → Cantor) := (fGood (p x), x.val.2)
      have hp : Measurable p := (measurable_fst.comp measurable_subtype_coe).subtype_mk
      have hg : Measurable g := (fGoodMeas.comp hp).prodMk (measurable_snd.comp measurable_subtype_coe)
      have first : BorelReducible (fun x y : (Qᶜ : Set _) => EP x.val y.val)
          (ProdRel (StrongResidualRel (r + 1)) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
      exact first.trans (strongBinaryProduct_to_successorStrong hd)
    exact ⟨split.trans ((borelReducible_sum_map left right).trans absorb), strongResidual_to_residual (by omega)⟩

end HypersmoothCounterexamples.Comparisons
