import ComparisonProof.BenchJumpLower
import ComparisonProof.BenchE3
import ComparisonProof.TwoTracks
import HypersmoothProof.PlanarAssembly
import HypersmoothProof.PlanarObstruction

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def planarTaggedCoordinates (d : ℕ) : Quadrant (d + 2) ≃+ ℕ × (ℕ × Quadrant d) where
  toFun v := (v 0, Fin.tail v 0, Fin.tail (Fin.tail v))
  invFun v := Fin.cons v.1 (Fin.cons v.2.1 v.2.2)
  left_inv v := by simp only [Fin.cons_self_tail]
  right_inv v := by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
  map_add' _ _ := rfl

theorem increasing_to_freeNatural (d : ℕ) :
    BorelReducible IncreasingRelation (FreeShiftRel (d + 2) ℕ) := by
  let e := planarTaggedCoordinates d
  let f (x : Increasing) : FreeArray (d + 2) ℕ :=
    ⟨taggedArray d x ∘ e, free_reindex e (taggedArray_free d x)⟩
  have cont : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_pi fun a => (continuous_apply (e a)).comp (continuous_taggedArray d)
  exact ⟨f, cont.measurable, fun x y =>
    (taggedArray_commonFuture d x y).trans (commonFuture_reindex e _ _)⟩

theorem freeNatural_to_freeCantor (d : ℕ) :
    BorelReducible (FreeShiftRel d ℕ) (FreeShiftRel d Cantor) := by
  let g (n : ℕ) : Cantor := fun j => decide (n = j)
  have inj : Function.Injective g := by
    intro n m h
    simpa [g, eq_comm] using congrFun h n
  let f (x : FreeArray d ℕ) : FreeArray d Cantor := ⟨g ∘ x.val, fun _ _ eq => x.property
    (funext fun u => inj (congrFun eq u))⟩
  refine ⟨f, (measurable_pi_lambda _ (fun a => (measurable_of_countable g).comp
    ((measurable_pi_apply a).comp measurable_subtype_coe))).subtype_mk, fun x y => ?_⟩
  constructor
  · rintro ⟨a, b, eq⟩
    exact ⟨a, b, funext fun u => congrArg g (congrFun eq u)⟩
  · rintro ⟨a, b, eq⟩
    exact ⟨a, b, funext fun u => inj (congrFun eq u)⟩

/-- The label records the site and reads a bit of the row indexed by its second coordinate. -/
noncomputable def planarE1Point (x : ℕ → Cantor) : Increasing :=
  ⟨fun n => 2 * n + (if x (siteEquiv.symm n).2 (bitSchedule (siteEquiv.symm n).1) then 1 else 0), by
    intro i j hij
    dsimp only
    split <;> split <;> omega⟩

theorem planarE1Point_label (x : ℕ → Cantor) (v : ℕ × ℕ) :
    planarLabel (planarE1Point x) v = 2 * siteIndex v + (if x v.2 (bitSchedule v.1) then 1 else 0) := by
  change 2 * siteEquiv v + (if x (siteEquiv.symm (siteEquiv v)).2 (bitSchedule (siteEquiv.symm (siteEquiv v)).1) then 1 else 0) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem E1_to_increasing : BorelReducible E1 IncreasingRelation := by
  have cont : Continuous planarE1Point := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology : Continuous (fun b : Bool => 2 * n + (if b then 1 else 0))).comp
      ((continuous_apply (bitSchedule (siteEquiv.symm n).1)).comp (continuous_apply (siteEquiv.symm n).2))
  refine ⟨planarE1Point, cont.measurable, fun x y => ?_⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(0,n), (0,n), fun v => ?_⟩
    rw [planarE1Point_label, planarE1Point_label]
    have he := hn (v.2 + n) (Nat.le_add_left n v.2)
    change x (v + (0, n)).2 = y (v + (0, n)).2 at he
    rw [he]
  · rintro ⟨a, b, h⟩
    have same : a = b := by
      have e := h 0
      simp only [zero_add, planarE1Point_label] at e
      apply siteIndex_injective
      split at e <;> split at e <;> omega
    subst b
    refine ⟨a.2, fun row hr => ?_⟩
    funext j
    obtain ⟨n, hn, hs⟩ := bitSchedule_unbounded j a.1
    have eq := h (n - a.1, row - a.2)
    have v : (n - a.1, row - a.2) + a = (n,row) := Prod.ext
      (Nat.sub_add_cancel hn) (Nat.sub_add_cancel hr)
    rw [v, planarE1Point_label, planarE1Point_label, hs] at eq
    cases ex : x row j <;> cases ey : y row j <;> simp_all

theorem increasing_to_benchmarked (R : BenchmarkedShift) : BorelReducible IncreasingRelation R.rel := by
  cases R with
  | triangular => exact increasing_borelReducible_planar
  | natural d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact (increasing_to_freeNatural r).trans (borelReducible_from_subtype _ _)
  | cantor d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact ((increasing_to_freeNatural r).trans (freeNatural_to_freeCantor _)).trans
      (borelReducible_from_subtype _ _)
  | binary d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
    exact (increasing_borelReducible_binaryFree r).trans (borelReducible_from_subtype _ _)
  | naturalFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact increasing_to_freeNatural r
  | cantorFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact (increasing_to_freeNatural r).trans (freeNatural_to_freeCantor _)
  | binaryFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
    exact increasing_borelReducible_binaryFree r

theorem E1_strict_benchmarked (R : BenchmarkedShift) : BorelStrict E1 R.rel :=
  ⟨E1_to_increasing.trans (increasing_to_benchmarked R), fun h =>
    not_hypersmooth_increasingRelation (bench_hypersmooth_iff_borelReducible_E1.mpr
      ((increasing_to_benchmarked R).trans h))⟩

theorem benchmarked_to_cantor (R : BenchmarkedShift) : ∃ d, BorelReducible R.rel (ShiftRel d Cantor) := by
  cases R with
  | triangular =>
    have back : BorelReducible PlanarRelation IncreasingRelation := by
      refine ⟨planarRead, continuous_planarRead.measurable, fun x y => ?_⟩
      have e := increasingRelation_iff_planarRelation (planarRead x) (planarRead y)
      simpa only [planarPoint_planarRead] using e.symm
    exact ⟨2, (back.trans ((increasing_to_freeNatural 0).trans (borelReducible_from_subtype _ _))).trans
      (shiftRel_nat_to_cantor 2)⟩
  | natural d _ => exact ⟨d, shiftRel_nat_to_cantor d⟩
  | cantor d _ => exact ⟨d, ⟨id, measurable_id, fun _ _ => Iff.rfl⟩⟩
  | binary d _ => exact ⟨d, (shiftRel_bool_to_nat d).trans (shiftRel_nat_to_cantor d)⟩
  | naturalFree d _ => exact ⟨d, (borelReducible_from_subtype _ _).trans (shiftRel_nat_to_cantor d)⟩
  | cantorFree d _ => exact ⟨d, borelReducible_from_subtype
      {x : Quadrant d → Cantor | HasFreeTranslates x} (ShiftRel d Cantor)⟩
  | binaryFree d _ => exact ⟨d, (borelReducible_from_subtype _ _).trans
      ((shiftRel_bool_to_nat d).trans (shiftRel_nat_to_cantor d))⟩

theorem E3_not_borelReducible_benchmarked (R : BenchmarkedShift) : ¬ BorelReducible E3 R.rel := by
  obtain ⟨d, h⟩ := benchmarked_to_cantor R
  exact fun g => bench_e3_not_borelReducible_shift d (g.trans h)

theorem E3_to_E1Power : BorelReducible E3 (PowerRel (ι := ℕ) E1) := by
  let f (x : ℕ → Cantor) (i j : ℕ) : Cantor := fun _ => x i j
  refine ⟨f, measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    measurable_pi_lambda _ (fun _ => (measurable_pi_apply j).comp (measurable_pi_apply i)))), ?_⟩
  intro x y
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, fun j hj => funext fun _ => hn j hj⟩
  · intro h i
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, fun j hj => congrFun (hn j hj) 0⟩

end HypersmoothCounterexamples.Comparisons
