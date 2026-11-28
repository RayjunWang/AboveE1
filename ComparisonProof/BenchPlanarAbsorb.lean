import ComparisonProof.BenchPlanarCode
import ComparisonProof.PeriodsRank

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private abbrev Array := Quadrant 2 → Cantor

private def BitLayer (i : ℕ) (x : Array) : Quadrant 2 → Bool := fun u => x u i

private theorem layer_measurable (i : ℕ) : Measurable (BitLayer i) :=
  measurable_pi_lambda _ (fun u => (measurable_pi_apply i).comp (measurable_pi_apply u))

private def HasPeriodInEveryLayer (x : Array) (v : Fin 2 → ℤ) : Prop :=
  ∀ i : ℕ, v ∈ periodGroup (BitLayer i x)

private theorem periodInEveryLayer_measurable (v : Fin 2 → ℤ) :
    MeasurableSet {x : Array | HasPeriodInEveryLayer x v} := by
  simp only [HasPeriodInEveryLayer, setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_periodGroup_mem (A := Bool) v).preimage (layer_measurable i)

private theorem periodInEveryLayer_invariant {x y : Array} (h : CommonFuture x y)
    (v : Fin 2 → ℤ) : HasPeriodInEveryLayer x v ↔ HasPeriodInEveryLayer y v := by
  obtain ⟨a, b, hab⟩ := h
  have hl (i : ℕ) : CommonFuture (BitLayer i x) (BitLayer i y) :=
    ⟨a, b, congrArg (BitLayer i) hab⟩
  exact forall_congr' fun i => by rw [periodGroup_eq_of_commonFuture (hl i)]

private def ZeroIntersection (x : Array) : Prop :=
  ∀ v, HasPeriodInEveryLayer x v → v = 0

private theorem zeroIntersection_measurable : MeasurableSet (setOf ZeroIntersection) := by
  classical
  change MeasurableSet {x : Array | ∀ v : Fin 2 → ℤ, HasPeriodInEveryLayer x v → v = 0}
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun v => ?_
  by_cases h : v = 0
  · simp [h]
  · simp only [h, imp_false]
    exact (periodInEveryLayer_measurable v).compl

private theorem zeroIntersection_invariant {x y : Array} (h : CommonFuture x y) :
    ZeroIntersection x ↔ ZeroIntersection y :=
  forall_congr' fun v => imp_congr (periodInEveryLayer_invariant h v) Iff.rfl

private theorem free_measurable : MeasurableSet {x : Array | HasFreeTranslates x} := by
  classical
  simp only [HasFreeTranslates, Injective, setOf_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, imp_false]
    exact (measurableSet_eq_fun (forward_measurable (A := Cantor) a)
      (forward_measurable b)).compl

private theorem hasFree_forward (a : Quadrant 2) {x : Array} (hx : HasFreeTranslates x) :
    HasFreeTranslates (forward a x) := by
  intro b c h
  change forward b (forward a x) = forward c (forward a x) at h
  rw [forward_add_eq, forward_add_eq] at h
  exact add_right_cancel (hx h)

private abbrev AllFree := FreeArray 2 Cantor
private abbrev ZeroPart := {x : Array // HasFreeTranslates x ∧ ZeroIntersection x}
private abbrev NonzeroPart := {x : Array // HasFreeTranslates x ∧ ¬ ZeroIntersection x}

private def onZeroShift (x y : ZeroPart) : Prop := CommonFuture x.val y.val
private def onNonzeroShift (x y : NonzeroPart) : Prop := CommonFuture x.val y.val

private theorem zeroPart_forward (a : Quadrant 2) (x : Array)
    (hx : HasFreeTranslates x ∧ ZeroIntersection x) :
    HasFreeTranslates (forward a x) ∧ ZeroIntersection (forward a x) :=
  ⟨hasFree_forward a hx.1,
    (zeroIntersection_invariant (commonFuture_of_forward a x)).mp hx.2⟩

private def nonzeroForward (a : Quadrant 2) (x : NonzeroPart) : NonzeroPart :=
  ⟨forward a x.val, hasFree_forward a x.property.1,
    fun h => x.property.2 ((zeroIntersection_invariant (commonFuture_of_forward a x.val)).mpr h)⟩

private theorem zeroPart_hypersmooth (hplanar : PlanarObservationCriterion) :
    BorelReducible onZeroShift E1 := by
  let P (x : Array) := HasFreeTranslates x ∧ ZeroIntersection x
  have hm : MeasurableSet (setOf P) := free_measurable.inter zeroIntersection_measurable
  letI : StandardBorelSpace ZeroPart := hm.standardBorel
  let e := AddMonoidHom.id (Quadrant 2)
  letI := bench_subtypeShiftAction P zeroPart_forward e
  let obs (i : ℕ) (x : ZeroPart) := BitLayer i x.val
  have hH := hplanar ZeroPart
    (bench_subtypeShift_measurable P zeroPart_forward e)
    (bench_subtypeShift_free P zeroPart_forward e injective_id (fun x => x.property.1))
    obs (fun i => (layer_measurable i).comp measurable_subtype_coe) (fun _ _ _ => rfl)
    (fun x v h => x.property.2 v (fun i => (bench_eventualPeriod_iff _ _).mp (h i)))
  obtain ⟨f, hf, hr⟩ := bench_hypersmooth_iff_borelReducible_E1.mp hH
  exact ⟨f, hf, fun x y => (bench_subtypeShift_actionRel P zeroPart_forward x y).symm.trans
    (hr x y)⟩

private def plusPart (v : Fin 2 → ℤ) : Quadrant 2 := fun i => (v i).toNat

private theorem parts_equal_imply_period {A : Type*} {x : Quadrant 2 → A} {v : Fin 2 → ℤ}
    (h : forward (plusPart v) x = forward (plusPart (-v)) x) :
    v ∈ periodGroup x := by
  refine ⟨plusPart v, plusPart (-v), h, funext (fun i => ?_)⟩
  change (((v i).toNat : ℕ) : ℤ) - (((-v i).toNat : ℕ) : ℤ) = v i
  omega

private theorem exists_parts_equal_of_period {A : Type*} {x : Quadrant 2 → A}
    {v : Fin 2 → ℤ} (h : v ∈ periodGroup x) :
    ∃ a : Quadrant 2, forward (plusPart v) (forward a x) =
      forward (plusPart (-v)) (forward a x) := by
  obtain ⟨b, c, hb, hc⟩ := h
  let a : Quadrant 2 := b
  let p := plusPart v
  let q := plusPart (-v)
  have hbc : p + c = q + b := by
    funext i
    have e := congrFun hc i
    change (b i : ℤ) - c i = v i at e
    change (v i).toNat + c i = (-v i).toNat + b i
    omega
  refine ⟨a, ?_⟩
  rw [forward_add_eq, forward_add_eq]
  change forward (p + b) x = forward (q + b) x
  rw [← forward_add_eq, hb, forward_add_eq, hbc]

noncomputable section

attribute [local instance] Classical.propDecidable

private def chooseVector : ℕ → Fin 2 → ℤ :=
  Classical.choose (exists_surjective_nat (Fin 2 → ℤ))

private theorem chooseVector_surjective : Surjective chooseVector :=
  Classical.choose_spec (exists_surjective_nat (Fin 2 → ℤ))

private def VectorCandidate (x : NonzeroPart) (n : ℕ) : Prop :=
  chooseVector n ≠ 0 ∧ HasPeriodInEveryLayer x.val (chooseVector n)

private theorem vectorCandidate_exists (x : NonzeroPart) : ∃ n, VectorCandidate x n := by
  have h := x.property.2
  simp only [ZeroIntersection, not_forall] at h
  obtain ⟨v, hp, hv⟩ := h
  obtain ⟨n, rfl⟩ := chooseVector_surjective v
  exact ⟨n, hv, hp⟩

private def nonzeroVector (x : NonzeroPart) : Fin 2 → ℤ :=
  chooseVector (Nat.find (vectorCandidate_exists x))

private theorem nonzeroVector_measurable : Measurable nonzeroVector :=
  (measurable_of_countable chooseVector).comp (measurable_find vectorCandidate_exists
    (fun h => (MeasurableSet.const _).inter
      ((periodInEveryLayer_measurable (chooseVector h)).preimage measurable_subtype_coe)))

private theorem nonzeroVector_invariant {x y : NonzeroPart} (h : onNonzeroShift x y) :
    nonzeroVector x = nonzeroVector y := by
  have heq : VectorCandidate x = VectorCandidate y := by
    funext n
    exact propext (and_congr Iff.rfl (periodInEveryLayer_invariant h _))
  unfold nonzeroVector
  congr 1
  apply le_antisymm
  · apply Nat.find_min' (vectorCandidate_exists x)
    rw [heq]
    exact Nat.find_spec (vectorCandidate_exists y)
  · apply Nat.find_min' (vectorCandidate_exists y)
    rw [← heq]
    exact Nat.find_spec (vectorCandidate_exists x)

private def LayerDisagrees (x : NonzeroPart) (i : ℕ) : Prop :=
  forward (plusPart (nonzeroVector x)) (BitLayer i x.val) ≠
    forward (plusPart (-nonzeroVector x)) (BitLayer i x.val)

private theorem layerDisagrees_exists (x : NonzeroPart) : ∃ i, LayerDisagrees x i := by
  by_contra! h
  have hall : forward (plusPart (nonzeroVector x)) x.val =
      forward (plusPart (-nonzeroVector x)) x.val :=
    funext (fun u => funext (fun i => congrFun (not_not.mp (h i)) u))
  have hn : nonzeroVector x ≠ 0 := (Nat.find_spec (vectorCandidate_exists x)).1
  have hp : plusPart (nonzeroVector x) = plusPart (-nonzeroVector x) := x.property.1 hall
  apply hn
  funext i
  have hpi := congrFun hp i
  change (nonzeroVector x i).toNat = (-nonzeroVector x i).toNat at hpi
  exact (show nonzeroVector x i = 0 by omega)

private def clock (x : NonzeroPart) : ℕ := Nat.find (layerDisagrees_exists x)

private theorem clock_measurable : Measurable clock := by
  refine measurable_find layerDisagrees_exists fun i => ?_
  have hm : Measurable (fun p : (Fin 2 → ℤ) × NonzeroPart =>
      forward (plusPart p.1) (BitLayer i p.2.val)) := by
    refine measurable_from_prod_countable_right ?_
    intro v
    exact (forward_measurable (plusPart v)).comp ((layer_measurable i).comp measurable_subtype_coe)
  change MeasurableSet {x | _ ≠ _}
  have hNeg := (measurable_of_countable (fun v : Fin 2 → ℤ => -v)).comp
    nonzeroVector_measurable
  exact (measurableSet_eq_fun (hm.comp (nonzeroVector_measurable.prodMk measurable_id))
    (hm.comp (hNeg.prodMk measurable_id))).compl

private theorem clock_grows (x : NonzeroPart) (n : ℕ) :
    ∃ a : Quadrant 2, ∀ b : Quadrant 2, n ≤ clock (nonzeroForward (a + b) x) := by
  have hv : HasPeriodInEveryLayer x.val (nonzeroVector x) :=
    (Nat.find_spec (vectorCandidate_exists x)).2
  have h (i : Fin n) := exists_parts_equal_of_period (hv i.val)
  choose a ha using h
  let A : Quadrant 2 := fun k => Finset.univ.sup (fun i : Fin n => a i k)
  refine ⟨A, fun b => le_of_not_gt (fun hlt => ?_)⟩
  let z := nonzeroForward (A + b) x
  have hz : nonzeroVector z = nonzeroVector x :=
    nonzeroVector_invariant (commonFuture_symm (commonFuture_of_forward (A+b) x.val))
  let j : Fin n := ⟨clock z, hlt⟩
  have hj (k : Fin 2) : a j k ≤ A k + b k :=
    (Finset.le_sup (f := fun i : Fin n => a i k) (Finset.mem_univ j)).trans
      (Nat.le_add_right _ _)
  let c := A + b - a j
  have hc : c + a j = A + b := funext (fun k => Nat.sub_add_cancel (hj k))
  have hzprop : LayerDisagrees z (clock z) := Nat.find_spec (layerDisagrees_exists z)
  apply hzprop
  change forward (plusPart (nonzeroVector z)) (forward (A+b) (BitLayer j.val x.val)) =
    forward (plusPart (-nonzeroVector z)) (forward (A+b) (BitLayer j.val x.val))
  have align (s : Quadrant 2) :
      forward s (forward (A+b) (BitLayer j.val x.val)) =
        forward c (forward s (forward (a j) (BitLayer j.val x.val))) := by
    simp only [← hc, forward_add_eq]
    rw [add_left_comm s c (a j)]
  rw [hz, align, align, ha j]

private theorem nonzeroPart_absorbs :
    BorelReducible (ProdRel onNonzeroShift E1) (ShiftRel 2 Cantor) := by
  obtain ⟨code, hcode, hcode_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (NonzeroPart × ℕ × (ℕ → Cantor))
  let D (x : NonzeroPart × (ℕ → Cantor)) (a : Quadrant 2) :=
    let z := nonzeroForward a x.1
    (z, clock z, fun j => x.2 (clock z + j))
  let f (x : NonzeroPart × (ℕ → Cantor)) (a : Quadrant 2) := code (D x a)
  have mZ (a : Quadrant 2) : Measurable (fun x : NonzeroPart × (ℕ → Cantor) =>
      nonzeroForward a x.1) :=
    ((forward_measurable a).comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk
  have mN (a : Quadrant 2) : Measurable (fun x : NonzeroPart × (ℕ → Cantor) =>
      clock (nonzeroForward a x.1)) := clock_measurable.comp (mZ a)
  refine ⟨f, measurable_pi_lambda _ (fun a => hcode.comp ?_), ?_⟩
  · refine (mZ a).prodMk ((mN a).prodMk (measurable_pi_lambda _ fun j => ?_))
    have hEval : Measurable (fun p : ℕ × (ℕ → Cantor) => p.2 p.1) :=
      measurable_from_prod_countable_right (fun n => measurable_pi_apply n)
    exact hEval.comp (((mN a).add measurable_const).prodMk measurable_snd)
  intro x y
  constructor
  · rintro ⟨⟨a, b, hab⟩, ⟨n, hn⟩⟩
    let z := nonzeroForward a x.1
    obtain ⟨c, hc⟩ := clock_grows z n
    refine ⟨c+a, c+b, funext (fun u => congrArg code ?_)⟩
    have hState : nonzeroForward (u+(c+a)) x.1 = nonzeroForward (u+(c+b)) y.1 := by
      apply Subtype.ext
      change forward (u+(c+a)) x.1.val = forward (u+(c+b)) y.1.val
      simpa only [forward_add_eq, ← add_assoc] using congrArg (forward (u+c)) hab
    have hxState : nonzeroForward (u+(c+a)) x.1 = nonzeroForward (c+u) z := by
      apply Subtype.ext
      change forward (u+(c+a)) x.1.val = forward (c+u) (forward a x.1.val)
      rw [forward_add_eq]
      congr 1
      ac_rfl
    have hN := hc u
    rw [← hxState] at hN
    change D x (u+(c+a)) = D y (u+(c+b))
    dsimp only [D]
    rw [← hState]
    exact Prod.ext rfl (Prod.ext rfl (funext (fun j => hn _
      (hN.trans (Nat.le_add_right _ _)))))
  · rintro ⟨a, b, hab⟩
    have hD : D x a = D y b := by
      apply hcode_inj
      simpa only [forward, zero_add] using congrFun hab 0
    have hZ := congrArg Prod.fst hD
    refine ⟨⟨a,b,congrArg Subtype.val hZ⟩, clock (nonzeroForward a x.1), fun n hn => ?_⟩
    have hh := congrFun (congrArg (fun p => p.2.2) hD)
      (n - clock (nonzeroForward a x.1))
    change x.2 (clock (nonzeroForward a x.1) + _) =
      y.2 (clock (nonzeroForward b y.1) + _) at hh
    rw [← show nonzeroForward a x.1 = nonzeroForward b y.1 from hZ] at hh
    simpa only [Nat.add_sub_of_le hn] using hh

theorem bench_planarCantorAbsorption (hplanar : PlanarObservationCriterion) :
    BorelEquiv (ProdRel (ShiftRel 2 Cantor) E1) (ShiftRel 2 Cantor) := by
  classical
  constructor
  · apply (borelReducible_product_left E1 ((freeReplacement_proof Cantor).1 2 (by omega))).trans
    have hl := (borelReducible_product_left E1 (zeroPart_hypersmooth hplanar)).trans
      (bench_E1_square_to_E1.trans bench_E1_to_planarShift)
    let g (x : AllFree × (ℕ → Cantor)) : (ZeroPart × (ℕ → Cantor)) ⊕
        (NonzeroPart × (ℕ → Cantor)) :=
      if h : ZeroIntersection x.1.val then Sum.inl (⟨x.1.val, x.1.property, h⟩,x.2)
      else Sum.inr (⟨x.1.val, x.1.property, h⟩,x.2)
    have hg : Measurable g := by
      let S : Set (AllFree × (ℕ → Cantor)) := {x | ZeroIntersection x.1.val}
      let f (x : S) : (ZeroPart × (ℕ → Cantor)) ⊕ (NonzeroPart × (ℕ → Cantor)) :=
        Sum.inl (⟨x.val.1.val, x.val.1.property, x.property⟩, x.val.2)
      let h (x : ↑(Sᶜ)) : (ZeroPart × (ℕ → Cantor)) ⊕ (NonzeroPart × (ℕ → Cantor)) :=
        Sum.inr (⟨x.val.1.val, x.val.1.property, x.property⟩, x.val.2)
      change Measurable (fun x => if hx : x ∈ S then f ⟨x, hx⟩ else h ⟨x, hx⟩)
      apply Measurable.dite (s := S)
      · exact measurable_inl.comp (((measurable_subtype_coe.comp
          (measurable_fst.comp measurable_subtype_coe)).subtype_mk).prodMk
            (measurable_snd.comp measurable_subtype_coe))
      · exact measurable_inr.comp (((measurable_subtype_coe.comp
          (measurable_fst.comp measurable_subtype_coe)).subtype_mk).prodMk
            (measurable_snd.comp measurable_subtype_coe))
      · exact zeroIntersection_measurable.preimage (measurable_subtype_coe.comp measurable_fst)
    have hSplit : BorelReducible (ProdRel (FreeShiftRel 2 Cantor) E1)
        (SumRel (ProdRel onZeroShift E1) (ProdRel onNonzeroShift E1)) := by
      refine ⟨g, hg, fun x y => ?_⟩
      by_cases hx : ZeroIntersection x.1.val <;> by_cases hy : ZeroIntersection y.1.val
      · simp only [g, dif_pos hx, dif_pos hy]
        rfl
      · simpa only [g, dif_pos hx, dif_neg hy, SumRel, iff_false] using
          (fun h : ProdRel (FreeShiftRel 2 Cantor) E1 x y =>
            hy ((zeroIntersection_invariant h.1).mp hx))
      · simpa only [g, dif_neg hx, dif_pos hy, SumRel, iff_false] using
          (fun h : ProdRel (FreeShiftRel 2 Cantor) E1 x y =>
            hx ((zeroIntersection_invariant h.1).mpr hy))
      · simp only [g, dif_neg hx, dif_neg hy]
        rfl
    exact hSplit.trans ((borelReducible_sum_map hl nonzeroPart_absorbs).trans
      (bench_sumShift_to_shift 2))
  · exact borelReducible_to_product_left _ E1 (fun _ _ => false)
      (bench_eventualEq_equivalence.refl _)

end

end HypersmoothCounterexamples.Comparisons
