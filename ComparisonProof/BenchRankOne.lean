import ComparisonProof.BenchPlanarCode
import ComparisonProof.BenchActionJumps

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private abbrev ResidualPred (d : ℕ) (x : Quadrant d → Bool) : Prop :=
  HasFreeTranslates x ∧ HasResidualDisagreements x

private theorem measurableSet_cofinalLevel {d : ℕ} (c v : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → Bool | HasCofinalLevelDisagreements x c v} := by
  classical
  simp only [HasCofinalLevelDisagreements, IsCofinal, setOf_exists, setOf_forall]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  let p : Quadrant d := fun i => u i + (v i).toNat
  let q : Quadrant d := fun i => u i + (-v i).toNat
  change MeasurableSet ({x : Quadrant d → Bool | x p = x q}ᶜ)
  exact (measurableSet_eq_fun (measurable_pi_apply p) (measurable_pi_apply q)).compl

private theorem measurableSet_residualPred (d : ℕ) :
    MeasurableSet (setOf (ResidualPred d)) := by
  classical
  apply MeasurableSet.inter
  · change MeasurableSet {x : Quadrant d → Bool | HasFreeTranslates x}
    simp only [HasFreeTranslates, Injective, setOf_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, imp_false]
      exact (measurableSet_eq_fun (forward_measurable (A := Bool) a) (forward_measurable b)).compl
  · change MeasurableSet {x : Quadrant d → Bool | HasResidualDisagreements x}
    simp only [HasResidualDisagreements, setOf_forall]
    exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_cofinalLevel c v

private theorem rankOneNormalValue_add {d : ℕ} (c v w : Fin d → ℤ) :
    NormalValue c (v + w) = NormalValue c v + NormalValue c w := by
  simp only [NormalValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem residualPred_forward {d : ℕ} (a : Quadrant d) (x : Quadrant d → Bool)
    (hx : ResidualPred d x) : ResidualPred d (forward a x) := by
  refine ⟨?_, ?_⟩
  · intro b c h
    change forward b (forward a x) = forward c (forward a x) at h
    rw [forward_add_eq, forward_add_eq] at h
    exact add_right_cancel (hx.1 h)
  · intro c hc v hv hv'
    obtain ⟨m, hm⟩ := hx.2 c hc v hv hv'
    refine ⟨m - NormalValue c (integralSite a), fun n => ?_⟩
    obtain ⟨u, hu, hlev, hdis⟩ := hm (n + Finset.univ.sup a)
    have hau : a ≤ u := fun i =>
      (Finset.le_sup (f := a) (Finset.mem_univ i)).trans ((Nat.le_add_left _ _).trans (hu i))
    let b : Quadrant d := u - a
    have heq : b + a = u := by
      funext i
      exact Nat.sub_add_cancel (hau i)
    refine ⟨b, fun i => ?_, ?_, ?_⟩
    · have hi := Finset.le_sup (f := a) (Finset.mem_univ i)
      have hui := hu i
      change n ≤ u i - a i
      omega
    · have hn : NormalValue c (integralSite b) + NormalValue c (integralSite a) = m := by
        rw [← rankOneNormalValue_add, ← integralSite_add, heq]
        exact hlev
      exact eq_sub_of_add_eq hn
    · intro h
      apply hdis
      change x ((fun i => b i + (v i).toNat) + a) =
        x ((fun i => b i + (-v i).toNat) + a) at h
      have hpos : (fun i => b i + (v i).toNat) + a = fun i => u i + (v i).toNat := by
        funext i
        have hh := congrFun heq i
        change b i + (v i).toNat + a i = u i + (v i).toNat
        change b i + a i = u i at hh
        omega
      have hneg : (fun i => b i + (-v i).toNat) + a = fun i => u i + (-v i).toNat := by
        funext i
        have hh := congrFun heq i
        change b i + (-v i).toNat + a i = u i + (-v i).toNat
        change b i + a i = u i at hh
        omega
      simpa only [hpos, hneg] using h

private def plane : Quadrant 2 →+ Quadrant 3 where
  toFun u := ![u 0, u 0, u 1]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl

private def planeInt (v : Fin 2 → ℤ) : Fin 3 → ℤ := ![v 0, v 0, v 1]

private theorem plane_injective : Injective plane := by
  intro a b hab
  funext i
  fin_cases i
  · exact congrFun hab 0
  · exact congrFun hab 2

private def projection : Quadrant 3 →+ ℤ where
  toFun a := (a 0 : ℤ) - (a 1 : ℤ)
  map_zero' := rfl
  map_add' a b := by
    change ((a 0 + b 0 : ℕ) : ℤ) - ((a 1 + b 1 : ℕ) : ℤ) =
      (a 0 - (a 1 : ℤ)) + (b 0 - (b 1 : ℤ))
    push_cast
    ring

private def projectionSection (m : ℤ) : Quadrant 3 := ![m.toNat, (-m).toNat, 0]

private theorem sectionRightInverse : RightInverse projectionSection projection := by
  intro m
  change ((m.toNat : ℕ) : ℤ) - (((-m).toNat : ℕ) : ℤ) = m
  omega

private theorem projection_align (a b : Quadrant 3) (h : projection a = projection b) :
    ∃ u v : Quadrant 2, a + plane u = b + plane v := by
  refine ⟨![b 0, b 2], ![a 0, a 2], funext (fun i => ?_)⟩
  change (a 0 : ℤ) - (a 1 : ℤ) = (b 0 : ℤ) - (b 1 : ℤ) at h
  fin_cases i
  · exact Nat.add_comm _ _
  · change a 1 + b 0 = b 1 + a 0
    omega
  · exact Nat.add_comm _ _

private theorem plane_cofinal (a : Quadrant 3) : ∃ u : Quadrant 2, a ≤ plane u := by
  refine ⟨![max (a 0) (a 1), a 2], fun i => ?_⟩
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact le_rfl

private def normal : Fin 3 → ℤ := ![1, -1, 0]

private theorem normal_eval (v : Fin 3 → ℤ) : NormalValue normal v = v 0 - v 1 := by
  simp [NormalValue, normal, Fin.sum_univ_three, sub_eq_add_neg]

private theorem observation_detects (x : ResidualArray 3) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    ∃ o : Quadrant 3, ¬ IsEventualPeriod (fun u : Quadrant 2 => x.val (o + plane u)) v := by
  have hNormal : TwoSidedNormal normal := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  have hv' : planeInt v ≠ 0 := by
    intro h
    apply hv
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 2
  have hPlane : NormalValue normal (planeInt v) = 0 := by
    rw [normal_eval]
    change v 0 - v 0 = 0
    exact sub_self _
  obtain ⟨m, hm⟩ := x.property.2 normal hNormal (planeInt v) hv' hPlane
  obtain ⟨a, _, ha, _⟩ := hm 0
  let neg : Quadrant 3 := fun i => (-(planeInt v i)).toNat
  let pos : Quadrant 3 := fun i => (planeInt v i).toNat
  refine ⟨a, bench_not_period_of_cofinal_disagrees ?_⟩
  intro n
  let M := Finset.univ.sup a
  obtain ⟨b, hb, hlev, hdis⟩ := hm (n + M)
  have hM (i : Fin 3) : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_univ i)
  let u : Quadrant 2 := ![b 0 - a 0, b 2 - a 2]
  have hb₀ := hb 0
  have hb₁ := hb 1
  have hb₂ := hb 2
  have ha₀ := hM 0
  have ha₁ := hM 1
  have ha₂ := hM 2
  have hline : (b 0 : ℤ) - (b 1 : ℤ) = (a 0 : ℤ) - (a 1 : ℤ) := by
    rw [normal_eval] at ha hlev
    exact hlev.trans ha.symm
  have heq : a + plane u = b := by
    funext i
    fin_cases i
    · change a 0 + (b 0 - a 0) = b 0
      omega
    · change a 1 + (b 0 - a 0) = b 1
      omega
    · change a 2 + (b 2 - a 2) = b 2
      omega
  refine ⟨u, fun i => ?_, ?_⟩
  · fin_cases i
    · change n ≤ b 0 - a 0
      omega
    · change n ≤ b 2 - a 2
      omega
  · change x.val (a + plane (u + (fun i => (v i).toNat))) ≠
      x.val (a + plane (u + (fun i => (-v i).toNat)))
    have hpos : plane (fun i => (v i).toNat) = pos := by funext i; fin_cases i <;> rfl
    have hneg : plane (fun i => (-v i).toNat) = neg := by funext i; fin_cases i <;> rfl
    rw [map_add, map_add, ← add_assoc, ← add_assoc, heq, hpos, hneg]
    exact hdis

theorem bench_residualThree_to_rankOneJump (hplanar : PlanarObservationCriterion) :
    BorelReducible (ResidualRel 3) (BernoulliJump (G := ℤ) E1) := by
  let P := ResidualPred 3
  letI : StandardBorelSpace (ResidualArray 3) := (measurableSet_residualPred 3).standardBorel
  letI := bench_subtypeShiftAction P residualPred_forward plane
  obtain ⟨o, ho⟩ := exists_surjective_nat (Quadrant 3)
  let obs (i : ℕ) (x : ResidualArray 3) (u : Quadrant 2) : Bool := x.val (o i + plane u)
  have hobsM (i : ℕ) : Measurable (obs i) :=
    measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp measurable_subtype_coe)
  have hobsEq (i : ℕ) (a : Quadrant 2) (x : ResidualArray 3) :
      obs i (a +ᵥ x) = forward a (obs i x) := by
    funext u
    change x.val ((o i + plane u) + plane a) = x.val (o i + plane (u + a))
    rw [map_add, add_assoc]
  have hobsPer (x : ResidualArray 3) (v : Fin 2 → ℤ)
      (h : ∀ i, IsEventualPeriod (obs i x) v) : v = 0 := by
    by_contra hv
    obtain ⟨a, ha⟩ := observation_detects x hv
    obtain ⟨i, rfl⟩ := ho a
    exact ha (h i)
  have hHyp := hplanar (ResidualArray 3)
    (bench_subtypeShift_measurable P residualPred_forward plane)
    (bench_subtypeShift_free P residualPred_forward plane plane_injective (fun x => x.property.1))
    obs hobsM hobsEq hobsPer
  have hE1 := bench_hypersmooth_iff_borelReducible_E1.mp hHyp
  letI := bench_subtypeShiftAction P residualPred_forward (AddMonoidHom.id (Quadrant 3))
  have hE1' : BorelReducible (SubactionFuture plane (X := ResidualArray 3)) E1 := hE1
  have hUpper := (bench_quotient_jump_bounds
    (bench_subtypeShift_measurable P residualPred_forward (AddMonoidHom.id (Quadrant 3)))
    plane projection projectionSection sectionRightInverse projection_align plane_cofinal hE1').1
  obtain ⟨f, hf, hr⟩ := hUpper
  refine ⟨f, hf, fun x y => ?_⟩
  exact (bench_subtypeShift_actionRel P residualPred_forward x y).symm.trans (hr x y)

theorem bench_planar_to_rankOneJump :
    BorelReducible (ShiftRel 2 Cantor) (BernoulliJump (G := ℤ) E1) := by
  let X := Quadrant 2 → Cantor
  letI : AddAction (Quadrant 2) X :=
    { vadd := forward
      zero_vadd := quadrantForward_zero
      add_vadd a b x := (forward_add_eq a b x).symm }
  have h : BorelReducible (ShiftRel 2 Cantor) (BernoulliJump (G := Fin 1 → ℤ) E1) :=
    (bench_action_jump_upper (d := 2) (by decide)
      (fun a => forward_measurable (A := Cantor) a)).1
  refine h.trans ⟨fun x i => x (fun _ => i),
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _), ?_⟩
  intro x y
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c 0, fun i => ?_⟩
    have hconstant : (fun _ : Fin 1 => i + c 0) = (fun _ => i) + c := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
      rfl
    change E1 (x (fun _ : Fin 1 => i + c 0)) (y (fun _ : Fin 1 => i))
    rw [hconstant]
    exact hc (fun _ => i)
  · rintro ⟨c, hc⟩
    refine ⟨fun _ => c, fun i => ?_⟩
    have heq (a : Fin 1 → ℤ) : (fun _ : Fin 1 => a 0) = a := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
    have h := hc (i 0)
    change E1 (x (fun _ : Fin 1 => i 0 + c)) (y (fun _ : Fin 1 => i 0)) at h
    change E1 (x (i + (fun _ : Fin 1 => c))) (y i)
    exact (heq (i + (fun _ : Fin 1 => c))) ▸ ((heq i) ▸ h)

theorem bench_binaryThreeRankOneJump (hplanar : PlanarObservationCriterion)
    (hDecomp : BorelReducible (ShiftRel 3 Bool) (SumRel (ShiftRel 2 Cantor) (ResidualRel 3))) :
    BorelStrict (ShiftRel 3 Bool) (BernoulliJump (G := ℤ) E1) := by
  refine ⟨hDecomp.trans ((borelReducible_sum_map bench_planar_to_rankOneJump
      (bench_residualThree_to_rankOneJump hplanar)).trans bench_sumRankOneJump_to_jump), ?_⟩
  intro h
  exact bench_e3_not_borelReducible_shift 3
    (((bench_E3_borelReducible_bernoulliJump ℤ).trans h).trans
      ((shiftRel_bool_to_nat 3).trans (shiftRel_nat_to_cantor 3)))

end HypersmoothCounterexamples.Comparisons
