import ComparisonProof.BenchPlanarMarkerFusion
import ComparisonProof.BenchInvariantCover
import ComparisonProof.BenchObservationColors
import ComparisonProof.BenchRankOneLag
import ComparisonProof.BenchPlanarBasics

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

open Filter Function

/-- Exact Borel synchronization of crops in free finite-alphabet planes. -/
def FreeFinitePlanarCrops : Prop :=
  ∀ m : ℕ, ∃ C : ℕ → FreeArray 2 (Fin m → Bool) → Quadrant 2,
    (∀ n, Measurable (C n)) ∧
    ∀ x y : FreeArray 2 (Fin m → Bool), FreeShiftRel 2 (Fin m → Bool) x y →
      ∀ᶠ n in atTop, forward (C n x) x.val = forward (C n y) y.val

theorem bench_hypersmooth_of_planar_observations_of_free_crops
    (hFreeCrops : FreeFinitePlanarCrops)
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (φ : ℕ → X → Quadrant 2 → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hequiv : ∀ (i : ℕ) (a : Quadrant 2) (x : X),
      φ i (a +ᵥ x) = forward a (φ i x))
    (hperiod : ∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) :
    Hypersmooth (ActionRel (d := 2) (X := X)) := by
  apply hypersmooth_of_observationRankStrata φ hφ hequiv
  intro N P
  let S := observationRankStratum φ N P
  letI : StandardBorelSpace S := (measurableSet_observationRankStratum φ hφ N P).standardBorel
  have hInv (a : Quadrant 2) (x : S) : a +ᵥ x.val ∈ S :=
    (observationRankStratum_invariant φ hequiv N P x.val (a +ᵥ x.val)
      (bench_actionRel_translate a x.val)).mp x.property
  letI : AddAction (Quadrant 2) S :=
    { vadd := fun a x => ⟨a +ᵥ x.val,hInv a x⟩
      zero_vadd := fun x => Subtype.ext (zero_vadd (Quadrant 2) x.val)
      add_vadd := fun a b x => Subtype.ext (add_vadd a b x.val) }
  have hAction (a : Quadrant 2) (x : S) : (a +ᵥ x).val = a +ᵥ x.val := rfl
  have hRestrict : ∀ x y : S, ActionRel (d := 2) x.val y.val ↔ ActionRel (d := 2) x y := by
    intro x y
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,Subtype.ext h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,congrArg Subtype.val h⟩
  apply hypersmooth_of_borelReducible (D := ActionRel (d := 2) (X := S))
    (⟨id,measurable_id,hRestrict⟩ : BorelReducible _ _)
  have hTS (a : Quadrant 2) : Measurable (fun x : S => a +ᵥ x) :=
    ((hT a).comp measurable_subtype_coe).subtype_mk
  let A := Fin (N+1) → Bool
  let name (x : S) : PeriodStratum 2 A P := ⟨observationPrefix φ N x.val,
    (periodGroup_eq_iff_stratum P _).mp x.property.1⟩
  have hn : Measurable name :=
    ((measurable_observationPrefix φ hφ N).comp measurable_subtype_coe).subtype_mk
  have hCrop (x y : S) (a b : Quadrant 2) (h : a +ᵥ x = b +ᵥ y) :
      forward a (name x).val = forward b (name y).val := by
    change forward a (observationPrefix φ N x.val) = forward b (observationPrefix φ N y.val)
    rw [← observationPrefix_covariant φ hequiv, ← observationPrefix_covariant φ hequiv]
    rw [← hAction a x, ← hAction b y, h]
  by_cases hP : P = ⊥
  · let freeName (x : S) : FreeArray 2 A := ⟨(name x).val,
      (periodGroup_eq_bot_iff _).mp (x.property.1.trans hP)⟩
    have hf : Measurable freeName := (measurable_subtype_coe.comp hn).subtype_mk
    obtain ⟨C,hC,hSync⟩ := hFreeCrops (N+1)
    let p (n : ℕ) (x : S) := integralSite (C n (freeName x))
    refine bench_hypersmooth_of_planar_alignment hTS ⊥ (AddMonoidHom.id _)
      (fun v => by simp) ?_ p (fun n => (measurable_of_countable integralSite).comp ((hC n).comp hf)) ?_
    · intro r
      refine ⟨1,fun _ => 0,measurable_const,fun x y a b ha hb he h hne => ?_⟩
      exact (hne ((signedCrop_eq_zero_iff a b).mp h)).elim
    · intro x y a b he
      filter_upwards [hSync (freeName x) (freeName y) ⟨a,b,hCrop x y a b he⟩] with n h
      let c := C n (freeName x)
      let d := C n (freeName y)
      have hcd : forward c (name x).val = forward d (name y).val := h
      have e : forward (c+b) (name y).val = forward (a+d) (name y).val := calc
        _ = forward c (forward b (name y).val) := (quadrantForward_add _ _ _).symm
        _ = forward c (forward a (name x).val) := congrArg (forward c) (hCrop x y a b he).symm
        _ = forward a (forward c (name x).val) := by
          rw [quadrantForward_add,quadrantForward_add,add_comm c a]
        _ = forward a (forward d (name y).val) := congrArg (forward a) hcd
        _ = _ := quadrantForward_add _ _ _
      have eh := (freeName y).property e
      change integralSite c - integralSite d = cropDifference a b
      exact (signedCrop_eq_iff_add c d a b).mpr eh
  · obtain ⟨proj,hKer,hProj⟩ := exists_periodSaturationProjection P
    have hr : periodQuotientRank 2 P ≤ 1 := by
      have := periodQuotientRank_lt_of_ne_bot 2 P hP
      omega
    obtain ⟨p,hp,hSync⟩ := exists_lowRankSaturatedPotentials A P hr proj
      (fun z hz => (hKer z).mpr hz)
    have hPalette := boundedObservationColors (X := S) (periodRationalSaturation P) (fun i x => φ i x.val)
        (fun i => (hφ i).comp measurable_subtype_coe) (fun i a x => hequiv i a x.val)
        (fun x v hv i => observationRankStratum_torsion φ x.property hv i)
        (fun x v => hperiod x.val v)
    exact bench_hypersmooth_of_planar_alignment hTS (periodRationalSaturation P) proj hProj
      hPalette (fun n x => p n (name x)) (fun n => (hp n).comp hn) (fun x y a b he =>
        eventually_atTop.mpr (hSync (name x) (name y) a b (hCrop x y a b he)))

end HypersmoothCounterexamples.Comparisons
