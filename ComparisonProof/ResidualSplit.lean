import ComparisonProof.ResidualDefects
import Solutions.ComparisonMissingPlane

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem failedLevel_reduce {D : ℕ} (hD : 2 ≤ D) (L h : Fin D → ℤ)
    (hL : TwoSidedNormal L) (hn : h ≠ 0) :
    BorelReducible (FailedLevelRel L h) (ShiftRel (D - 1) Cantor) := by
  let X := FreeArray D Bool
  letI : StandardBorelSpace X := (measurableSet_hasFreeTranslates (A := Bool)).standardBorel
  letI : AddAction (Quadrant D) X := periodFreeArrayAction D Bool
  let M (x : X) : Set (Quadrant D) := {u | Disagrees x.val h u}
  have hM (u : Quadrant D) : MeasurableSet {x : X | u ∈ M x} :=
    (measurableSet_disagrees h u).preimage measurable_subtype_coe
  have cov (a : Quadrant D) (x : X) : M (a +ᵥ x) = {u | a + u ∈ M x} := by
    ext u
    exact disagrees_forward_iff x.val h u a
  let Y := {x : X // IsCofinal (M x) ∧
    ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}}
  let f (x : FailedLevelArray L h) : Y := ⟨⟨x.val, x.property.1⟩,
    isCofinal_disagrees_of_free x.property.1 hn,
    fun m hm => x.property.2 ⟨m, fun n => by
      obtain ⟨u, hu, hdis, hlevel⟩ := hm n
      exact ⟨u, hu, hlevel, hdis⟩⟩⟩
  have hf : BorelReducible (FailedLevelRel L h) (fun x y : Y => ActionRel (d := D) x.val y.val) := by
    refine ⟨f, measurable_subtype_coe.subtype_mk.subtype_mk, ?_⟩
    intro x y
    constructor
    · rintro ⟨a, b, eq⟩
      exact ⟨a, b, Subtype.ext eq⟩
    · rintro ⟨a, b, eq⟩
      exact ⟨a, b, congrArg Subtype.val eq⟩
  exact hf.trans (missingPlaneReduction D hD X periodFreeArrayAction_measurable
    periodFreeArrayAction_free M hM cov L hL)

theorem residualDisjointSum_proof (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) :=
  residualDisjointSum_of_levelReduction d hd (failedLevel_reduce (by omega))

end HypersmoothCounterexamples.Comparisons
