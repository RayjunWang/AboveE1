import ComparisonProof.BenchPlanarTrajectory

set_option autoImplicit false

open Function

namespace HypersmoothCounterexamples.Comparisons.PlanarTrajectory

variable {X : Type*} [AddAction (Quadrant 2) X] (D : PlanarTrajectory X)

noncomputable def translatedCenter (n : ℕ) (y : X) (Δ : PlaneLattice) : PlaneLattice :=
  integralSite (D.cropStep n y) + (integralSite (D.pos n y) + Δ)

noncomputable def translatedMarker (n : ℕ) (y : X) (Δ : PlaneLattice) : PlaneLattice :=
  integralSite (D.pos (n+1) y) + Δ

theorem translatedCenter_eq (n : ℕ) (y : X) (Δ : PlaneLattice) :
    D.translatedCenter n y Δ = integralSite (D.chart (n+1) y) + D.offset n y + Δ := by
  unfold translatedCenter offset
  rw [← D.cropStep_add n y, integralSite_add]
  abel

theorem translatedMarker_eq (n : ℕ) (y : X) (Δ : PlaneLattice) :
    D.translatedMarker n y Δ = D.marked n y + (integralSite (D.pos n y) + Δ) := by
  rw [translatedMarker, D.pos_succ_integral n y]
  abel

theorem translatedMarker_near (n : ℕ) (y : X) (Δ : PlaneLattice) :
    rectDist (D.translatedCenter n y Δ) (D.translatedMarker n y Δ) ≤ D.radius n := by
  rw [translatedCenter, translatedMarker_eq, rectDist_add_right]
  exact (D.marked_spec n y).1

/-- A large step puts the whole determining window in the common future
of the two charts. Its marker can then be computed in the other chart. -/
theorem transfer_chart (n : ℕ) {x y : X} {a b : Quadrant 2}
    (hab : a +ᵥ x = b +ᵥ y)
    (hDeep : ∀ i, b i + (D.limit n + 1)*D.radius n ≤ D.cropStep n y i) :
    let Δ := cropDifference a b
    HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n)
      x (D.translatedCenter n y Δ) (D.translatedMarker n y Δ) ∧
      D.state (n+1) y = planarSite (D.translatedMarker n y Δ) +ᵥ x := by
  let Δ := cropDifference a b
  let p := D.cropStep n y
  let t := integralSite (D.pos n y) + Δ
  let q := planarSite (integralSite p + t)
  let R := (D.limit n+1)*D.radius n
  have hWindow (u : PlaneLattice) (hu : rectDist (integralSite p) u ≤ R) :
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ (u+t) i) ∧
        planarSite u +ᵥ D.state n y = planarSite (u+t) +ᵥ x := by
    have hPos (i : Fin 2) : (b i : ℤ) ≤ u i := by
      have h := abs_le.mp (rectDist_le.mp hu i)
      have hi := hDeep i
      change (b i + R : ℕ) ≤ p i at hi
      change - (R : ℤ) ≤ (p i : ℤ) - u i ∧ (p i : ℤ) - u i ≤ R at h
      omega
    have hU (i : Fin 2) : 0 ≤ u i := (Int.natCast_nonneg _).trans (hPos i)
    let v : Quadrant 2 := planarSite u + D.pos n y - b
    have hB : v+b = planarSite u + D.pos n y := by
      funext i
      have hb := hPos i
      have hUi : (planarSite u i : ℤ) = u i := Int.toNat_of_nonneg (hU i)
      change (planarSite u i + D.pos n y i - b i) + b i = planarSite u i + D.pos n y i
      omega
    have hA : integralSite (v+a) = u+t := by
      have hv := congrArg integralSite hB
      rw [integralSite_add, integralSite_add, integralSite_planarSite hU] at hv
      change integralSite (v+a) = u + (integralSite (D.pos n y) +
        (integralSite a - integralSite b))
      rw [integralSite_add]
      calc
        _ = (integralSite v + integralSite b) + integralSite a - integralSite b := by abel
        _ = _ := by rw [hv]; abel
    have hUT (i : Fin 2) : 0 ≤ (u+t) i := by rw [← hA]; exact Int.natCast_nonneg _
    refine ⟨hU,hUT,?_⟩
    have heq : planarSite (u+t) = v+a := by rw [← hA, planarSite_integralSite]
    rw [state, ← add_vadd, ← hB, add_vadd, heq, add_vadd, hab]
  have hpq : integralSite p+t = integralSite q :=
    (integralSite_planarSite (hWindow (integralSite p) (by simp)).2.1).symm
  have hLocal (u : PlaneLattice) (hu : rectDist (integralSite p) u ≤ R) :
      (PlanarActive D.subgroup (integralSite p) u ↔ PlanarActive D.subgroup (integralSite q) (u+t)) ∧
      D.palette n (planarSite u +ᵥ D.state n y) = D.palette n (planarSite (u+t) +ᵥ x) := by
    obtain ⟨hU,hUT,hState⟩ := hWindow u hu
    have heq : (u+t)-integralSite q = u-integralSite p := by rw [← hpq]; abel
    exact ⟨⟨fun hu => ⟨hUT, heq ▸ hu.2⟩, fun hu => ⟨hU, heq.symm ▸ hu.2⟩⟩,
      congrArg (D.palette n) hState⟩
  have hChoice := selectedPlanarSite_translate D.subgroup (D.palette n) (D.radius n) (D.limit n)
    (D.inPalette n) hpq hLocal
  have heq : D.translatedMarker n y Δ =
      selectedPlanarSite D.subgroup (D.palette n) (D.radius n) (D.limit n) (D.inPalette n) x q := by
    rw [D.translatedMarker_eq]
    exact hChoice
  refine ⟨?_,?_⟩
  · have hQ : D.translatedCenter n y Δ = integralSite q := hpq
    rw [hQ, heq]
    exact (selectedPlanarSite_spec _ _ _ _ _ _ _).2
  · rw [D.state_succ n y, D.translatedMarker_eq]
    exact (hWindow (D.marked n y) ((D.marked_spec n y).1.trans
      (by dsimp [R]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))).2.2

/-- Marker decisions depend on the coset and its labels, so changing the
center within the same coset preserves marker membership. -/
theorem marker_change_center {n : ℕ} {x : X} {p q u : PlaneLattice}
    (h : q-p ∈ D.subgroup) :
    HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n) x p u ↔
      HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n) x q u := by
  have he : PlanarActive D.subgroup p = PlanarActive D.subgroup q := by
    funext a
    apply propext
    refine and_congr Iff.rfl ⟨fun hp => ?_,fun hq => ?_⟩
    · have heq : a-q = (a-p)-(q-p) := by abel
      rw [heq]
      exact D.subgroup.sub_mem hp h
    · have heq : a-p = (a-q)+(q-p) := by abel
      rw [heq]
      exact D.subgroup.add_mem hq h
  unfold HasPlanarMarker
  rw [he]

end HypersmoothCounterexamples.Comparisons.PlanarTrajectory
