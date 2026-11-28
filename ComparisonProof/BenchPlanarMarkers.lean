import ComparisonProof.BenchGreedyMarkers
import ComparisonProof.PeriodsBasic

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

abbrev PlaneLattice := Fin 2 → ℤ

def rectDist (u v : PlaneLattice) : ℕ :=
  max (Int.natAbs (u 0 - v 0)) (Int.natAbs (u 1 - v 1))

theorem rectDist_le {u v : PlaneLattice} {r : ℕ} :
    rectDist u v ≤ r ↔ ∀ i, |u i - v i| ≤ (r : ℤ) := by
  have he (x : ℤ) : x.natAbs ≤ r ↔ |x| ≤ (r : ℤ) := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  constructor
  · intro h i
    have h₀ : Int.natAbs (u 0 - v 0) ≤ r := (le_max_left _ _).trans h
    have h₁ : Int.natAbs (u 1 - v 1) ≤ r := (le_max_right _ _).trans h
    fin_cases i
    · exact (he _).mp h₀
    · exact (he _).mp h₁
  · intro h
    exact max_le ((he _).mpr (h 0)) ((he _).mpr (h 1))

@[simp] theorem rectDist_self (u : PlaneLattice) : rectDist u u = 0 := by simp [rectDist]

theorem rectDist_symm (u v : PlaneLattice) : rectDist u v = rectDist v u := by
  apply Nat.le_antisymm
  · exact rectDist_le.mpr (fun i => by rw [abs_sub_comm]; exact rectDist_le.mp le_rfl i)
  · exact rectDist_le.mpr (fun i => by rw [abs_sub_comm]; exact rectDist_le.mp le_rfl i)

theorem rectDist_triangle (u v w : PlaneLattice) :
    rectDist u w ≤ rectDist u v + rectDist v w := by
  apply rectDist_le.mpr
  intro i
  rw [show u i - w i = (u i - v i) + (v i - w i) by abel, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (rectDist_le.mp le_rfl i) (rectDist_le.mp le_rfl i))

theorem rectDist_add_right (u v t : PlaneLattice) : rectDist (u+t) (v+t) = rectDist u v := by
  simp [rectDist, Pi.add_apply]

def planarSite (u : PlaneLattice) : Quadrant 2 := fun i => (u i).toNat

theorem integralSite_planarSite {u : PlaneLattice} (hu : ∀ i, 0 ≤ u i) :
    integralSite (planarSite u) = u :=
  funext fun i => Int.toNat_of_nonneg (hu i)

@[simp] theorem planarSite_integralSite (u : Quadrant 2) : planarSite (integralSite u) = u :=
  funext fun _ => Int.toNat_natCast _

def PlanarActive (Λ : AddSubgroup PlaneLattice) (p u : PlaneLattice) : Prop :=
  (∀ i, 0 ≤ u i) ∧ u - p ∈ Λ

section Marker

variable {X : Type*} [AddAction (Quadrant 2) X]
variable (Λ : AddSubgroup PlaneLattice)
variable (color : X → ℕ) (r m : ℕ)

def HasPlanarMarker (x : X) (p u : PlaneLattice) : Prop :=
  greedyMarker (PlanarActive Λ p) (fun v w => v ≠ w ∧ rectDist v w ≤ r)
    (fun v => color (planarSite v +ᵥ x)) m u

theorem planarMarker_active {x : X} {p u : PlaneLattice}
    (h : HasPlanarMarker Λ color r m x p u) : PlanarActive Λ p u :=
  greedyMarker_active _ _ _ h

theorem planarMarker_measurable [MeasurableSpace X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x)) (hC : Measurable color)
    (p u : PlaneLattice) : MeasurableSet {x | HasPlanarMarker Λ color r m x p u} :=
  greedyMarker_measurable _ _ _ (fun i => hC.comp (hT (planarSite i))) m u

theorem planarMarker_nearby (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) :
    ∃ u : PlaneLattice, rectDist (integralSite p) u ≤ r ∧
      HasPlanarMarker Λ color r m x (integralSite p) u := by
  have hp : PlanarActive Λ (integralSite p) (integralSite p) :=
    ⟨fun _ => Int.natCast_nonneg _, by rw [sub_self]; exact Λ.zero_mem⟩
  obtain h | ⟨u,hu,hum⟩ := greedyMarker_dominate _ (fun v w => v ≠ w ∧ rectDist v w ≤ r)
    (fun v => color (planarSite v +ᵥ x)) hp (hC (planarSite (integralSite p) +ᵥ x))
  · exact ⟨integralSite p, by simp, h⟩
  · exact ⟨u,hu.2,hum⟩

theorem planarMarker_separation
    (hProper : ∀ x y : X, ∀ a b : Quadrant 2,
      (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
      a +ᵥ x = b +ᵥ y → cropDifference a b ∈ Λ → a ≠ b → color x ≠ color y)
    {x : X} {p u v : PlaneLattice} (hu : HasPlanarMarker Λ color r m x p u)
    (hv : HasPlanarMarker Λ color r m x p v) (hn : u ≠ v) : r < rectDist u v := by
  have hProper' (u v : PlaneLattice) (hu : PlanarActive Λ p u) (hv : PlanarActive Λ p v)
      (had : u ≠ v ∧ rectDist u v ≤ r) : color (planarSite u +ᵥ x) ≠ color (planarSite v +ᵥ x) := by
    let a : Quadrant 2 := fun i => max (planarSite u i) (planarSite v i) - planarSite u i
    let b : Quadrant 2 := fun i => max (planarSite u i) (planarSite v i) - planarSite v i
    have ha (i : Fin 2) : a i + planarSite u i = max (planarSite u i) (planarSite v i) :=
      Nat.sub_add_cancel (le_max_left _ _)
    have hb (i : Fin 2) : b i + planarSite v i = max (planarSite u i) (planarSite v i) :=
      Nat.sub_add_cancel (le_max_right _ _)
    have hui (i : Fin 2) : (planarSite u i : ℤ) = u i := Int.toNat_of_nonneg (hu.1 i)
    have hvi (i : Fin 2) : (planarSite v i : ℤ) = v i := Int.toNat_of_nonneg (hv.1 i)
    have hD (i : Fin 2) := abs_le.mp (rectDist_le.mp had.2 i)
    have hMax : a + planarSite u = b + planarSite v :=
      funext fun i => (ha i).trans (hb i).symm
    refine hProper _ _ a b (fun i => ?_) (fun i => ?_)
      (by rw [← add_vadd, ← add_vadd, hMax]) ?_ ?_
    · have hi := hD i
      have uI := hui i
      have vI := hvi i
      change max (planarSite u i) (planarSite v i) - planarSite u i ≤ r
      omega
    · have hi := hD i
      have uI := hui i
      have vI := hvi i
      change max (planarSite u i) (planarSite v i) - planarSite v i ≤ r
      omega
    · have heq : cropDifference a b = (v-p) - (u-p) := by
        funext i
        have h := congrFun hMax i
        change a i + planarSite u i = b i + planarSite v i at h
        have uI := hui i
        have vI := hvi i
        change (a i : ℤ) - b i = (v i-p i) - (u i-p i)
        omega
      rw [heq]
      exact Λ.sub_mem hv.2 hu.2
    · intro heq
      apply had.1
      rw [heq] at hMax
      have hN := add_left_cancel hMax
      exact (integralSite_planarSite hu.1).symm.trans
        ((congrArg integralSite hN).trans (integralSite_planarSite hv.1))
  apply lt_of_not_ge
  intro h
  exact greedyMarker_separated _ _ _ (fun v w hvw => ⟨hvw.1.symm,
    rectDist_symm v w ▸ hvw.2⟩) hProper' hu hv ⟨hn,h⟩

theorem planarMarker_local {x y : X} {p q t u : PlaneLattice}
    (hLocal : ∀ v, rectDist p v ≤ (m+1)*r →
      (PlanarActive Λ p v ↔ PlanarActive Λ q (v+t)) ∧
      color (planarSite v +ᵥ x) = color (planarSite (v+t) +ᵥ y))
    (hu : rectDist p u ≤ r) :
    (HasPlanarMarker Λ color r m x p u ↔ HasPlanarMarker Λ color r m y q (u+t)) := by
  have hLocal' (v : PlaneLattice) (hv : rectDist u v ≤ m*r) :=
    hLocal v ((rectDist_triangle p u v).trans (by rw [Nat.succ_mul]; omega))
  apply (greedyMarker_local rectDist rectDist_self rectDist_triangle r m u hLocal').trans
  apply greedyMarker_transport (Equiv.addRight t)
  · exact fun _ => Iff.rfl
  · intro a b
    change (a ≠ b ∧ rectDist a b ≤ r) ↔ (a+t ≠ b+t ∧ rectDist (a+t) (b+t) ≤ r)
    rw [rectDist_add_right]
    exact and_congr (not_congr
      (show a = b ↔ a+t = b+t from ⟨fun h => by rw [h], add_right_cancel⟩)) Iff.rfl
  · exact fun _ => rfl

end Marker

section Select

variable {X : Type*} [AddAction (Quadrant 2) X]
variable (Λ : AddSubgroup PlaneLattice) (color : X → ℕ) (r m : ℕ)

private noncomputable def planeEnum : ℕ → PlaneLattice :=
  Classical.choose (exists_surjective_nat PlaneLattice)

private theorem planeEnum_surj : Surjective planeEnum :=
  Classical.choose_spec (exists_surjective_nat PlaneLattice)

private def MarkerCandidate (x : X) (p : Quadrant 2) (k : ℕ) : Prop :=
  rectDist (integralSite p) (integralSite p + planeEnum k) ≤ r ∧
    HasPlanarMarker Λ color r m x (integralSite p) (integralSite p + planeEnum k)

private theorem markerCandidate_exists (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) :
    ∃ k, MarkerCandidate Λ color r m x p k := by
  obtain ⟨u,hu,hm⟩ := planarMarker_nearby Λ color r m hC x p
  obtain ⟨k,hk⟩ := planeEnum_surj (u - integralSite p)
  have heq : integralSite p + planeEnum k = u := by rw [hk]; abel
  exact ⟨k,⟨heq.symm ▸ hu,heq.symm ▸ hm⟩⟩

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Choose the first offset in a fixed enumeration whose nearby site is a marker. -/
def selectedPlanarSite (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) : PlaneLattice :=
  integralSite p + planeEnum (Nat.find (markerCandidate_exists Λ color r m hC x p))

theorem selectedPlanarSite_spec (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) :
    rectDist (integralSite p) (selectedPlanarSite Λ color r m hC x p) ≤ r ∧
      HasPlanarMarker Λ color r m x (integralSite p) (selectedPlanarSite Λ color r m hC x p) :=
  Nat.find_spec (markerCandidate_exists Λ color r m hC x p)

theorem selectedPlanarSite_measurable [MeasurableSpace X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x)) (hColor : Measurable color)
    (hC : ∀ x, color x < m) :
    Measurable (fun p : X × Quadrant 2 => selectedPlanarSite Λ color r m hC p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro p
  have hK : Measurable (fun x => Nat.find (markerCandidate_exists Λ color r m hC x p)) :=
    measurable_find (fun x => markerCandidate_exists Λ color r m hC x p) (fun k =>
      (MeasurableSet.const _).inter
        (planarMarker_measurable Λ color r m hT hColor _ _))
  exact (measurable_of_countable (fun k : ℕ => integralSite p + planeEnum k)).comp hK

theorem selectedPlanarSite_translate (hC : ∀ x, color x < m) {x y : X}
    {p q : Quadrant 2} {t : PlaneLattice} (hpq : integralSite p + t = integralSite q)
    (hLocal : ∀ v, rectDist (integralSite p) v ≤ (m+1)*r →
      (PlanarActive Λ (integralSite p) v ↔ PlanarActive Λ (integralSite q) (v+t)) ∧
      color (planarSite v +ᵥ x) = color (planarSite (v+t) +ᵥ y)) :
    selectedPlanarSite Λ color r m hC x p + t = selectedPlanarSite Λ color r m hC y q := by
  have hTest (k : ℕ) : MarkerCandidate Λ color r m x p k ↔ MarkerCandidate Λ color r m y q k := by
    have heq : (integralSite p + planeEnum k) + t = integralSite q + planeEnum k := by
      rw [← hpq]
      abel
    have hd : rectDist (integralSite p) (integralSite p + planeEnum k) =
        rectDist (integralSite q) (integralSite q + planeEnum k) := by
      rw [← heq, ← hpq, rectDist_add_right]
    simp only [MarkerCandidate]
    constructor
    · rintro ⟨hr,hm⟩
      exact ⟨hd ▸ hr, heq ▸ (planarMarker_local Λ color r m hLocal hr).mp hm⟩
    · rintro ⟨hr,hm⟩
      have h := hd.symm ▸ hr
      exact ⟨h,(planarMarker_local Λ color r m hLocal h).mpr (heq.symm ▸ hm)⟩
  let i := Nat.find (markerCandidate_exists Λ color r m hC x p)
  let j := Nat.find (markerCandidate_exists Λ color r m hC y q)
  have hij : i = j := le_antisymm
    (Nat.find_min' _ ((hTest j).mpr (Nat.find_spec _)))
    (Nat.find_min' _ ((hTest i).mp (Nat.find_spec _)))
  change integralSite p + planeEnum i + t = integralSite q + planeEnum j
  rw [hij, ← hpq]
  abel

end

end Select

end HypersmoothCounterexamples.Comparisons
