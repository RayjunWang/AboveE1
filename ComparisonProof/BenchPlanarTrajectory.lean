import ComparisonProof.BenchPlanarMarkers

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

theorem rectDist_sub_origin (u v : PlaneLattice) :
    rectDist 0 (v-u) = rectDist u v := by
  have h := rectDist_add_right (0 : PlaneLattice) (v-u) u
  simpa using h.symm

theorem rectDist_add_bound (u v : PlaneLattice) :
    rectDist 0 (u+v) ≤ rectDist 0 u + rectDist 0 v := by
  have h := rectDist_triangle 0 u (v+u)
  have he := rectDist_add_right 0 v u
  rw [zero_add] at he
  rw [he, add_comm v u] at h
  exact h

section

variable {X : Type*} [AddAction (Quadrant 2) X]

structure PlanarTrajectory (X : Type*) [AddAction (Quadrant 2) X] where
  subgroup : AddSubgroup PlaneLattice
  radius : ℕ → ℕ
  size : ℕ → ℕ
  palette : ℕ → X → ℕ
  limit : ℕ → ℕ
  inPalette : ∀ n x, palette n x < limit n
  chart : ℕ → X → Quadrant 2
  chart_mono : ∀ n x, chart n x ≤ chart (n+1) x

namespace PlanarTrajectory

variable (D : PlanarTrajectory X)

def cropStep (n : ℕ) (x : X) : Quadrant 2 := D.chart (n+1) x - D.chart n x

theorem cropStep_add (n : ℕ) (x : X) : D.cropStep n x + D.chart n x = D.chart (n+1) x :=
  funext fun i => Nat.sub_add_cancel (D.chart_mono n x i)

noncomputable def pos : ℕ → X → Quadrant 2
  | 0, _ => 0
  | n + 1, x =>
    let y := pos n x +ᵥ x
    let p := D.cropStep n x
    let u := selectedPlanarSite D.subgroup (D.palette n) (D.radius n) (D.limit n)
      (D.inPalette n) y p
    pos n x + planarSite u

noncomputable def state (n : ℕ) (x : X) : X := D.pos n x +ᵥ x

noncomputable def offset (n : ℕ) (x : X) : PlaneLattice :=
  integralSite (D.pos n x) - integralSite (D.chart n x)

noncomputable def marked (n : ℕ) (x : X) : PlaneLattice :=
  selectedPlanarSite D.subgroup (D.palette n) (D.radius n) (D.limit n) (D.inPalette n)
    (D.state n x) (D.cropStep n x)

theorem marked_spec (n : ℕ) (x : X) :
    rectDist (integralSite (D.cropStep n x)) (D.marked n x) ≤ D.radius n ∧
      HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n)
        (D.state n x) (integralSite (D.cropStep n x)) (D.marked n x) :=
  selectedPlanarSite_spec _ _ _ _ _ _ _

theorem marked_active (n : ℕ) (x : X) :
    PlanarActive D.subgroup (integralSite (D.cropStep n x)) (D.marked n x) :=
  planarMarker_active _ _ _ _ (D.marked_spec n x).2

theorem state_succ (n : ℕ) (x : X) :
    D.state (n+1) x = planarSite (D.marked n x) +ᵥ D.state n x := by
  change (D.pos n x + planarSite (D.marked n x)) +ᵥ x = _
  rw [add_comm, add_vadd]
  rfl

theorem pos_succ_integral (n : ℕ) (x : X) :
    integralSite (D.pos (n+1) x) = integralSite (D.pos n x) + D.marked n x := by
  change integralSite (D.pos n x + planarSite (D.marked n x)) = _
  rw [integralSite_add, integralSite_planarSite (D.marked_active n x).1]

theorem offset_succ (n : ℕ) (x : X) :
    D.offset (n+1) x = D.offset n x + (D.marked n x - integralSite (D.cropStep n x)) := by
  simp only [offset, pos_succ_integral]
  rw [← D.cropStep_add n x, integralSite_add]
  abel

theorem offset_mem (hA₀ : ∀ x, D.chart 0 x = 0) (n : ℕ) (x : X) :
    D.offset n x ∈ D.subgroup := by
  induction n with
  | zero => simp [offset, pos, hA₀]
  | succ n ih =>
    rw [offset_succ]
    exact D.subgroup.add_mem ih (D.marked_active n x).2

theorem offset_bound (hA₀ : ∀ x, D.chart 0 x = 0) (hS₀ : D.size 0 = 0)
    (hS : ∀ n, D.size (n+1) = D.size n + D.radius n) (n : ℕ) (x : X) :
    rectDist 0 (D.offset n x) ≤ D.size n := by
  induction n with
  | zero => simp [offset, pos, hA₀, hS₀]
  | succ n ih =>
    rw [offset_succ,hS]
    have hb := rectDist_add_bound (D.offset n x) (D.marked n x - integralSite (D.cropStep n x))
    exact hb.trans (add_le_add ih (by rw [rectDist_sub_origin]; exact (D.marked_spec n x).1))

section Measurable

variable [MeasurableSpace X]

theorem state_measurable
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hC : ∀ n, Measurable (D.palette n)) (hA : ∀ n, Measurable (D.chart n))
    (n : ℕ) : Measurable (D.state n) := by
  have ht : Measurable (fun q : Quadrant 2 × X => q.1 +ᵥ q.2) :=
    measurable_from_prod_countable_right hT
  induction n with
  | zero =>
    have hState : D.state 0 = (id : X → X) := by
      ext x
      change D.pos 0 x +ᵥ x = x
      simp [pos]
    rw [hState]
    exact measurable_id
  | succ n ih =>
    have hp : Measurable (D.cropStep n) := (measurable_of_countable
      (fun q : Quadrant 2 × Quadrant 2 => q.1 - q.2)).comp ((hA (n+1)).prodMk (hA n))
    have hm : Measurable (D.marked n) :=
      (selectedPlanarSite_measurable _ _ _ _ hT (hC n) _).comp (ih.prodMk hp)
    rw [show D.state (n+1) = fun x => planarSite (D.marked n x) +ᵥ D.state n x from
      funext (D.state_succ n)]
    exact ht.comp (((measurable_of_countable planarSite).comp hm).prodMk ih)

end Measurable

end PlanarTrajectory

end

end HypersmoothCounterexamples.Comparisons
