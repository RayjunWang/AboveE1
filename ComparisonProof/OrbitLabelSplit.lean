import ComparisonProof.OrbitCounts
import Mathlib.Logic.Encodable.Basic

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def labelSplit {J X : Type*} (obs : J → X → Bool) (K : Set X)
    (spec : List (J × Bool)) (q : J × Bool) : Prop :=
  (K ∩ probeCylinder obs (q :: spec)).Infinite ∧
    (K ∩ probeCylinder obs ((q.1, !q.2) :: spec)).Nonempty

theorem exists_labelSplit {J X : Type*} (obs : J → X → Bool)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {K : Set X} {spec : List (J × Bool)} (h : (K ∩ probeCylinder obs spec).Infinite) :
    ∃ q, labelSplit obs K spec q := by
  obtain ⟨f, hf, hmem⟩ := (setInfinite_iff_setAtLeast _).mp h 2
  let x := f 0
  let y := f 1
  have hx : x ∈ K ∩ probeCylinder obs spec := hmem 0
  have hy : y ∈ K ∩ probeCylinder obs spec := hmem 1
  have different : x ≠ y := fun he => (by decide : (0 : Fin 2) ≠ 1) (hf he)
  obtain ⟨j, hj⟩ := hsep different
  let b := obs j x
  let L := K ∩ probeCylinder obs ((j, b) :: spec)
  let R := K ∩ probeCylinder obs ((j, !b) :: spec)
  have hyb : obs j y = !b := by
    dsimp [b]
    cases h₁ : obs j x <;> cases h₂ : obs j y <;> simp_all
  have hL : L.Nonempty :=
    ⟨x, hx.1, by rw [probeCylinder_cons]; exact ⟨rfl, hx.2⟩⟩
  have hR : R.Nonempty :=
    ⟨y, hy.1, by rw [probeCylinder_cons]; exact ⟨hyb, hy.2⟩⟩
  have cover : L ∪ R = K ∩ probeCylinder obs spec := by
    ext z
    simp only [L, R, probeCylinder_cons, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    cases e : obs j z <;> cases b <;> simp_all
  by_cases hli : L.Infinite
  · exact ⟨(j, b), hli, hR⟩
  · have hfin : L.Finite := Classical.not_not.mp hli
    have hri : R.Infinite := fun hfR => h (cover ▸ hfin.union hfR)
    refine ⟨(j, !b), hri, ?_⟩
    simpa [labelSplit, Bool.not_not, L] using hL

theorem measurableSet_tailLabelSplit {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    (spec : List (J × Bool)) (q : J × Bool) :
    MeasurableSet {x : Quadrant d → A | labelSplit obs (tailOrbitLimit x) spec q} :=
  (measurableSet_tailOrbitInfinite obs hc hsep (probeCylinder_isClopen obs hc (q :: spec))).inter
    (measurableSet_tailOrbitLimit_hits (probeCylinder_isClopen obs hc ((q.1, !q.2) :: spec)))

end HypersmoothCounterexamples.Comparisons

