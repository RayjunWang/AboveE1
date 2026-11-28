import ComparisonProof.LatticeBasics
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Continuous

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def tailOrbitSites {d : ℕ} {A : Type*} (x : Quadrant d → A) (n : ℕ) : Set (Quadrant d → A) :=
  {y | ∃ u : Quadrant d, (∀ i, n ≤ u i) ∧ forward u x = y}

theorem tailOrbitSites_antitone {d : ℕ} {A : Type*} (x : Quadrant d → A) :
    Antitone (tailOrbitSites x) := by
  intro a b hab y hy
  obtain ⟨u, hu, e⟩ := hy
  exact ⟨u, fun i => hab.trans (hu i), e⟩

theorem tailOrbitSites_nonempty {d : ℕ} {A : Type*} (x : Quadrant d → A) (n : ℕ) :
    (tailOrbitSites x n).Nonempty :=
  ⟨forward (fun _ => n) x, fun _ => n, fun _ => le_rfl, rfl⟩

theorem tailOrbitLimit_closed {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) : IsClosed (tailOrbitLimit x) :=
  isClosed_iInter fun _ => isClosed_closure

theorem tailOrbitLimit_nonempty {d : ℕ} {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (x : Quadrant d → A) : (tailOrbitLimit x).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closure (tailOrbitSites x n))
    (fun n => closure_mono (tailOrbitSites_antitone x (Nat.le_succ n)))
    (fun n => (tailOrbitSites_nonempty x n).mono subset_closure)
    isClosed_closure.isCompact (fun _ => isClosed_closure)

theorem forward_swap {d : ℕ} {A : Type*} (a b : Quadrant d) (x : Quadrant d → A) :
    forward a (forward b x) = forward b (forward a x) := by
  rw [forward_add_eq, forward_add_eq, add_comm a b]

theorem tailOrbitSites_forward_image {d : ℕ} {A : Type*} (x : Quadrant d → A)
    (a : Quadrant d) (n : ℕ) :
    forward a '' tailOrbitSites x n = tailOrbitSites (forward a x) n := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, forward_swap u a x⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨forward u x, ⟨u, hu, rfl⟩, forward_swap a u x⟩

theorem tailOrbitLimit_forward_eq {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) (a : Quadrant d) : tailOrbitLimit (forward a x) = tailOrbitLimit x := by
  classical
  ext z
  change z ∈ ⋂ n, closure (tailOrbitSites (forward a x) n) ↔
    z ∈ ⋂ n, closure (tailOrbitSites x n)
  simp only [Set.mem_iInter]
  constructor
  · intro hz n
    exact closure_mono (show tailOrbitSites (forward a x) n ⊆ tailOrbitSites x n from by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v + a, fun i => (hv i).trans (Nat.le_add_right (v i) (a i)),
        (forward_add_eq v a x).symm⟩) (hz n)
  · intro hz n
    let m := Finset.univ.sup a
    exact closure_mono (show tailOrbitSites x (n + m) ⊆ tailOrbitSites (forward a x) n from by
      rintro _ ⟨v, hv, rfl⟩
      have ha (i : Fin d) : a i ≤ m := Finset.le_sup (f := a) (Finset.mem_univ i)
      have hpoint (i : Fin d) : n + a i ≤ v i := (Nat.add_le_add_left (ha i) n).trans (hv i)
      let u : Quadrant d := fun i => v i - a i
      have heq : u + a = v := funext fun i =>
        Nat.sub_add_cancel ((Nat.le_add_left (a i) n).trans (hpoint i))
      exact ⟨u, fun i => Nat.le_sub_of_add_le (hpoint i), by rw [forward_add_eq, heq]⟩)
      (hz (n + m))

theorem tailOrbitLimit_commonFuture_eq {d : ℕ} {A : Type*} [TopologicalSpace A]
    {x y : Quadrant d → A} (h : CommonFuture x y) : tailOrbitLimit x = tailOrbitLimit y := by
  obtain ⟨a, b, hab⟩ := h
  rw [← tailOrbitLimit_forward_eq x a, ← tailOrbitLimit_forward_eq y b, hab]

theorem forward_mem_tailOrbitLimit {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) (a : Quadrant d) {z : Quadrant d → A}
    (hz : z ∈ tailOrbitLimit x) : forward a z ∈ tailOrbitLimit x := by
  have h (n : ℕ) : forward a z ∈ closure (tailOrbitSites (forward a x) n) := by
    rw [← tailOrbitSites_forward_image x a n]
    exact closure_subset_preimage_closure_image (forward_continuous a) (Set.mem_iInter.mp hz n)
  rw [← tailOrbitLimit_forward_eq x a]
  exact Set.mem_iInter.mpr h


theorem forward_surjective_on_tailOrbitLimit {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (x : Quadrant d → A) (a : Quadrant d) {z : Quadrant d → A}
    (hz : z ∈ tailOrbitLimit x) :
    ∃ w ∈ tailOrbitLimit x, forward a w = z := by
  let T (n : ℕ) : Set (Quadrant d → A) :=
    closure (tailOrbitSites x n) ∩ (forward a) ⁻¹' {z}
  have closed (n : ℕ) : IsClosed (T n) :=
    isClosed_closure.inter (isClosed_singleton.preimage (forward_continuous a))
  have hnon (n : ℕ) : (T n).Nonempty := by
    have sub : tailOrbitSites (forward a x) n ⊆ forward a '' closure (tailOrbitSites x n) := by
      rw [← tailOrbitSites_forward_image x a n]
      exact Set.image_mono subset_closure
    have hci : IsClosed (forward a '' closure (tailOrbitSites x n)) :=
      (isClosed_closure.isCompact.image (forward_continuous a)).isClosed
    have member : z ∈ closure (tailOrbitSites (forward a x) n) := by
      rw [← tailOrbitLimit_forward_eq x a] at hz
      exact Set.mem_iInter.mp hz n
    obtain ⟨w, hw, heq⟩ := closure_minimal sub hci member
    exact ⟨w, hw, heq⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n => Set.inter_subset_inter_left _ (closure_mono (tailOrbitSites_antitone x (Nat.le_succ n))))
    hnon (closed 0).isCompact closed
  exact ⟨w, Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hw n).1, (Set.mem_iInter.mp hw 0).2⟩

theorem tailOrbitLimit_hits_iff_cofinal {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A]
    (x : Quadrant d → A) {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    (tailOrbitLimit x ∩ U).Nonempty ↔ IsCofinal (fun u => forward u x ∈ U) := by
  constructor
  · rintro ⟨z, hzK, hzU⟩ n
    have hin : z ∈ closure (tailOrbitSites x n) := Set.mem_iInter.mp hzK n
    obtain ⟨y, hyU, ⟨u, hu, rfl⟩⟩ := mem_closure_iff.mp hin U hU.2 hzU
    exact ⟨u, hu, hyU⟩
  · intro h
    let T (n : ℕ) := closure (tailOrbitSites x n ∩ U)
    have hnon (n : ℕ) : (T n).Nonempty := by
      obtain ⟨u, hu, hy⟩ := h n
      exact ⟨forward u x, subset_closure ⟨⟨u, hu, rfl⟩, hy⟩⟩
    have dec (n : ℕ) : T (n + 1) ⊆ T n :=
      closure_mono (Set.inter_subset_inter_left _ (tailOrbitSites_antitone x (Nat.le_succ n)))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T dec
      hnon isClosed_closure.isCompact (fun _ => isClosed_closure)
    refine ⟨z, Set.mem_iInter.mpr ?_, closure_minimal Set.inter_subset_right hU.1
      (Set.mem_iInter.mp hz 0)⟩
    intro n
    exact closure_mono Set.inter_subset_left (Set.mem_iInter.mp hz n)

theorem measurableSet_tailOrbitLimit_hits {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    MeasurableSet {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Nonempty} := by
  have he : {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Nonempty} =
      ⋂ n : ℕ, ⋃ u : Quadrant d, {x | (∀ i, n ≤ u i) ∧ forward u x ∈ U} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, IsCofinal] using
      tailOrbitLimit_hits_iff_cofinal x hU
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u => ?_
  by_cases hu : ∀ i, n ≤ u i
  · have eq : {x : Quadrant d → A | (∀ i, n ≤ u i) ∧ forward u x ∈ U} = (forward u) ⁻¹' U := by
      ext x
      simp [hu]
    rw [eq]
    exact hU.2.measurableSet.preimage (forward_measurable u)
  · simp [hu]

end HypersmoothCounterexamples.Comparisons

