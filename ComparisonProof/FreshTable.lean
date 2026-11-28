import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Countable.Basic

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private structure Prescription (K A : Type*) where
  used : Finset K
  value : K → A

private noncomputable def prescribe {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) : Prescription K A := by
  classical
  exact {
    used := old.used ∪ Finset.univ.image sites
    value := fun x => if h : ∃ i, sites i = x then labels (Classical.choose h) else old.value x
  }

private theorem prescribe_preserves {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hfresh : ∀ i, sites i ∉ old.used) :
    ∀ x ∈ old.used, x ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value x = old.value x := by
  classical
  intro x hx
  have h : ¬ ∃ i, sites i = x := by
    rintro ⟨i, rfl⟩
    exact hfresh i hx
  exact ⟨by simp [prescribe, hx], by simp [prescribe, h]⟩

private theorem prescribe_contains {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hinj : Function.Injective sites) (i : Fin r) :
    sites i ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value (sites i) = labels i := by
  classical
  have ex : ∃ j, sites j = sites i := ⟨i, rfl⟩
  have choose_eq : Classical.choose ex = i := hinj (Classical.choose_spec ex)
  exact ⟨by simp [prescribe], by simp [prescribe, ex, choose_eq]⟩

private theorem exists_fresh_index {K : Type*} {r : ℕ} (sites : ℕ → Fin r → K)
    (his : ∀ i, Function.Injective (fun n => sites n i))
    (used : Finset K) (bound : ℕ) :
    ∃ n ≥ bound, ∀ i, sites n i ∉ used := by
  classical
  let bad : Set ℕ := ⋃ i : Fin r, (fun n => sites n i) ⁻¹' (used : Set K)
  have hf : bad.Finite := by
    exact Set.finite_iUnion (fun i => used.finite_toSet.preimage (his i).injOn)
  let N := max bound (hf.toFinset.sup id + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro i hi
  have hN : N ∈ bad := Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsup : N ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hN)
  have hn : hf.toFinset.sup id + 1 ≤ N := le_max_right _ _
  omega

set_option maxHeartbeats 600000 in
/-- Realize countably many requirements arbitrarily far along their rays.
Each request prescribes finitely many labels at distinct sites, with every
one of those sites visiting each fixed location at most once along the ray. -/
theorem exists_table_of_fresh_requests {K D A : Type*} [Countable D] [Nonempty A]
    {r : ℕ} (sites : D → ℕ → Fin r → K) (labels : D → Fin r → A)
    (distinct : ∀ d n, Function.Injective (sites d n))
    (injRay : ∀ d i, Function.Injective (fun n => sites d n i)) :
    ∃ read : K → A, ∀ d b, ∃ n ≥ b, ∀ i, read (sites d n i) = labels d i := by
  classical
  letI : Encodable D := Encodable.ofCountable D
  let dflt : A := Classical.choice (inferInstance : Nonempty A)
  let request : ℕ → Option (D × ℕ) := Encodable.decode
  let pick (state : Prescription K A) (q : D × ℕ) :=
    Classical.choose (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  have pick_ok (state : Prescription K A) (q : D × ℕ) :
      q.2 ≤ pick state q ∧ ∀ i, sites q.1 (pick state q) i ∉ state.used :=
    Classical.choose_spec (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  let advance (k : ℕ) (state : Prescription K A) : Prescription K A :=
    match request k with
    | none => state
    | some q => prescribe state (sites q.1 (pick state q)) (labels q.1)
  let stage : ℕ → Prescription K A := Nat.rec ⟨∅, fun _ => dflt⟩ advance
  have extend (k : ℕ) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage (k + 1)).used ∧ (stage (k + 1)).value x = (stage k).value x := by
    change x ∈ (advance k (stage k)).used ∧
      (advance k (stage k)).value x = (stage k).value x
    cases h : request k with
    | none => simp [advance, h, hx]
    | some q =>
      simpa [advance, h] using
        prescribe_preserves (stage k) (sites q.1 (pick (stage k) q)) (labels q.1)
          (pick_ok (stage k) q).2 x hx
  have stable {k l : ℕ} (hkl : k ≤ l) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage l).used ∧ (stage l).value x = (stage k).value x := by
    induction hkl with
    | refl => exact ⟨hx, rfl⟩
    | @step n hkn ih =>
      obtain ⟨hn, eq⟩ := ih
      obtain ⟨hn', eq'⟩ := extend n hn
      exact ⟨hn', eq'.trans eq⟩
  let read (x : K) : A :=
    if h : ∃ k, x ∈ (stage k).used then (stage (Classical.choose h)).value x else dflt
  have read_eq {k : ℕ} {x : K} (hx : x ∈ (stage k).used) :
      read x = (stage k).value x := by
    have hsome : ∃ i, x ∈ (stage i).used := ⟨k, hx⟩
    change (if h : ∃ i, x ∈ (stage i).used then (stage (Classical.choose h)).value x
      else dflt) = (stage k).value x
    rw [dif_pos hsome]
    let i := Classical.choose hsome
    have hi : x ∈ (stage i).used := Classical.choose_spec hsome
    exact (le_total k i).elim (fun h => (stable h hx).2) (fun h => (stable h hi).2.symm)
  refine ⟨read, ?_⟩
  intro d b
  let q : D × ℕ := (d, b)
  let k := Encodable.encode q
  have hk : request k = some q := Encodable.encodek q
  refine ⟨pick (stage k) q, (pick_ok (stage k) q).1, ?_⟩
  intro i
  obtain ⟨hi, hs⟩ := prescribe_contains (stage k)
    (sites d (pick (stage k) q)) (labels d) (distinct d _) i
  have hstage : stage (k + 1) =
      prescribe (stage k) (sites d (pick (stage k) q)) (labels d) := by
    change advance k (stage k) = _
    simp only [advance, hk]
    rfl
  have hmem : sites d (pick (stage k) q) i ∈ (stage (k + 1)).used := by
    rw [hstage]
    exact hi
  exact (read_eq (k := k + 1) hmem).trans (by rw [hstage]; exact hs)

end HypersmoothCounterexamples.Comparisons

