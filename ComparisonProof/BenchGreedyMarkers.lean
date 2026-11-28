import ComparisonProof.BenchCofinalFinite

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

section Greedy

variable {V : Type*} (active : V → Prop) (Adj : V → V → Prop) (color : V → ℕ)

/-- After stage `n`, the first `n` colors have been considered. -/
def greedyMarker : ℕ → V → Prop
  | 0, _ => False
  | n + 1, u => greedyMarker n u ∨
      (active u ∧ color u = n ∧ ∀ v, Adj u v → ¬ greedyMarker n v)

theorem greedyMarker_mono (u : V) : Monotone (fun n => greedyMarker active Adj color n u) :=
  monotone_nat_of_le_succ fun _ => Or.inl

theorem greedyMarker_active {n : ℕ} {u : V} (h : greedyMarker active Adj color n u) :
    active u := by
  induction n with
  | zero => exact h.elim
  | succ n ih => exact h.elim ih And.left

theorem greedyMarker_separated (hSymm : Symmetric Adj)
    (hProper : ∀ u v, active u → active v → Adj u v → color u ≠ color v)
    {n : ℕ} {u v : V} (hu : greedyMarker active Adj color n u)
    (hv : greedyMarker active Adj color n v) : ¬ Adj u v := by
  intro huv
  induction n with
  | zero => exact hu
  | succ n ih =>
    rcases hu with hu | ⟨hau, hcu, hnu⟩ <;> rcases hv with hv | ⟨hav, hcv, hnv⟩
    · exact ih hu hv
    · exact hnv u (hSymm huv) hu
    · exact hnu v huv hv
    · exact hProper u v hau hav huv (hcu.trans hcv.symm)

theorem greedyMarker_dominate {m : ℕ} {u : V} (hu : active u) (hcu : color u < m) :
    greedyMarker active Adj color m u ∨
      ∃ v, Adj u v ∧ greedyMarker active Adj color m v := by
  classical
  by_cases he : ∃ v, Adj u v ∧ greedyMarker active Adj color (color u) v
  · obtain ⟨v, hv, hmv⟩ := he
    exact Or.inr ⟨v, hv, greedyMarker_mono active Adj color v hcu.le hmv⟩
  · apply Or.inl
    apply greedyMarker_mono active Adj color u (Nat.succ_le_of_lt hcu)
    exact Or.inr ⟨hu, rfl, fun v hv hm => he ⟨v,hv,hm⟩⟩

theorem greedyMarker_measurable {X : Type*} [MeasurableSpace X] [Countable V]
    (colors : X → V → ℕ) (hColors : ∀ u, Measurable (fun x => colors x u))
    (n : ℕ) (u : V) : MeasurableSet {x | greedyMarker active Adj (colors x) n u} := by
  classical
  induction n generalizing u with
  | zero => exact MeasurableSet.empty
  | succ n ih =>
    have heq : {x | greedyMarker active Adj (colors x) (n+1) u} =
        {x | greedyMarker active Adj (colors x) n u} ∪
          ({x | active u} ∩ ({x | colors x u = n} ∩
            ⋂ v : V, ⋂ _ : Adj u v, {x | ¬ greedyMarker active Adj (colors x) n v})) := by
      ext x
      simp only [greedyMarker, mem_setOf_eq, mem_union, mem_inter_iff, mem_iInter]
    rw [heq]
    exact (ih u).union ((MeasurableSet.const _).inter
      ((measurableSet_eq_fun (hColors u) measurable_const).inter
        (MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ => (ih v).compl)))))

end Greedy

/-- Relabeling vertices commutes with the greedy stages. -/
theorem greedyMarker_transport {V W : Type*} (e : V ≃ W)
    {A : V → Prop} {B : W → Prop}
    {R : V → V → Prop} {S : W → W → Prop} {c : V → ℕ} {d : W → ℕ}
    (hA : ∀ v, A v ↔ B (e v)) (hR : ∀ u v, R u v ↔ S (e u) (e v))
    (hc : ∀ v, c v = d (e v)) (n : ℕ) (u : V) :
    greedyMarker A R c n u ↔ greedyMarker B S d n (e u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    apply or_congr (ih u)
    apply and_congr (hA u)
    apply and_congr (by rw [hc u])
    constructor
    · intro h v hv
      obtain ⟨w,rfl⟩ := e.surjective v
      exact fun hw => h w ((hR u w).mpr hv) ((ih w).mpr hw)
    · intro h v hv
      exact fun hw => h (e v) ((hR u v).mp hv) ((ih v).mp hw)

section Local

variable {V : Type*} (d : V → V → ℕ)
variable (hSelf : ∀ v, d v v = 0) (hTri : ∀ x y z, d x z ≤ d x y + d y z)
variable (r : ℕ)

include hSelf hTri

/-- Changes to sites outside the ball of radius `n * r` leave the
stage-`n` decision at its center unchanged. -/
theorem greedyMarker_local {A B : V → Prop} {c e : V → ℕ} (n : ℕ) (u : V)
    (hAgree : ∀ v, d u v ≤ n * r → (A v ↔ B v) ∧ c v = e v) :
    greedyMarker A (fun x y => x ≠ y ∧ d x y ≤ r) c n u ↔
      greedyMarker B (fun x y => x ≠ y ∧ d x y ≤ r) e n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hc := hAgree u (by rw [hSelf]; exact Nat.zero_le _)
    have h0 (v : V) (hv : d u v ≤ n*r) := hAgree v
      (hv.trans (Nat.mul_le_mul_right r (Nat.le_succ n)))
    have h1 (v : V) (hv : d u v ≤ r) (w : V) (hw : d v w ≤ n*r) :
        (A w ↔ B w) ∧ c w = e w :=
      hAgree w ((hTri u v w).trans (by
        rw [Nat.succ_mul]
        omega))
    change (greedyMarker A _ c n u ∨
      (A u ∧ c u = n ∧ ∀ v, _ → ¬ greedyMarker A _ c n v)) ↔
      (greedyMarker B _ e n u ∨
      (B u ∧ e u = n ∧ ∀ v, _ → ¬ greedyMarker B _ e n v))
    exact or_congr (ih u h0) (and_congr hc.1 (and_congr (by rw [hc.2])
      (forall_congr' (fun v => forall_congr' (fun hv => (ih v (h1 v hv.2)).not)))))

end Local

end HypersmoothCounterexamples.Comparisons
