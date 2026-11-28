import ComparisonProof.PeriodsExpansion
import Mathlib.Data.DFinsupp.WellFounded

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- The marks of two matching states agree at all sufficiently deep matching sites. -/
def LateMarkCorrespondence {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (S : Set X) (M : X → Quadrant d → Prop) : Prop :=
  ∀ (x y : S) (a b : Quadrant d), a +ᵥ x.val = b +ᵥ y.val →
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ i, n ≤ u i) → (M x.val (a + u) ↔ M y.val (b + u))

theorem lex_site_add_lt_iff {d : ℕ} (a u v : Quadrant d) :
    toLex (a + u) < toLex (a + v) ↔ toLex u < toLex v := by
  change (∃ i, (∀ j, j < i → a j + u j = a j + v j) ∧ a i + u i < a i + v i) ↔
    (∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i)
  constructor
  · rintro ⟨i, h, hi⟩
    exact ⟨i, fun j hj => Nat.add_left_cancel (h j hj), Nat.add_lt_add_iff_left.mp hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨i, fun j hj => congrArg (a j + ·) (h j hj), Nat.add_lt_add_iff_left.mpr hi⟩

theorem lex_site_add_le_iff {d : ℕ} (a u v : Quadrant d) :
    toLex (a + u) ≤ toLex (a + v) ↔ toLex u ≤ toLex v := by
  simp only [← not_lt]
  exact not_congr (lex_site_add_lt_iff a v u)

theorem markedThresholds_match {d r : ℕ} (Q : (Fin d → ℤ) →+ (Fin r → ℤ))
    (a b : Quadrant d) (α β : Quadrant r)
    (h : cropDifference α β = Q (cropDifference a b))
    (q : Quadrant r) (u : Quadrant d) :
    integralSite (q + α) ≤ Q (integralSite (a + u)) ↔
      integralSite (q + β) ≤ Q (integralSite (b + u)) := by
  rw [signedCrop_eq_sub, signedCrop_eq_sub, map_sub] at h
  simp only [integralSite_add, map_add]
  constructor <;> intro hle i
  all_goals
    have hi := congrFun h i
    have hp := hle i
    simp only [Pi.sub_apply] at hi
    simp only [Pi.add_apply] at hp ⊢
    omega

/-- The least candidate at each threshold gives a Borel common-future reduction. -/
theorem markedSelection_reduces {d r : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant d → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (Q : (Fin d → ℤ) →+ (Fin r → ℤ))
    (hEnough : ∀ (x : S) (q : Quadrant r), ∃ u : Quadrant d,
      M x.val u ∧ integralSite q ≤ Q (integralSite u))
    (hDepth : ∀ (x : S) (n : ℕ), ∃ m : ℕ, ∀ u : Quadrant d,
      M x.val u → (∀ j, (m : ℤ) ≤ Q (integralSite u) j) → ∀ i, n ≤ u i) :
    BorelReducible (fun x y : S => ActionRel (d := d) x.val y.val) (ShiftRel r Cantor) := by
  classical
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let candidate (x : S) (q : Quadrant r) (u : Quadrant d) :=
    M x.val u ∧ integralSite q ≤ Q (integralSite u)
  have candMeas (q : Quadrant r) (u : Quadrant d) :
      MeasurableSet {x : S | candidate x q u} :=
    ((hM u).preimage measurable_subtype_coe).inter (MeasurableSet.const _)
  let candidates (x : S) (q : Quadrant r) : Set (Lex (Quadrant d)) := {u | candidate x q (ofLex u)}
  have hnz (x : S) (q : Quadrant r) : (candidates x q).Nonempty := hEnough x q
  let selected (x : S) (q : Quadrant r) : Quadrant d :=
    ofLex (wellFounded_lt.min (candidates x q) (hnz x q))
  have selected_mem (x : S) (q : Quadrant r) : candidate x q (selected x q) :=
    wellFounded_lt.min_mem (candidates x q) (hnz x q)
  have selected_le (x : S) (q : Quadrant r) (u : Quadrant d) (hu : candidate x q u) :
      toLex (selected x q) ≤ toLex u := by
    apply le_of_not_gt
    exact wellFounded_lt.not_lt_min (candidates x q)
      (show toLex u ∈ candidates x q from hu)
  have selected_iff (x : S) (q : Quadrant r) (u : Quadrant d) :
      selected x q = u ↔ candidate x q u ∧
        ∀ v : Quadrant d, toLex v < toLex u → ¬ candidate x q v := by
    constructor
    · rintro rfl
      exact ⟨selected_mem x q, fun v hv hvc => not_lt_of_ge (selected_le x q v hvc) hv⟩
    · rintro ⟨hu, hv⟩
      apply le_antisymm (α := Lex (Quadrant d)) (selected_le x q u hu)
        (le_of_not_gt fun hs => hv (selected x q) hs (selected_mem x q))
  have selected_measure (q : Quadrant r) (u : Quadrant d) :
      MeasurableSet {x : S | selected x q = u} := by
    rw [show {x : S | selected x q = u} =
        {x | candidate x q u} ∩
          ⋂ v : Quadrant d, {x | toLex v < toLex u → ¬ candidate x q v} by
      ext x
      simpa only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter] using selected_iff x q u]
    refine (candMeas q u).inter (MeasurableSet.iInter fun v => ?_)
    by_cases hv : toLex v < toLex u
    · simpa only [hv, true_implies] using (candMeas q v).compl
    · simpa only [hv, false_implies] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set S))
  let name (x : S) (q : Quadrant r) := code (selected x q +ᵥ x.val)
  have hname : Measurable name := by
    apply measurable_pi_lambda
    intro q B hB
    rw [show (fun x : S => name x q) ⁻¹' B =
        ⋃ u : Quadrant d, {x | selected x q = u} ∩
          (fun x : S => code (u +ᵥ x.val)) ⁻¹' B by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hx
        exact ⟨selected x q, rfl, hx⟩
      · rintro ⟨u, hu, hx⟩
        simpa only [name, hu] using hx]
    exact MeasurableSet.iUnion fun u =>
      (selected_measure q u).inter
        ((hcode.comp ((hT u).comp measurable_subtype_coe)) hB)
  refine ⟨name, hname, ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨n, hlate⟩ := hAgree x y a b hab
    obtain ⟨Na, hNa⟩ := exists_diagonal_bound a
    obtain ⟨Nb, hNb⟩ := exists_diagonal_bound b
    obtain ⟨ma, hma⟩ := hDepth x (Na + n)
    obtain ⟨mb, hmb⟩ := hDepth y (Nb + n)
    let z := Q (cropDifference a b)
    let k := periodDiagonal r (max ma mb)
    let α := periodPositivePart z + k
    let β := periodNegativePart z + k
    have hz : cropDifference α β = z := by
      simp [α, β, signedCrop_add, signedCrop_positive_negative]
    refine ⟨α, β, ?_⟩
    funext q
    have matchCand (w : Quadrant d) (hw : ∀ i, n ≤ w i) :
        candidate x (q + α) (a + w) ↔ candidate y (q + β) (b + w) :=
      and_congr (hlate w hw) (markedThresholds_match Q a b α β hz q w)
    have ux := selected_mem x (q + α)
    have uy := selected_mem y (q + β)
    have hux := hma _ ux.1 (fun j => by
      have hp := ux.2 j
      change ((q j + ((periodPositivePart z) j + max ma mb) : ℕ) : ℤ) ≤
        Q (integralSite (selected x (q + α))) j at hp
      omega)
    have huy := hmb _ uy.1 (fun j => by
      have hp := uy.2 j
      change ((q j + ((periodNegativePart z) j + max ma mb) : ℕ) : ℤ) ≤
        Q (integralSite (selected y (q + β))) j at hp
      omega)
    let u := selected x (q + α) - a
    let v := selected y (q + β) - b
    have hu (i : Fin d) : n ≤ u i := by
      change n ≤ selected x (q + α) i - a i
      have := hux i
      have := hNa i
      omega
    have hv (i : Fin d) : n ≤ v i := by
      change n ≤ selected y (q + β) i - b i
      have := huy i
      have := hNb i
      omega
    have hxu : a + u = selected x (q + α) := quadrant_add_sub_of_le (fun i =>
      (hNa i).trans (Nat.le_trans (Nat.le_add_right _ _) (hux i)))
    have hyv : b + v = selected y (q + β) := quadrant_add_sub_of_le (fun i =>
      (hNb i).trans (Nat.le_trans (Nat.le_add_right _ _) (huy i)))
    have hyu : candidate y (q + β) (b + u) := (matchCand u hu).mp (hxu.symm ▸ ux)
    have hxv : candidate x (q + α) (a + v) := (matchCand v hv).mpr (hyv.symm ▸ uy)
    have h₁ := selected_le x (q + α) (a + v) hxv
    have h₂ := selected_le y (q + β) (b + u) hyu
    rw [← hxu] at h₁
    rw [← hyv] at h₂
    have hvuLex : toLex v = toLex u :=
      le_antisymm ((lex_site_add_le_iff b v u).mp h₂) ((lex_site_add_le_iff a u v).mp h₁)
    have hvu : v = u := congrArg ofLex hvuLex
    change name x (q + α) = name y (q + β)
    apply congrArg code
    rw [← hxu, ← hyv, hvu, add_comm a u, add_comm b u, add_vadd, add_vadd, hab]
  · rintro ⟨a, b, hab⟩
    have he : name x a = name y b := by
      simpa only [forward, zero_add] using congrFun hab 0
    exact ⟨selected x a, selected y b, hinj he⟩

end HypersmoothCounterexamples.Comparisons
