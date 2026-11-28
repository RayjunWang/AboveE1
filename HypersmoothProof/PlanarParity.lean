import HypersmoothProof.PlanarSelector

set_option autoImplicit false
noncomputable section

open Set

namespace HypersmoothCounterexamples

theorem planar_witness_balance {s t : Increasing} {a b a' b' : ℕ × ℕ}
    (h : ∀ v, planarLabel s (v+a) = planarLabel t (v+b))
    (h' : ∀ v, planarLabel s (v+a') = planarLabel t (v+b')) :
    a+b' = a'+b := by
  apply planarLabel_free s
  funext v
  change planarLabel s (v+(a+b')) = planarLabel s (v+(a'+b))
  calc
    planarLabel s (v+(a+b')) = planarLabel s ((v+b')+a) := by rw [add_comm a b', add_assoc]
    _ = planarLabel t ((v+b')+b) := h (v+b')
    _ = planarLabel t ((v+b)+b') := by rw [add_right_comm]
    _ = planarLabel s ((v+b)+a') := (h' (v+b)).symm
    _ = planarLabel s (v+(a'+b)) := by rw [add_assoc,add_comm b a']

theorem planar_witness_compose {s t u : Increasing} {a b c d : ℕ × ℕ}
    (h : ∀ v, planarLabel s (v+a) = planarLabel t (v+b))
    (h' : ∀ v, planarLabel t (v+c) = planarLabel u (v+d)) :
    ∀ v, planarLabel s (v+(c+a)) = planarLabel u (v+(b+d)) := by
  intro v
  rw [← add_assoc,← add_assoc]
  refine (h (v+c)).trans ?_
  rw [add_right_comm v c b]
  exact h' (v+b)

/-- Odd parity of the second coordinate of the shift displacement. -/
def displacementBit (s t : Increasing) : Bool := by
  classical
  exact decide (∃ a b : ℕ × ℕ, a.2 % 2 ≠ b.2 % 2 ∧
    ∀ v, planarLabel s (v+a) = planarLabel t (v+b))

theorem displacementBit_true_iff (s t : Increasing) :
    displacementBit s t = true ↔ ∃ a b : ℕ × ℕ, a.2 % 2 ≠ b.2 % 2 ∧
      ∀ v, planarLabel s (v+a) = planarLabel t (v+b) := by
  classical
  simp [displacementBit]

theorem displacementBit_eq_of_witness {s t : Increasing} {a b : ℕ × ℕ}
    (h : ∀ v, planarLabel s (v+a) = planarLabel t (v+b)) :
    displacementBit s t = decide (a.2 % 2 ≠ b.2 % 2) := by
  rw [Bool.eq_iff_iff,displacementBit_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨a',b',hodd,hagree⟩
    have hs : a.2 + b'.2 = a'.2 + b.2 := congrArg Prod.snd (planar_witness_balance h hagree)
    omega
  · exact fun hodd => ⟨a,b,hodd,h⟩

theorem measurable_displacementBit : Measurable (fun p : Increasing×Increasing => displacementBit p.1 p.2) := by
  let O (a b : ℕ×ℕ) : Set (Increasing×Increasing) := {p |
    a.2 % 2 ≠ b.2 % 2 ∧ increasingShift a p.1 = increasingShift b p.2}
  have hO (a b : ℕ×ℕ) : MeasurableSet (O a b) := by
    by_cases h : a.2 % 2 ≠ b.2 % 2
    · have heq : O a b = ⋂ n : ℕ, {p : Increasing×Increasing |
          (increasingShift a p.1).val n = (increasingShift b p.2).val n} := by
        ext p
        simp only [O,mem_setOf_eq,mem_iInter]
        exact ⟨fun he n => congrArg (fun x : Increasing => x.val n) he.2,
          fun he => ⟨h,Subtype.ext (funext he)⟩⟩
      rw [heq]
      apply MeasurableSet.iInter
      intro n
      have hf : Measurable (fun p : Increasing×Increasing => increasingShift a p.1) :=
        (continuous_increasingShift a).measurable.comp measurable_fst
      have hg : Measurable (fun p : Increasing×Increasing => increasingShift b p.2) :=
        (continuous_increasingShift b).measurable.comp measurable_snd
      exact measurableSet_eq_fun ((measurable_pi_apply n).comp (measurable_subtype_coe.comp hf))
        ((measurable_pi_apply n).comp (measurable_subtype_coe.comp hg))
    · simp [O,h]
  have heq : {p : Increasing×Increasing | displacementBit p.1 p.2 = true} =
      ⋃ a : ℕ×ℕ, ⋃ b : ℕ×ℕ, O a b := by
    ext p
    simp only [O,mem_setOf_eq,mem_iUnion,increasingShift_eq_iff,displacementBit_true_iff]
  have hm : MeasurableSet {p : Increasing×Increasing | displacementBit p.1 p.2 = true} := by
    rw [heq]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => hO a b
  apply measurable_to_countable'
  intro bit
  cases bit with
  | false =>
    have hfalse : (fun p : Increasing×Increasing => displacementBit p.1 p.2) ⁻¹' {false} =
        {p : Increasing×Increasing | displacementBit p.1 p.2 = true}ᶜ := by
      ext p
      change displacementBit p.1 p.2 = false ↔ ¬ displacementBit p.1 p.2 = true
      cases displacementBit p.1 p.2 <;> decide
    rw [hfalse]
    exact hm.compl
  | true => exact hm

theorem displacementBits_equivalence {s t z : Increasing} {a b : ℕ×ℕ}
    (hst : ∀ v, planarLabel s (v+a) = planarLabel t (v+b)) (htz : IncreasingRelation t z) :
    displacementBit s z = displacementBit t z ↔ a.2 % 2 = b.2 % 2 := by
  obtain ⟨c,d,htz⟩ := htz
  rw [displacementBit_eq_of_witness (planar_witness_compose hst htz),
    displacementBit_eq_of_witness htz, decide_eq_decide]
  change (((c.2+a.2)%2 ≠ (b.2+d.2)%2) ↔ (c.2%2 ≠ d.2%2)) ↔ _
  omega

/-- On a closed subspace where the smooth level classifiers are continuous,
the displacement parity eventually equals the difference between Borel bits. -/
theorem exists_eventual_displacement_bits {C : Set Increasing} (hC : IsClosed C)
    (q : ℕ → C → ℕ → Bool) (hqc : ∀ n, Continuous (q n))
    (hsub : ∀ n x y, q n x = q n y → IncreasingRelation x.val y.val)
    (hexh : ∀ x y, IncreasingRelation x.val y.val → ∃ N, ∀ k ≥ N, q k x = q k y) :
    ∃ h : C → ℕ → Bool, Measurable h ∧ ∀ x y (a b : ℕ×ℕ),
      (∀ v, planarLabel x.val (v+a) = planarLabel y.val (v+b)) →
        ∃ N, ∀ k ≥ N, (h x k = h y k ↔ a.2 % 2 = b.2 % 2) := by
  let h (x : C) (n : ℕ) := displacementBit x.val (canonicalSelector hC (q n) x).val
  refine ⟨h, measurable_pi_lambda _ (fun n => ?_), ?_⟩
  · exact measurable_displacementBit.comp (measurable_subtype_coe.prodMk
      (measurable_subtype_coe.comp (measurable_canonicalSelector hC (hqc n) (hsub n))))
  · intro x y a b hab
    obtain ⟨N,hN⟩ := hexh x y ⟨a,b,hab⟩
    refine ⟨N,fun k hk => ?_⟩
    have he := canonicalSelector_eq hC (q k) (hN k hk)
    have hr : IncreasingRelation y.val (canonicalSelector hC (q k) y).val :=
      hsub k y _ (canonicalSelector_q hC (hqc k) y).symm
    change displacementBit x.val (canonicalSelector hC (q k) x).val =
      displacementBit y.val (canonicalSelector hC (q k) y).val ↔ _
    rw [he]
    exact displacementBits_equivalence hab hr

end HypersmoothCounterexamples
