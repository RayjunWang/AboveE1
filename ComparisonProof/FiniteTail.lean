import ComparisonProof.OrbitCounts
import ComparisonProof.SiteAxis
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A coordinate shift on a finite tail limit set is a permutation;
the factorial of the set's size is a period. -/
theorem forward_axis_factorial_fixes_tailOrbit {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (x : Quadrant d → A) (hK : (tailOrbitLimit x).Finite)
    (i : Fin d) {z : Quadrant d → A} (hz : z ∈ tailOrbitLimit x) :
    forward (axisSite i ((tailOrbitLimit x).ncard.factorial)) z = z := by
  classical
  let K := tailOrbitLimit x
  letI : Fintype K := hK.fintype
  let g (w : K) : K :=
    ⟨forward (axisSite i 1) w.val, forward_mem_tailOrbitLimit x (axisSite i 1) w.property⟩
  have surj : Function.Surjective g := by
    intro w
    obtain ⟨v, hv, eq⟩ := forward_surjective_on_tailOrbitLimit x (axisSite i 1) w.property
    exact ⟨⟨v, hv⟩, Subtype.ext eq⟩
  let perm : Equiv.Perm K := Equiv.ofBijective g
    ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  have iterate (n : ℕ) (w : K) :
      ((perm ^ n) w).val = forward (axisSite i n) w.val := by
    induction n generalizing w with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, axisSite_zero]
      funext j
      simp [forward]
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      change forward (axisSite i n) (forward (axisSite i 1) w.val) =
        forward (axisSite i (n + 1)) w.val
      rw [forward_add_eq, axisSite_add]
  have pow1 : perm ^ Fintype.card (Equiv.Perm K) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact pow_card_eq_one'
  rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at pow1
  let w : K := ⟨z, hz⟩
  have eq := congrArg (fun e : Equiv.Perm K => (e w).val) pow1
  simpa only [iterate, Equiv.Perm.one_apply] using eq

theorem finiteTail_bit_eventually_agrees {d : ℕ} (x : Quadrant d → Cantor)
    (hK : (tailOrbitLimit x).Finite) (i : Fin d) (j : ℕ) :
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ k, n ≤ u k) →
      x u j = x (u + axisSite i ((tailOrbitLimit x).ncard.factorial)) j := by
  let v := axisSite i ((tailOrbitLimit x).ncard.factorial)
  let U := {z : Quadrant d → Cantor | z 0 j ≠ z v j}
  have eqU : U =
      ({z : Quadrant d → Cantor | z 0 j = true} ∩ {z | z v j = false}) ∪
      ({z : Quadrant d → Cantor | z 0 j = false} ∩ {z | z v j = true}) := by
    ext z
    change (z 0 j ≠ z v j) ↔ _
    cases e₁ : z 0 j <;> cases e₂ : z v j <;> simp [e₁, e₂]
  have hU : IsClopen U := by
    rw [eqU]
    exact ((probeEq_isClopen (cantorArrayProbe_continuous (0, j)) true).inter
      (probeEq_isClopen (cantorArrayProbe_continuous (v, j)) false)).union
      ((probeEq_isClopen (cantorArrayProbe_continuous (0, j)) false).inter
      (probeEq_isClopen (cantorArrayProbe_continuous (v, j)) true))
  have hm : ¬ (tailOrbitLimit x ∩ U).Nonempty := by
    rintro ⟨z, hz, hbad⟩
    have hper := congrFun (congrFun (forward_axis_factorial_fixes_tailOrbit x hK i hz) 0) j
    exact hbad (by simpa [forward, v] using hper.symm)
  have hCof := mt (tailOrbitLimit_hits_iff_cofinal x hU).mpr hm
  unfold IsCofinal at hCof
  push_neg at hCof
  obtain ⟨n, hn⟩ := hCof
  refine ⟨n, fun u hu => ?_⟩
  have h := hn u hu
  change ¬ ((forward u x) 0 j ≠ (forward u x) v j) at h
  simpa [forward, v, add_comm] using h

end HypersmoothCounterexamples.Comparisons

