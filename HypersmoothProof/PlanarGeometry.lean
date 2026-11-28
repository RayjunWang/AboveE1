import Definitions.Def_QuadrantShifts20261125

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem diagonalStart_ge (n : ℕ) : n ≤ diagonalStart n := by
  induction n with
  | zero => omega
  | succ n ih => rw [diagonalStart_succ]; omega

theorem increasing_equal_translation_of_tail {s t : Increasing} {n : ℕ}
    (h : ∀ k, n ≤ k → s.val k = t.val k) :
    ∀ v, planarLabel s (v + (n, 0)) = planarLabel t (v + (n, 0)) := by
  intro v
  apply h
  change n ≤ diagonalStart (v.1 + n + (v.2 + 0)) + (v.2 + 0)
  have h' := diagonalStart_ge (v.1 + n + (v.2 + 0))
  omega

theorem increasing_overlap_translation {s t : Increasing}
    (h : ∀ n j : ℕ, j < n →
      s.val (diagonalStart n + j + 1) = t.val (diagonalStart n + j)) :
    ∀ v, planarLabel s (v + (0, 1)) = planarLabel t (v + (1, 0)) := by
  intro v
  change s.val (diagonalStart ((v.1+0)+(v.2+1))+(v.2+1)) =
    t.val (diagonalStart ((v.1+1)+(v.2+0))+(v.2+0))
  rw [show (v.1+0)+(v.2+1) = v.1+v.2+1 by omega,
    show (v.1+1)+(v.2+0) = v.1+v.2+1 by omega, Nat.add_zero, ← Nat.add_assoc]
  exact h (v.1+v.2+1) v.2 (by omega)

def planarPoint (s : Increasing) : PlanarArrays := ⟨planarLabel s, ⟨s, rfl⟩⟩

@[simp] theorem planarPoint_val (s : Increasing) : (planarPoint s).val = planarLabel s := rfl

theorem continuous_planarLabel : Continuous planarLabel := by
  apply continuous_pi
  intro v
  exact (continuous_apply (siteIndex v)).comp continuous_subtype_val

theorem continuous_planarPoint : Continuous planarPoint :=
  continuous_planarLabel.subtype_mk _

noncomputable def planarRead (x : PlanarArrays) : Increasing :=
  ⟨fun n => x.val (siteEquiv.symm n), by
    obtain ⟨s, hs⟩ := x.property
    have heq : (fun n => x.val (siteEquiv.symm n)) = s.val := by
      rw [← hs]
      funext n
      change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
      rw [Equiv.apply_symm_apply]
    rw [heq]
    exact s.property⟩

theorem continuous_planarRead : Continuous planarRead := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (siteEquiv.symm n)).comp continuous_subtype_val

@[simp] theorem planarRead_planarPoint (s : Increasing) : planarRead (planarPoint s) = s := by
  apply Subtype.ext
  funext n
  change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
  rw [Equiv.apply_symm_apply]

@[simp] theorem planarPoint_planarRead (x : PlanarArrays) : planarPoint (planarRead x) = x := by
  apply Subtype.ext
  funext v
  change x.val (siteEquiv.symm (siteEquiv v)) = x.val v
  rw [Equiv.symm_apply_apply]

noncomputable def planarHomeomorph : Increasing ≃ₜ PlanarArrays where
  toEquiv := ⟨planarPoint, planarRead, planarRead_planarPoint, planarPoint_planarRead⟩
  continuous_toFun := continuous_planarPoint
  continuous_invFun := continuous_planarRead

theorem increasingRelation_iff_planarRelation (s t : Increasing) :
    IncreasingRelation s t ↔ PlanarRelation (planarPoint s) (planarPoint t) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,funext h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,congrFun h⟩

theorem planarLabel_free (s : Increasing) : HasFreeTranslates (planarLabel s) := by
  intro a b hab
  apply siteIndex_injective
  apply s.property.injective
  simpa [planarLabel, forward] using congrFun hab (0 : ℕ × ℕ)

theorem continuous_planarShift (a : ℕ × ℕ) : Continuous (planarShift a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun v => (continuous_apply (v+a)).comp continuous_subtype_val

theorem planarShift_commute (a b : ℕ × ℕ) : Function.Commute (planarShift a) (planarShift b) := by
  intro x
  apply Subtype.ext
  funext v
  change x.val ((v+a)+b) = x.val ((v+b)+a)
  rw [add_right_comm]

theorem commonFuture_equivalence {I A : Type*} [AddCommMonoid I] :
    Equivalence (CommonFuture : (I → A) → (I → A) → Prop) := by
  refine ⟨fun x => ⟨0,0,rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a,b,h⟩
    exact ⟨b,a,h.symm⟩
  · rintro x y z ⟨a,b,hab⟩ ⟨c,d,hcd⟩
    refine ⟨c+a,b+d,funext fun v => ?_⟩
    have h₁ := congrFun hab (v+c)
    have h₂ := congrFun hcd (v+b)
    change x (v+(c+a)) = z (v+(b+d))
    change x ((v+c)+a) = y ((v+c)+b) at h₁
    change y ((v+b)+c) = z ((v+b)+d) at h₂
    rw [← add_assoc, ← add_assoc]
    exact h₁.trans (by simpa only [add_right_comm v b c] using h₂)

end HypersmoothCounterexamples
