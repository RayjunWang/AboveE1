import HypersmoothProof.PlanarGeometry

set_option autoImplicit false

namespace HypersmoothCounterexamples

open scoped Cardinal

def planarAxis (first : Bool) : ℕ × ℕ := if first then (1,0) else (0,1)

def discardedSite (first : Bool) (n : ℕ) : ℕ × ℕ := if first then (0,n) else (n,0)

def perturbation (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) : ℕ :=
  if first then (if v.1 = 0 then (bits v.2).toNat else 0)
  else (if v.2 = 0 then (bits v.1).toNat else 0)

theorem perturbation_le_one (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) :
    perturbation first bits v ≤ 1 := by
  have h (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  cases first <;> simp [perturbation, apply_ite (· ≤ 1), h]

theorem perturbation_discardedSite (first : Bool) (bits : ℕ → Bool) (n : ℕ) :
    perturbation first bits (discardedSite first n) = (bits n).toNat := by
  cases first <;> simp [perturbation, discardedSite]

theorem perturbation_shift_zero (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) :
    perturbation first bits (v + planarAxis first) = 0 := by
  cases first <;> simp [perturbation, planarAxis, Prod.fst_add, Prod.snd_add]

def spacedEnumeration : Increasing := ⟨fun n => 4*(n+1), fun a b h => by
  change 4*(a+1) < 4*(b+1)
  omega⟩

noncomputable def perturbedEnumeration (first : Bool) (bits : ℕ → Bool) : Increasing :=
  ⟨fun n => 4*(n+1) + perturbation first bits (siteEquiv.symm n), by
    intro n m h
    change 4*(n+1) + perturbation first bits (siteEquiv.symm n) <
      4*(m+1) + perturbation first bits (siteEquiv.symm m)
    have hn := perturbation_le_one first bits (siteEquiv.symm n)
    omega⟩

theorem planarLabel_perturbedEnumeration (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) :
    planarLabel (perturbedEnumeration first bits) v =
      4*(siteIndex v+1) + perturbation first bits v := by
  change 4*(siteIndex v+1) + perturbation first bits (siteEquiv.symm (siteEquiv v)) = _
  rw [Equiv.symm_apply_apply]

noncomputable def perturbedFiber (first : Bool) (bits : ℕ → Bool) :
    {x : PlanarArrays // planarShift (planarAxis first) x =
      planarShift (planarAxis first) (planarPoint spacedEnumeration)} := by
  refine ⟨planarPoint (perturbedEnumeration first bits), ?_⟩
  apply Subtype.ext
  funext v
  change planarLabel (perturbedEnumeration first bits) (v + planarAxis first) =
    4*(siteIndex (v + planarAxis first) + 1)
  rw [planarLabel_perturbedEnumeration, perturbation_shift_zero, Nat.add_zero]

theorem perturbedFiber_injective (first : Bool) : Function.Injective (perturbedFiber first) := by
  intro a b hab
  funext n
  have h := congrArg (fun x => x.val.val (discardedSite first n)) hab
  change planarLabel (perturbedEnumeration first a) (discardedSite first n) =
    planarLabel (perturbedEnumeration first b) (discardedSite first n) at h
  simp only [planarLabel_perturbedEnumeration, perturbation_discardedSite] at h
  have heq := Nat.add_left_cancel h
  cases ha : a n <;> cases hb : b n <;> simp_all

theorem planarAxis_continuum_fiber (first : Bool) : ∃ y : PlanarArrays,
    Cardinal.mk {x : PlanarArrays // planarShift (planarAxis first) x = y} = Cardinal.continuum := by
  refine ⟨planarShift (planarAxis first) (planarPoint spacedEnumeration), le_antisymm ?_ ?_⟩
  · have h := Cardinal.mk_le_of_injective
      (f := fun x : {x : PlanarArrays // planarShift (planarAxis first) x =
        planarShift (planarAxis first) (planarPoint spacedEnumeration)} => (planarRead x.val).val)
      (fun x y h => Subtype.ext (planarHomeomorph.symm.injective (Subtype.ext h)))
    simpa only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat,
      Cardinal.aleph0_power_aleph0] using h
  · have h := Cardinal.mk_le_of_injective (perturbedFiber_injective first)
    simpa only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.continuum] using h

theorem horizontal_continuum_fiber : ∃ y : PlanarArrays,
    Cardinal.mk {x : PlanarArrays // planarShift (1,0) x = y} = Cardinal.continuum :=
  planarAxis_continuum_fiber true

theorem vertical_continuum_fiber : ∃ y : PlanarArrays,
    Cardinal.mk {x : PlanarArrays // planarShift (0,1) x = y} = Cardinal.continuum :=
  planarAxis_continuum_fiber false

end HypersmoothCounterexamples
