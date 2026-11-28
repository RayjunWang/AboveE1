import ComparisonProof.BenchCofinalFinite
import ComparisonProof.PeriodsCrop

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HypersmoothCounterexamples.Comparisons

universe u

abbrev BlockOffset {d : ℕ} (m : Quadrant d) :=
  (i : Fin d) → Fin (m i)

def blockOffsetSite {d : ℕ} {m : Quadrant d} (o : BlockOffset m) : Quadrant d :=
  fun i => (o i).val

def blockScale {d : ℕ} (m a : Quadrant d) : Quadrant d :=
  fun i => m i * a i

def blockDiv {d : ℕ} (m a : Quadrant d) : Quadrant d :=
  fun i => a i / m i

def blockMod {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i) (a : Quadrant d) :
    BlockOffset m :=
  fun i => ⟨a i % m i, Nat.mod_lt _ (hm i)⟩

theorem blockScale_zero {d : ℕ} (m : Quadrant d) : blockScale m 0 = 0 := by
  funext i
  simp [blockScale]

theorem blockScale_add {d : ℕ} (m a b : Quadrant d) :
    blockScale m (a+b) = blockScale m a + blockScale m b := by
  funext i
  simp [blockScale, Nat.mul_add]

theorem block_div_mod {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i) (a : Quadrant d) :
    blockScale m (blockDiv m a) + blockOffsetSite (blockMod m hm a) = a := by
  funext i
  exact Nat.div_add_mod (a i) (m i)

def ScaledActionRel {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (m : Quadrant d) (x y : X) : Prop :=
  ∃ a b : Quadrant d, blockScale m a +ᵥ x = blockScale m b +ᵥ y

/-- A rectangular submonoid sees only finitely many classes in any forward orbit. -/
theorem hypersmooth_of_scaled_crops {d : ℕ} {X : Type u}
    [MeasurableSpace X] [AddAction (Quadrant d) X]
    (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (hF : Hypersmooth (ScaledActionRel (X := X) m)) :
    Hypersmooth (ActionRel (d := d) (X := X)) := by
  classical
  obtain ⟨g,hg,hEg⟩ := bench_hypersmooth_iff_borelReducible_E1.mp hF
  apply bench_commonFuture_of_finite_orbit_refinement hT g hg
  · intro x y he
    obtain ⟨a,b,hab⟩ := (hEg x y).mpr he
    exact ⟨blockScale m a, blockScale m b, hab⟩
  · intro x
    let R : Finset (Quadrant d) := Finset.univ.image (blockOffsetSite (m := m))
    refine ⟨R, ?_⟩
    intro a
    let b := blockOffsetSite (blockMod m hm a)
    refine ⟨b, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hEg _ _).mp ?_⟩
    refine ⟨0, blockDiv m a, ?_⟩
    rw [blockScale_zero, zero_vadd, ← add_vadd, block_div_mod]

end HypersmoothCounterexamples.Comparisons
