import ComparisonProof.PolygonClock
import ComparisonProof.RayTables
import Mathlib.GroupTheory.QuotientGroup.Defs

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev PolygonGroup {r : ℕ} (C : PolygonClock r) :=
  SiteLattice (r + 2) ⧸ C.embed.range

def PolygonClock.projectLattice {r : ℕ} (C : PolygonClock r) :
    SiteLattice (r + 2) →+ PolygonGroup C :=
  QuotientAddGroup.mk' C.embed.range

def PolygonClock.project {r : ℕ} (C : PolygonClock r) (a : Quadrant (r + 2)) :
    PolygonGroup C := C.projectLattice (natLattice a)

theorem natLattice_nsmul {d : ℕ} (n : ℕ) (a : Quadrant d) :
    natLattice (n • a) = n • natLattice a := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    rfl
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, natLattice_add, ih]

theorem PolygonClock.project_add {r : ℕ} (C : PolygonClock r) (a b : Quadrant (r + 2)) :
    C.project (a + b) = C.project a + C.project b := by
  simp [PolygonClock.project, natLattice_add]

theorem PolygonClock.project_zero {r : ℕ} (C : PolygonClock r) : C.project 0 = 0 := by
  change C.projectLattice 0 = 0
  exact C.projectLattice.map_zero

theorem PolygonClock.project_nsmul {r : ℕ} (C : PolygonClock r) (n : ℕ) (a : Quadrant (r + 2)) :
    C.project (n • a) = n • C.project a := by
  change C.projectLattice (natLattice (n • a)) = n • C.projectLattice (natLattice a)
  rw [natLattice_nsmul, map_nsmul]

theorem PolygonClock.project_eq_iff {r : ℕ} (C : PolygonClock r) (a b : Quadrant (r + 2)) :
    C.project a = C.project b ↔ ∃ v, C.embed v = natLattice a - natLattice b :=
  QuotientAddGroup.eq_iff_sub_mem

theorem PolygonClock.infiniteRay {r : ℕ} (C : PolygonClock r) (p : Quadrant (r + 2))
    (escape : ∀ k : ℤ, k ≠ 0 → k • natLattice p ∉ C.embed.range) :
    InfiniteRay (C.project p) := by
  intro n m e
  by_contra neq
  have nz : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
  have he : C.project (n • p) = C.project (m • p) := by
    simpa only [C.project_nsmul] using e
  obtain ⟨v, hv⟩ := (C.project_eq_iff _ _).mp he
  apply escape ((n : ℤ) - (m : ℤ)) nz
  refine ⟨v, hv.trans ?_⟩
  rw [natLattice_nsmul, natLattice_nsmul]
  funext i
  simp [sub_mul, zsmul_eq_mul, nsmul_eq_mul, Pi.smul_apply]

end HypersmoothCounterexamples.Comparisons

