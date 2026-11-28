import ComparisonProof.SiteAxis

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev SiteLattice (d : ℕ) := Fin d → ℤ

/-- Extra dimensions for the polygon code. The lattice embedding determines
the translation rule, and each specified boundary ray stabilizes the clock. -/
structure PolygonClock (r : ℕ) where
  embed : SiteLattice r →+ SiteLattice (r + 2)
  embed_injective : Function.Injective embed
  time : Quadrant (r + 2) → Quadrant r
  translate :
    ∀ a b v, natLattice a - natLattice b = embed v →
      natLattice (time a) - natLattice (time b) = v
  grows : ∀ m : ℕ, ∃ n : ℕ, ∀ a, (∀ i, n ≤ a i) → ∀ j, m ≤ time a j
  axis : Fin (r + 2)
  axis_escape : ∀ k : ℤ, k ≠ 0 → k • natLattice (axisSite axis 1) ∉ embed.range
  axis_stable : ∀ a, ∃ (s : Quadrant r) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → time (a + n • axisSite axis 1) = s
  axis_zero : ∀ n : ℕ, time (n • axisSite axis 1) = 0
  positive_escape :
    ∀ L : Fin (r + 2) → ℤ, TwoSidedNormal L →
      ∃ p : Quadrant (r + 2), (∀ i, 0 < p i) ∧ NormalValue L (natLattice p) = 0 ∧
        ∀ k : ℤ, k ≠ 0 → k • natLattice p ∉ embed.range
  level_stable :
    ∀ L : Fin (r + 2) → ℤ, TwoSidedNormal L →
      ∃ p : Quadrant (r + 2), NormalValue L (natLattice p) = 0 ∧
        (∀ k : ℤ, k ≠ 0 → k • natLattice p ∉ embed.range) ∧
        ∀ a, ∃ (s : Quadrant r) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → time (a + n • p) = s

end HypersmoothCounterexamples.Comparisons

