import ComparisonProof.PolygonClockGeometry

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def polygonMass {r : ℕ} (x : SiteLattice r) : ℤ :=
  ∑ i : Fin r, (((i.val : ℤ) + 2) * ((i.val : ℤ) + 1)) * x i

def polygonUnit (r : ℕ) : SiteLattice r := fun _ => 1

def polygonDenom (r : ℕ) : ℤ := 1 + polygonScale r * polygonMass (polygonUnit r)

theorem polygonDenom_positive (r : ℕ) : 0 < polygonDenom r := by
  have h : 0 ≤ polygonMass (polygonUnit r) := by
    unfold polygonMass polygonUnit
    exact Finset.sum_nonneg fun i _ => by positivity
  have hscale : 0 ≤ polygonScale r := by unfold polygonScale; positivity
  unfold polygonDenom
  have := mul_nonneg hscale h
  omega

def polygonInput {r : ℕ} (x : SiteLattice r) : SiteLattice r :=
  polygonDenom r • x - (polygonScale r * polygonMass x) • polygonUnit r

def polygonEmbedding (r : ℕ) : SiteLattice r →+ SiteLattice (r + 2) where
  toFun x := polygonExtend (polygonInput x)
  map_zero' := by simp [polygonInput, polygonMass, polygonExtend_zero]
  map_add' x y := by
    rw [← polygonExtend_add]
    congr 1
    funext j
    have h : polygonMass (x + y) = polygonMass x + polygonMass y := by
      simp [polygonMass, mul_add, Finset.sum_add_distrib]
    change polygonDenom r * (x j + y j) - (polygonScale r * polygonMass (x + y)) * 1 =
      (polygonDenom r * x j - (polygonScale r * polygonMass x) * 1) +
      (polygonDenom r * y j - (polygonScale r * polygonMass y) * 1)
    rw [h]
    ring

theorem polygonEmbedding_moment_zero {r : ℕ} (x : SiteLattice r) :
    polygonMoment 0 (polygonEmbedding r x) = 0 :=
  polygonMoment_extend_zero (polygonInput x)

theorem polygonEmbedding_moment_one {r : ℕ} (x : SiteLattice r) :
    polygonMoment 1 (polygonEmbedding r x) = 0 :=
  polygonMoment_extend_one (polygonInput x)

theorem polygonForm_embedding {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (x : SiteLattice r) :
    polygonForm a j (polygonEmbedding r x) = polygonDenom r * x j := by
  rw [polygonForm_on_moments a j _ (polygonEmbedding_moment_zero x)
    (polygonEmbedding_moment_one x)]
  change polygonScale r * polygonMoment 2 (polygonExtend (polygonInput x)) +
    polygonInput x j = _
  rw [polygonMoment_extend_two]
  change polygonScale r * polygonMass (polygonInput x) + polygonInput x j = _
  have hw (a b : ℤ) (y z : SiteLattice r) :
      polygonMass (a • y - b • z) = a * polygonMass y - b * polygonMass z := by
    unfold polygonMass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (((i.val : ℤ) + 2) * ((i.val : ℤ) + 1)) * (a * y i - b * z i) = _
    ring
  unfold polygonInput
  rw [hw]
  change polygonScale r * (polygonDenom r * polygonMass x -
    polygonScale r * polygonMass x * polygonMass (polygonUnit r)) +
    (polygonDenom r * x j - polygonScale r * polygonMass x * 1) = _
  unfold polygonDenom
  ring

theorem polygonEmbedding_injective (r : ℕ) : Function.Injective (polygonEmbedding r) := by
  intro x y h
  funext j
  have he := congrArg (polygonForm (0 : Fin (r + 1)) j) h
  simp only [polygonForm_embedding] at he
  exact (mul_right_inj' (polygonDenom_positive r).ne').mp he

def polygonMin {r : ℕ} (j : Fin r) (x : SiteLattice (r + 2)) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty fun a => polygonForm a j x

theorem polygonMin_le {r : ℕ} (j : Fin r) (x : SiteLattice (r + 2)) (a : Fin (r + 1)) :
    polygonMin j x ≤ polygonForm a j x :=
  Finset.inf'_le _ (Finset.mem_univ a)

theorem le_polygonMin {r : ℕ} (j : Fin r) (x : SiteLattice (r + 2)) {n : ℤ}
    (h : ∀ a : Fin (r + 1), n ≤ polygonForm a j x) : n ≤ polygonMin j x :=
  Finset.le_inf' _ _ fun a _ => h a

theorem polygonForm_translation {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x y : SiteLattice (r + 2)) (v : SiteLattice r) (hxy : x - y = polygonEmbedding r v) :
    polygonForm a j x = polygonForm a j y + polygonDenom r * v j := by
  have hx : x = y + polygonEmbedding r v := by rw [← hxy]; abel
  conv_lhs => rw [hx]
  unfold polygonForm
  rw [normalValue_add]
  change polygonForm a j y + polygonForm a j (polygonEmbedding r v) = _
  rw [polygonForm_embedding]
  rfl

theorem polygonMin_translation {r : ℕ} (j : Fin r)
    (x y : SiteLattice (r + 2)) (v : SiteLattice r) (hxy : x - y = polygonEmbedding r v) :
    polygonMin j x = polygonMin j y + polygonDenom r * v j := by
  apply le_antisymm
  · have hp : polygonMin j x - polygonDenom r * v j ≤ polygonMin j y := by
      apply le_polygonMin
      intro a
      have h := polygonMin_le j x a
      rw [polygonForm_translation a j x y v hxy] at h
      omega
    omega
  · apply le_polygonMin
    intro a
    rw [polygonForm_translation a j x y v hxy]
    exact add_le_add_left (polygonMin_le j y a) _

end HypersmoothCounterexamples.Comparisons
