import ComparisonProof.SlidesPairs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def slideLinearMap {D k : ℕ} (T : SlideMatrix D k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun := slideMatReal T
  map_add' := by
    intro a b
    funext i
    simp only [slideMatReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    funext i
    change (∑ j : Fin k, (T i j : ℝ) * (r * a j)) = r * ∑ j : Fin k, (T i j : ℝ) * a j
    rw [Finset.mul_sum]
    congr 1
    funext j
    ring

theorem slide_image_rank_bound {D k : ℕ} (hk : 1 ≤ k) (T : SlideMatrix D k)
    (hinj : Function.Injective (slideMatReal T))
    (hOrthant : ∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) :
    k ≤ D - 1 := by
  have hlin : Function.Injective (slideLinearMap T) := hinj
  have hle : k ≤ D := by
    simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hlin
  let i₀ : Fin D := ⟨0,by omega⟩
  have hproper : LinearMap.range (slideLinearMap T) ≠ ⊤ := by
    intro h
    have hOne : (fun _ : Fin D => (1 : ℝ)) ∈ LinearMap.range (slideLinearMap T) := by
      rw [h]
      exact Submodule.mem_top
    have hzero := hOrthant _ hOne (fun _ => by norm_num)
    have hz : (1 : ℝ) = 0 := congrFun hzero i₀
    norm_num at hz
  have hlt := Submodule.finrank_lt hproper
  rw [LinearMap.finrank_range_of_inj hlin, Module.finrank_fin_fun, Module.finrank_fin_fun] at hlt
  omega

theorem slideMatrix_columns_bound {k D N : ℕ} {a a' : Fin k → Quadrant D}
    (hCrop : ∀ j i, a j i ≤ cropBound N ∧ a' j i ≤ cropBound N) :
    ∀ i j, (slideMatrix a a' i j).natAbs ≤ cropBound N := by
  intro i j
  obtain ⟨ha,hb⟩ := hCrop j i
  change ((a' j i : ℤ) - (a j i : ℤ)).natAbs ≤ cropBound N
  omega

/-- The endpoint transport needed when a prescribed displacement is nonnegative. -/
def PositiveCorridorTransport {k D : ℕ} {A : Type*}
    (f : TesterSpace k → Quadrant D → A) (b K : ℕ → ℕ)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D) :
    Prop :=
  ∀ c : IntSite k, coefficientWithin (slideMatrix a a') N (K N) c →
    (∀ i, 0 ≤ slideMatInt (slideMatrix a a') c i) →
    ∀ (j : Fin k), c j ≠ 0 → ∀ x y : TesterSpace k, corridorPair I head b N j false x y →
    ∀ v : Quadrant D, (∀ i, 2 * K N ≤ v i) → ∀ l ≥ N,
    ∃ x' y' : TesterSpace k, x' ∈ slideBox I ∧ y' ∈ slideBox I ∧ agreeBefore l x' y' ∧
      f x v = f x' (fun i => v i + (slideMatInt (slideMatrix a a') c i).toNat) ∧
      f y v = f y' (fun i => v i + (slideMatInt (slideMatrix a a') c i).toNat)

theorem agreeBefore_of_le {k n m : ℕ} {p q : TesterSpace k} (h : agreeBefore m p q) (hle : n ≤ m) :
    agreeBefore n p q := fun i hi j => h i (hi.trans_le hle) j

theorem stabilized_displacements_rank_of_positive_transport {k D : ℕ} (hk : 1 ≤ k)
    {A : Type*} [MeasurableSpace A]
    (f : TesterSpace k → Quadrant D → A)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a')
    (hTransport : PositiveCorridorTransport f b K I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧ k ≤ D - 1 := by
  classical
  dsimp only
  obtain ⟨hI,hhead,hN,hCont,_,hCrop,_⟩ := hStabilized
  let T := slideMatrix a a'
  have hBad : ¬ badSlideMatrix T := by
    intro hbad
    obtain ⟨c,hc,hnonneg,hWithin⟩ :=
      hChoices N hN T (slideMatrix_columns_bound hCrop) hbad
    have hsupport : ∃ j, c j ≠ 0 := by
      by_contra! h
      apply hc
      funext j
      exact h j
    obtain ⟨j,hj⟩ := hsupport
    obtain ⟨x,y,hxy⟩ := exists_corridorPair hI hBounds hhead N j false
    have hEq (v : Quadrant D) (hv : ∀ i, 2 * K N ≤ v i) : f x v = f y v := by
      apply hInjective
      funext p
      let w : Quadrant D := fun i => v i + (slideMatInt T c i).toNat
      obtain ⟨l,hl⟩ := slideBox_uniform_prefix hI (hCont w p)
      obtain ⟨x',y',hx',hy',hagree,hx,hy⟩ :=
        hTransport c hWithin hnonneg j hj x y hxy v hv (max l N) (le_max_right _ _)
      change f x v = f x' w at hx
      change f y v = f y' w at hy
      rw [hx,hy]
      exact hl x' y' hx' hy' (agreeBefore_of_le hagree (le_max_left _ _))
    have hRelated : ShiftRel D A (f x) (f y) := by
      refine ⟨fun _ => 2 * K N,fun _ => 2 * K N,?_⟩
      funext v
      exact hEq _ (fun i => Nat.le_add_left (2 * K N) (v i))
    exact corridorPair_not_testerRel hxy ((hReduces _ _).mpr hRelated)
  have hInject : Function.Injective (slideMatReal T) :=
    not_not.mp (fun h => hBad (Or.inl h))
  have hOrthant : ∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0 := by
    intro v hv hnonneg
    by_contra hv'
    exact hBad (Or.inr ⟨v,hv,hv',hnonneg⟩)
  exact ⟨hInject,hOrthant,slide_image_rank_bound hk T hInject hOrthant⟩

end HypersmoothCounterexamples.Comparisons

