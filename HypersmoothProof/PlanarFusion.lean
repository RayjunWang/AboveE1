import HypersmoothProof.PlanarFusionStep

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples

/-- The chosen shell words have both global overlap and arbitrarily late agreeing bits. -/
theorem planar_fusion {L : Set ℕ} (hL : L.Infinite) (h : BitFamily L)
    (hh : Measurable h) (hEven : EvenTailAgreement h) :
    ∃ x y : RamseyCone L,
      (∀ n j, j < n → x.val.val (diagonalStart n+j+1) = y.val.val (diagonalStart n+j)) ∧
      ∀ a, ∃ k ≥ a, h x k = h y k := by
  classical
  let z : RamseyCone L := ⟨enumerateIncreasing L hL, by simp [RamseyCone]⟩
  let first : PlanarFusionPair L :=
    { depth := 0
      seeds := fun _ => z
      overlap := by simp
      pool := L
      pool_subset := subset_rfl
      pool_infinite := hL
      pool_above := by simp [diagonalStart] }
  have step (s : PlanarFusionPair L × ℕ) :=
    s.1.exists_fusion_step h hh hEven s.2
  let next (s : PlanarFusionPair L × ℕ) : PlanarFusionPair L × ℕ :=
    ⟨(step s).choose, (step s).choose_spec.choose⟩
  let S (n : ℕ) := next^[n] (first, 0)
  let P (n : ℕ) := (S n).1
  let k (n : ℕ) := (S n).2
  have hnext (n : ℕ) : S (n+1) = next (S n) := Function.iterate_succ_apply' _ _ _
  have hstep (n : ℕ) :
      (P n).depth < (P (n+1)).depth ∧ k n < k (n+1) ∧
      (P n).Extends (P (n+1)).seeds ∧ (P (n+1)).pool ⊆ (P n).pool ∧
      ∀ x, (P (n+1)).Extends x →
        (P n).Extends x ∧ h (x false) (k (n+1)) = h (x true) (k (n+1)) := by
    dsimp only [P, k]
    rw [hnext]
    exact (step (S n)).choose_spec.choose_spec
  have hDepth := strictMono_nat_of_lt_succ (fun n => (hstep n).1)
  have hKmono := strictMono_nat_of_lt_succ (fun n => (hstep n).2.1)
  have hDepthGe (n : ℕ) : n ≤ (P n).depth :=
    increasing_index_le ⟨fun j => (P j).depth, hDepth⟩ n
  have hKge (n : ℕ) : n ≤ k n := increasing_index_le ⟨k, hKmono⟩ n
  have hCut (i : ℕ) : i < diagonalStart (P (i+1)).depth :=
    (Nat.lt_succ_self i).trans_le ((hDepthGe (i+1)).trans (diagonalStart_ge _))
  have hSeed (n m : ℕ) (hnm : n ≤ m) (b : Bool) (i : ℕ)
      (hi : i < diagonalStart (P n).depth) :
      ((P m).seeds b).val.val i = ((P n).seeds b).val.val i := by
    refine Nat.le_induction rfl (fun j hj hprev => ?_) m hnm
    have hjcut := diagonalStart_strictMono.monotone (hDepth.monotone hj)
    exact (((hstep j).2.2.1).1 b i (hi.trans_le hjcut)).trans hprev
  let u (b : Bool) (i : ℕ) := ((P (i+1)).seeds b).val.val i
  have hSeedEq (n : ℕ) (b : Bool) (i : ℕ) (hi : i < diagonalStart (P n).depth) :
      u b i = ((P n).seeds b).val.val i := by
    let m := max (i+1) n
    exact (hSeed (i+1) m (le_max_left _ _) b i (hCut i)).symm.trans
      (hSeed n m (le_max_right _ _) b i hi)
  have hu (b : Bool) : StrictMono (u b) := by
    intro i j hij
    rw [hSeedEq _ _ i (hij.trans (hCut j)), hSeedEq _ _ j (hCut j)]
    exact ((P (j+1)).seeds b).val.property hij
  let x (b : Bool) : RamseyCone L := ⟨⟨u b,hu b⟩, by
    rintro _ ⟨i,rfl⟩
    exact ((P (i+1)).seeds b).prop (mem_range_self i)⟩
  have hRestricts (n m : ℕ) (hnm : n ≤ m) (y : Bool → RamseyCone L) :
      (P m).Extends y → (P n).Extends y := by
    refine Nat.le_induction id (fun j hj hprev hcur => ?_) m hnm
    exact hprev ((hstep j).2.2.2.2 y hcur).1
  have hX (n : ℕ) : (P n).Extends x := by
    refine ⟨hSeedEq n, ?_⟩
    intro b i hi
    let m := max n (i+1)
    have him : i < diagonalStart (P (m+1)).depth :=
      (hCut i).trans_le (diagonalStart_strictMono.monotone
        (hDepth.monotone ((le_max_right _ _).trans (Nat.le_succ m))))
    change u b i ∈ (P n).pool
    rw [hSeedEq _ _ _ him]
    exact (hRestricts n m (le_max_left _ _) _ ((hstep m).2.2.1)).2 b i hi
  refine ⟨x false,x true, ?_, ?_⟩
  · intro n j hj
    have hn : n < (P (n+1)).depth := (Nat.lt_succ_self n).trans_le (hDepthGe _)
    have hidx : diagonalStart n + j + 1 < diagonalStart (P (n+1)).depth := by
      have hh := diagonalStart_strictMono.monotone (Nat.succ_le_of_lt hn)
      rw [diagonalStart_succ] at hh
      omega
    change u false _ = u true _
    rw [hSeedEq (n+1) false _ hidx, hSeedEq (n+1) true _ (by omega)]
    exact (P (n+1)).overlap n hn j hj
  · intro a
    exact ⟨k (a+1), (Nat.le_succ a).trans (hKge (a+1)),
      ((hstep a).2.2.2.2 x (hX (a+1))).2⟩

end HypersmoothCounterexamples
