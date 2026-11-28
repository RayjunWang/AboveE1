import ComparisonProof.ParametricTagGrid

set_option autoImplicit false
open Set Filter Topology

namespace HypersmoothCounterexamples.Comparisons

def tagAddress {n : ℕ} (r : ℕ → Cantor) : TagGridAddress n :=
  fun i => r (bitSchedule i.val) (Nat.unpair i.val).2

def oneTagAddress {n : ℕ} (r : Cantor) : TagGridAddress n := fun i => r (Nat.unpair i.val).2

theorem tagGrid_limit (S : (n : ℕ) → TagGrid n)
    (step : ∀ n, (S (n + 1)).coordinateRefines (S n).split) :
    ∃ P : TagRectangle, ∀ (r : ℕ → Cantor) n m,
      P.embed m (r m) ∈ Set.range (((S n).box (tagAddress r)).embed m) := by
  classical
  let V (m : ℕ) (r : Cantor) (n : ℕ) := Set.range (((S n).box (oneTagAddress r)).embed m)
  have nonempty (m : ℕ) (r : Cantor) (n : ℕ) : (V m r n).Nonempty := Set.range_nonempty _
  have compact (m : ℕ) (r : Cantor) (n : ℕ) : IsCompact (V m r n) :=
    ((S n).box (oneTagAddress r)).compactCoordinate m
  have nested (m : ℕ) (r : Cantor) (n : ℕ) : V m r (n + 1) ⊆ V m r n :=
    (step n _ m).trans ((S n).split_refines _ m)
  have available (m : ℕ) (r : Cantor) : ∃ v : Cantor, ∀ n, v ∈ V m r n := by
    have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (V m r)
      (nested m r) (nonempty m r) (compact m r 0) (fun n => (compact m r n).isClosed)
    simpa only [nonempty_def, mem_iInter] using h
  choose e mem using available
  have cont (m : ℕ) : Continuous (e m) := by
    apply continuous_pi
    intro k
    obtain ⟨n, hn, hs⟩ := bitSchedule_unbounded m k
    apply continuous_iff_continuousAt.mpr
    intro r
    have finiteClose (i : ℕ) : ∀ᶠ t in nhds r, t i = r i :=
      (continuous_apply i).continuousAt (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
    have allClose : ∀ᶠ t in nhds r, ∀ i < n + 1, t i = r i :=
      (Filter.eventually_all_finite (finite_lt_nat (n + 1))).mpr (fun i _ => finiteClose i)
    have eq : ∀ᶠ t in nhds r, e m t k = e m r k := allClose.mono fun t ht => by
      have addr : oneTagAddress (n := n + 1) t = oneTagAddress r := by
        funext i
        exact ht _ ((Nat.unpair_right_le i.val).trans_lt i.isLt)
      let a := oneTagAddress (n := n + 1) r
      have left : e m t ∈ Set.range (((S (n+1)).box a).embed m) := by
        simpa only [V, addr] using mem m t (n + 1)
      have left' : e m t ∈ Set.range ((((S n).split).box a).embed (bitSchedule n)) := by
        rw [hs]
        exact step n a m left
      have right' : e m r ∈ Set.range ((((S n).split).box a).embed (bitSchedule n)) := by
        rw [hs]
        exact step n a m (mem m r (n + 1))
      exact (S n).split_decides a left' right' k (Nat.lt_succ_of_le hn)
    exact continuousAt_const.congr (eq.mono fun _ he => he.symm)
  have inj (m : ℕ) : Function.Injective (e m) := by
    intro r t h
    funext j
    by_contra he
    let n := Nat.pair m j
    have neq : ¬ SameTagAddress m (oneTagAddress (n := n + 1) r) (oneTagAddress t) := by
      intro hh
      apply he
      simpa [bitSchedule, oneTagAddress, n] using hh (Fin.last n) (by simp [bitSchedule, n])
    exact Set.disjoint_left.mp ((S (n + 1)).separates _ _ _ neq) (mem m r _) (h ▸ mem m t _)
  let P : TagRectangle := ⟨e, fun m => ((cont m).isClosedEmbedding (inj m)).isEmbedding⟩
  refine ⟨P, fun r n m => ?_⟩
  have eAddr : SameTagAddress m (oneTagAddress (r m)) (tagAddress (n := n) r) := by
    intro i hi
    simp only [oneTagAddress, tagAddress, hi]
  rw [← (S n).coherent m _ _ eAddr]
  exact mem m (r m) n

end HypersmoothCounterexamples.Comparisons
