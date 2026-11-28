import ComparisonProof.ParametricFiniteThinning
import ComparisonProof.TaggedReadingBridge

set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter Topology

namespace HypersmoothCounterexamples.Comparisons

structure ParametricStage (n : ℕ) where
  grid : TagGrid n
  stem : Finset ℕ
  pool : Set ℕ
  infinitePool : pool.Infinite
  aboveStem : Above stem pool

structure ParametricStageDecision {n : ℕ} (s : ParametricStage n)
    (C : Set (Increasing × TesterTags)) where
  grid : TagGrid n
  pool : Set ℕ
  pool_subset : pool ⊆ s.pool
  infinitePool : pool.Infinite
  refines : grid.coordinateRefines s.grid
  decided : ∀ a ⊆ s.stem, ∀ v, ProductRamseyDecision C a pool (grid.box v)

noncomputable def decideParametricStage (hom : ParametricHomogeneity)
    {n : ℕ} (s : ParametricStage n) {C : Set (Increasing × TesterTags)} (hC : MeasurableSet C) :
    ParametricStageDecision s C := by
  classical
  have existsDecision : Nonempty (ParametricStageDecision s C) := by
    obtain ⟨L, Q, hL, hInf, hQ, h⟩ := finiteProductRamseyDecisions hom hC s.grid s.pool s.infinitePool
      (s.stem.powerset ×ˢ (Finset.univ : Finset (TagGridAddress n))) (fun p hp => by
        have hsub := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
        exact fun i hi => s.aboveStem i (hsub hi))
    exact ⟨⟨Q, L, hL, hInf, hQ, fun a ha v => h (a,v) (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ha, Finset.mem_univ _⟩)⟩⟩
  exact Classical.choice existsDecision

noncomputable def ParametricStageDecision.nextInt {n : ℕ} {s : ParametricStage n}
    {C : Set (Increasing × TesterTags)} (D : ParametricStageDecision s C) : ℕ :=
  D.infinitePool.nonempty.choose

theorem ParametricStageDecision.nextInt_mem {n : ℕ} {s : ParametricStage n}
    {C : Set (Increasing × TesterTags)} (D : ParametricStageDecision s C) : D.nextInt ∈ D.pool :=
  D.infinitePool.nonempty.choose_spec

noncomputable def ParametricStageDecision.advance {n : ℕ} {s : ParametricStage n}
    {C : Set (Increasing × TesterTags)} (D : ParametricStageDecision s C) : ParametricStage (n + 1) := by
  classical
  refine ⟨D.grid.split, insert D.nextInt s.stem, D.pool ∩ Ioi D.nextInt,
    tail_infinite D.infinitePool _, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hb.2
  · exact s.aboveStem a ha b (D.pool_subset hb.1)

theorem homogeneous_gives_parametricReading (hom : ParametricHomogeneity) : ParametricReading := by
  classical
  intro q hq
  let index : ℕ → ℕ × ℕ := Nat.unpair
  let C (n : ℕ) : Set (Increasing × TesterTags) := {p | q (index n).1 p = (index n).2}
  have hC (n : ℕ) : MeasurableSet (C n) := (measurableSet_singleton _).preimage (hq _)
  let S : (n : ℕ) → ParametricStage n := fun n => Nat.rec
    (motive := fun n => ParametricStage n)
    ⟨TagGrid.start TagRectangle.initial, ∅, univ, infinite_univ, by simp [Above]⟩
    (fun j s => (decideParametricStage hom s (hC j)).advance) n
  let D (n : ℕ) := decideParametricStage hom (S n) (hC n)
  let m (n : ℕ) := (D n).nextInt
  have stemStep (n : ℕ) : (S (n + 1)).stem = insert (m n) (S n).stem := rfl
  have poolStep (n : ℕ) : (S (n + 1)).pool = (D n).pool ∩ Ioi (m n) := rfl
  have hpool : Antitone (fun n => (S n).pool) := antitone_nat_of_succ_le fun n => by
    rw [poolStep]
    exact inter_subset_left.trans (D n).pool_subset
  have stems (n : ℕ) : (S n).stem = (Finset.range n).image m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stemStep, ih, Finset.range_add_one, Finset.image_insert]
  have picked (n : ℕ) : m n ∈ (S n).pool := (D n).pool_subset (D n).nextInt_mem
  have ord : StrictMono m := by
    intro i j hj
    have he : m i ∈ (S j).stem := by rw [stems]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hj, rfl⟩
    exact (S j).aboveStem _ he _ (picked j)
  let M := range m
  let T (n : ℕ) : TagGrid n := (D n).grid
  obtain ⟨P, inCell⟩ := tagGrid_limit T (fun n => (D (n + 1)).refines)
  refine ⟨M, infinite_range_of_injective ord.injective, P, fun j => ?_⟩
  let embed (r : TesterTags) : TesterTags := fun i => P.embed i (r i)
  have emb : Topology.IsEmbedding embed := by
    apply (continuous_pi fun i => (P.embedding i).continuous.comp (continuous_apply i)).isClosedEmbedding
      (fun x y h => funext fun i => (P.embedding i).injective (congrFun h i)) |>.isEmbedding
  have full : range embed = P.carrier := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      exact fun i => mem_range_self _
    · intro h
      choose t ht using h
      exact ⟨t, funext ht⟩
  let e (x : RamseyCone M × TesterTags) : Increasing × TesterTags := (x.1.val, embed x.2)
  have ei : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal.prodMap emb
  have rng : range e = RamseyCone M ×ˢ P.carrier := by
    rw [← full]
    ext p
    rcases p with ⟨x,r⟩
    constructor
    · rintro ⟨⟨s,t⟩, hp⟩
      exact ⟨(congrArg Prod.fst hp) ▸ s.property, ⟨t, congrArg Prod.snd hp⟩⟩
    · rintro ⟨hx, t, rfl⟩
      exact ⟨(⟨x,hx⟩,t), rfl⟩
  rw [← rng, ← image_univ, ei.isInducing.continuousOn_image_iff, continuousOn_univ]
  let eval := q j ∘ e
  change Continuous eval
  apply continuous_iff_continuousAt.mpr
  intro x
  let n := Nat.pair j (eval x)
  have nIndex : index n = (j, eval x) := Nat.unpair_pair _ _
  let a := (S n).stem.filter (fun i => i ∈ range x.1.val.val)
  let v := tagAddress (n := n) x.2
  have hSub : a ⊆ (S n).stem := Finset.filter_subset _ _
  have coneMem (z : RamseyCone M) (h : ((S n).stem.filter fun i => i ∈ range z.val.val) = a) :
      z.val ∈ ramseyNeighborhood a (D n).pool := by
    constructor
    · intro i hi
      have hi' : i ∈ (S n).stem.filter fun i => i ∈ range z.val.val := by rwa [h]
      exact (Finset.mem_filter.mp hi').2
    · intro i hi
      obtain ⟨k, rfl⟩ := z.property hi
      by_cases hk : k < n
      · left
        rw [← h]
        exact Finset.mem_filter.mpr ⟨by rw [stems]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, hi⟩
      · right
        have hh : n ≤ k := Nat.le_of_not_gt hk
        by_cases he : n = k
        · subst k
          exact (D n).nextInt_mem
        · have hp := hpool (show n + 1 ≤ k from by omega) (picked k)
          change m k ∈ (S (n + 1)).pool at hp
          rw [poolStep] at hp
          exact hp.1
  have inBox (z : RamseyCone M × TesterTags) (he : tagAddress (n := n) z.2 = v) :
      (e z).2 ∈ ((T n).box v).carrier := by
    intro i
    rw [← he]
    exact inCell z.2 n i
  have thisMem : e x ∈ ramseyNeighborhood a (D n).pool ×ˢ ((T n).box v).carrier :=
    ⟨coneMem x.1 rfl, inBox x rfl⟩
  have hColor : ramseyNeighborhood a (D n).pool ×ˢ ((T n).box v).carrier ⊆ C n := by
    rcases (D n).decided a hSub v with h | h
    · exact h
    · have bad := h thisMem
      exact (bad (by change q (index n).1 (e x) = (index n).2; simp only [nIndex, eval, Function.comp_apply])).elim
  let b := (S n).stem.sup (fun i => i + 1)
  have prefixEventually (i : ℕ) : ∀ᶠ z in nhds x, z.1.val.val i = x.1.val.val i :=
    (((continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))).continuousAt)
      (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
  have tagEventually (i : Fin n) : ∀ᶠ z in nhds x,
      z.2 (bitSchedule i.val) (Nat.unpair i.val).2 = v i :=
    (((continuous_apply (Nat.unpair i.val).2).comp ((continuous_apply (bitSchedule i.val)).comp
      continuous_snd)).continuousAt) (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
  have closePrefix := (Filter.eventually_all_finite (finite_lt_nat b)).mpr fun i _ => prefixEventually i
  have closeTags := Filter.eventually_all.mpr tagEventually
  have const : ∀ᶠ z in nhds x, eval z = eval x := (closePrefix.and closeTags).mono fun z hz => by
    have ha : ((S n).stem.filter fun i => i ∈ range z.1.val.val) = a := by
      ext i
      simp only [a, Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      exact range_below_of_prefix (x := x.1.val) (y := z.1.val) (B := b) hz.1
        ((Nat.lt_succ_self _).trans_le (Finset.le_sup hi))
    have htag : tagAddress (n := n) z.2 = v := funext hz.2
    have h := hColor (show e z ∈ ramseyNeighborhood a (D n).pool ×ˢ ((T n).box v).carrier from
      ⟨coneMem z.1 ha, inBox z htag⟩)
    change q (index n).1 (e z) = (index n).2 at h
    simpa only [nIndex, eval, Function.comp_apply] using h
  exact continuousAt_const.congr (const.mono fun _ h => h.symm)

end HypersmoothCounterexamples.Comparisons
