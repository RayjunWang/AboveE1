import HypersmoothProof.PlanarBlocks

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

abbrev BitFamily (L : Set ℕ) := RamseyCone L → ℕ → Bool

def EvenTailAgreement {L : Set ℕ} (h : BitFamily L) : Prop :=
  ∀ x y : RamseyCone L, (∃ n, ∀ k ≥ n, x.val.val k = y.val.val k) →
    ∃ n, ∀ k ≥ n, h x k = h y k

/-- A pair of finite prefixes ending at a shell boundary, with a common reservoir. -/
structure PlanarFusionPair (L : Set ℕ) where
  depth : ℕ
  seeds : Bool → RamseyCone L
  overlap : ∀ n < depth, ∀ j < n,
    (seeds false).val.val (diagonalStart n+j+1) = (seeds true).val.val (diagonalStart n+j)
  pool : Set ℕ
  pool_subset : pool ⊆ L
  pool_infinite : pool.Infinite
  pool_above : ∀ b i, i < diagonalStart depth → ∀ j ∈ pool, (seeds b).val.val i < j

def PlanarFusionPair.Extends {L : Set ℕ} (p : PlanarFusionPair L)
    (x : Bool → RamseyCone L) : Prop :=
  (∀ b k, k < diagonalStart p.depth → (x b).val.val k = (p.seeds b).val.val k) ∧
  (∀ b k, diagonalStart p.depth ≤ k → (x b).val.val k ∈ p.pool)

namespace PlanarFusionPair

variable {L : Set ℕ}

set_option maxHeartbeats 1000000 in
theorem exists_fusion_step (p : PlanarFusionPair L) (h : BitFamily L) (hh : Measurable h)
    (hEven : EvenTailAgreement h) (bound : ℕ) :
    ∃ (q : PlanarFusionPair L) (k : ℕ), p.depth < q.depth ∧ bound < k ∧
      p.Extends q.seeds ∧ q.pool ⊆ p.pool ∧
      ∀ x, q.Extends x → p.Extends x ∧ h (x false) k = h (x true) k := by
  classical
  let cut := diagonalStart p.depth
  have pre' (b : Bool) := prependIncreasing_cone cut (p.seeds b) p.pool_subset (p.pool_above b)
  choose pre hpre hpre_eq using pre'
  let A (n : ℕ) : Set (RamseyCone p.pool) :=
    {x | ∀ k ≥ n, h (pre false x) k = h (pre true x) k}
  let B (b : Bool) (k : ℕ) : Set (RamseyCone p.pool) := {x | h (pre b x) k = true}
  have hbit (b : Bool) (k : ℕ) : Measurable (fun x => h (pre b x) k) :=
    (measurable_pi_apply k).comp (hh.comp (hpre b).measurable)
  have hA (n : ℕ) : MeasurableSet (A n) := by
    let E (k : ℕ) : Set (RamseyCone p.pool) :=
      if n ≤ k then {x | h (pre false x) k = h (pre true x) k} else univ
    have hE : A n = ⋂ k : ℕ, E k := by ext x; simp [A, E]
    rw [hE]
    apply MeasurableSet.iInter
    intro k
    by_cases hk : n ≤ k
    · simpa only [E, if_pos hk] using measurableSet_eq_fun (hbit false k) (hbit true k)
    · simp [E, hk]
  have hB (b : Bool) (k : ℕ) : MeasurableSet (B b k) :=
    hbit b k (measurableSet_singleton true)
  let Tests : ℕ ⊕ (Bool × ℕ) → Set (RamseyCone p.pool) :=
    Sum.elim A (fun bk => B bk.1 bk.2)
  obtain ⟨M, hMp, hM, htests⟩ := ramsey_read_relative_sets p.pool p.pool_infinite Tests
    (fun i => Sum.rec hA (fun bk => hB bk.1 bk.2) i)
  let r (j : ℕ) := p.depth + j + 1
  obtain ⟨I, hIM, horder, hex, hcolor⟩ :=
    exists_overlap_alphabets r (fun j => Nat.succ_pos _) M hM
  let f (w : BlockProduct p.depth I) : RamseyCone M :=
    ⟨blockTail p.depth I horder w, by
      rintro _ ⟨i, rfl⟩
      exact hIM _ (blocksVal_mem p.depth I w i)⟩
  have hf : Continuous f := (blockTail_continuous p.depth I horder).subtype_mk _
  let lift (x : RamseyCone M) : RamseyCone p.pool := ⟨x.val, x.prop.trans hMp⟩
  let V (n : ℕ) : Set (RamseyCone M) := {x | lift x ∈ A n}
  have hVo (n : ℕ) : IsOpen (V n) := by
    apply subtype_isOpen_of_prefix
    intro x hx
    obtain ⟨len, he⟩ := htests (.inl n)
    exact ⟨len, fun y hy => (he (lift x) (lift y) x.prop y.prop hy).mp hx⟩
  have hCover : (univ : Set (BlockProduct p.depth I)) ⊆ ⋃ n : ℕ, f ⁻¹' V n := by
    intro w _
    have he : ∃ n, ∀ k ≥ n, (pre false (lift (f w))).val.val k =
        (pre true (lift (f w))).val.val k := by
      refine ⟨cut, fun k hk => ?_⟩
      have hkk : cut + (k-cut) = k := by omega
      rw [← hkk, hpre_eq, hpre_eq, prependIncreasing_tail, prependIncreasing_tail]
    obtain ⟨n, hn⟩ := hEven _ _ he
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun n => f ⁻¹' V n)
    (fun n => (hVo n).preimage hf) hCover
  let k := max bound (J.sup id) + 1
  have hFresh : bound < k := by dsimp [k]; omega
  have hAgree (w : BlockProduct p.depth I) : h (pre false (lift (f w))) k =
      h (pre true (lift (f w))) k := by
    have hw := hJ (show w ∈ (univ : Set (BlockProduct p.depth I)) from mem_univ _)
    rw [mem_iUnion] at hw
    obtain ⟨j, hj⟩ := hw
    rw [mem_iUnion] at hj
    obtain ⟨hjJ, hj⟩ := hj
    have hle : j ≤ J.sup id := Finset.le_sup (f := id) hjJ
    exact hj k (by dsimp [k]; omega)
  choose len hlen using fun b : Bool => htests (.inr (b,k))
  let m := max (len false) (len true)+1
  have hm : 0 < m := Nat.succ_pos _
  have hLen (b : Bool) : len b ≤ m := by cases b <;> simp [m] <;> omega
  have hCut (i : ℕ) (hi : i < m) : cut+i < diagonalStart (p.depth+m) := by
    have hgap (n a : ℕ) : diagonalStart n + a ≤ diagonalStart (n+a) := by
      induction a with
      | zero => simp
      | succ a ih =>
        change diagonalStart n + (a+1) ≤ diagonalStart (n+(a+1))
        rw [show n+(a+1) = (n+a)+1 by omega, diagonalStart_succ]
        omega
    exact (Nat.add_lt_add_left hi _).trans_le (hgap p.depth m)
  let complete (u : ∀ j : Fin m, BlockWord p.depth I j.val) : BlockProduct p.depth I :=
    fun j => if hj : j < m then u ⟨j,hj⟩ else (hex j).some
  have hcomplete (u : ∀ j : Fin m, BlockWord p.depth I j.val) (j : Fin m) :
      complete u j.val = u j := by simp [complete, j.isLt]
  let c (u : ∀ j : Fin m, BlockWord p.depth I j.val) :=
    h (pre false (lift (f (complete u)))) k
  obtain ⟨u, v, hoverlap, hSame⟩ := hcolor m hm c
  let side (b : Bool) : ∀ j : Fin m, BlockWord p.depth I j.val := if b then v else u
  let U (b : Bool) := complete (side b)
  let nextSeed (b : Bool) := pre b (lift (f (U b)))
  have hnextSeed (b : Bool) :
      (nextSeed b).val = prependIncreasing cut (p.seeds b).val (blockTail p.depth I horder (U b))
        (fun i hi j => p.pool_above b i hi _
          (hMp (hIM (blockNumber p.depth j) (blocksVal_mem p.depth I (U b) j)))) :=
    hpre_eq b _
  have hseedPrefix (b : Bool) (i : ℕ) (hi : i < cut) :
      (nextSeed b).val.val i = (p.seeds b).val.val i := by
    rw [hnextSeed, prependIncreasing_prefix _ _ _ _ _ hi]
  have hseedTail (b : Bool) (i : ℕ) :
      (nextSeed b).val.val (cut+i) = blocksVal p.depth I (U b) i := by
    rw [hnextSeed, prependIncreasing_tail]
    rfl
  have hbase (b : Bool) (i : ℕ) (hi : cut ≤ i) : (nextSeed b).val.val i ∈ M := by
    rw [← show cut + (i-cut) = i by omega, hseedTail]
    exact hIM _ (blocksVal_mem _ _ _ _)
  have hblock (b : Bool) (j : Fin m) (i : ℕ) (hi : i < p.depth+j.val+1) :
      (nextSeed b).val.val (diagonalStart (p.depth+j.val)+i) = (side b j).val ⟨i,hi⟩ := by
    have hle : cut ≤ diagonalStart (p.depth+j.val)+i :=
      le_trans (diagonalStart_strictMono.monotone (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    rw [← show cut+(diagonalStart (p.depth+j.val)+i-cut) = diagonalStart (p.depth+j.val)+i by omega,
      hseedTail, blocksVal_on_shell]
    exact congrArg (fun z : BlockWord p.depth I j.val => z.val ⟨i,hi⟩) (hcomplete (side b) j)
  have hIne : (I (m-1)).Nonempty := by
    obtain ⟨z⟩ := hex (m-1)
    exact ⟨z.val ⟨0,Nat.succ_pos _⟩, z.property.2 _⟩
  let top := (I (m-1)).max' hIne
  have htop (j a : ℕ) (hj : j < m) (ha : a ∈ I j) : a ≤ top := by
    by_cases he : j = m-1
    · subst j
      exact Finset.le_max' _ _ ha
    · exact (horder j (m-1) (by omega) a ha _ (Finset.max'_mem _ hIne)).le
  let q : PlanarFusionPair L :=
    { depth := p.depth + m
      seeds := nextSeed
      overlap := by
        intro n hn j hj
        by_cases hold : n < p.depth
        · have hidx : diagonalStart n+j+1 < cut := by
            have hb := diagonalStart_strictMono.monotone (show n+1 ≤ p.depth by omega)
            rw [diagonalStart_succ] at hb
            omega
          rw [hseedPrefix false _ hidx, hseedPrefix true _ (by omega)]
          exact p.overlap n hold j hj
        · let t : Fin m := ⟨n-p.depth, by omega⟩
          have ht : p.depth+t.val = n := by dsimp [t]; omega
          have hi₁ : j+1 < p.depth+t.val+1 := by omega
          have hi₂ : j < p.depth+t.val+1 := by omega
          have h₁ := hblock false t (j+1) hi₁
          have h₂ := hblock true t j hi₂
          have he₁ : diagonalStart (p.depth+t.val)+(j+1) = diagonalStart n+j+1 := by
            rw [ht]; omega
          have he₂ : diagonalStart (p.depth+t.val)+j = diagonalStart n+j := by rw [ht]
          rw [← he₁, ← he₂, h₁, h₂]
          exact (hoverlap t).1 ⟨j,hi₂⟩ ⟨j+1,hi₁⟩ rfl
      pool := M ∩ Ioi top
      pool_subset := inter_subset_left.trans (hMp.trans p.pool_subset)
      pool_infinite := tail_infinite hM top
      pool_above := by
        intro b i hi a ha
        by_cases hprei : i < cut
        · rw [hseedPrefix b i hprei]
          exact p.pool_above b i hprei a (hMp ha.1)
        · have he : cut+(i-cut)=i := by omega
          have hj : blockNumber p.depth (i-cut) < m :=
            (blockNumber_lt_iff p.depth (i-cut) m).mpr (by
              change cut+(i-cut) < diagonalStart (p.depth+m)
              rw [he]
              exact hi)
          rw [← he, hseedTail]
          exact (htop _ _ hj (blocksVal_mem _ _ _ _)).trans_lt ha.2 }
  have hdepth : p.depth < q.depth := by dsimp [q]; omega
  have hCutMono : cut ≤ diagonalStart q.depth := diagonalStart_strictMono.monotone hdepth.le
  have hpq : p.Extends q.seeds := ⟨hseedPrefix, fun b i hi => hMp (hbase b i hi)⟩
  have hsubset : q.pool ⊆ p.pool := inter_subset_left.trans hMp
  refine ⟨q,k,hdepth,hFresh,hpq,hsubset, fun x hx => ⟨?_,?_⟩⟩
  · refine ⟨fun b i hi => (hx.1 b i (hi.trans_le hCutMono)).trans (hseedPrefix b i hi), ?_⟩
    intro b i hi
    by_cases hqi : i < diagonalStart q.depth
    · rw [hx.1 b i hqi]
      exact hMp (hbase b i hi)
    · exact hsubset (hx.2 b i (Nat.le_of_not_lt hqi))
  · have recover (b : Bool) : h (x b) k = h (nextSeed b) k := by
      have hDrop (i : ℕ) : (dropIncreasing cut (x b).val).val i ∈ M := by
        change (x b).val.val (cut+i) ∈ M
        by_cases hi : cut+i < diagonalStart q.depth
        · rw [hx.1 b _ hi]
          exact hbase b _ (Nat.le_add_right _ _)
        · exact (hx.2 b _ (Nat.le_of_not_lt hi)).1
      let y : RamseyCone M := ⟨dropIncreasing cut (x b).val, by
        rintro _ ⟨i,rfl⟩; exact hDrop i⟩
      have hyPrefix : ∀ i < len b, (lift y).val.val i = (lift (f (U b))).val.val i := by
        intro i hi
        have hxpre := hx.1 b (cut+i) (hCut i (hi.trans_le (hLen b)))
        rw [hseedTail] at hxpre
        exact hxpre
      have he : pre b (lift y) = x b := by
        apply Subtype.ext
        rw [hpre_eq]
        exact prepend_drop_of_prefix cut _ _
          (fun i hi => ((hx.1 b i (hi.trans_le hCutMono)).trans (hseedPrefix b i hi)).symm)
      have htest := hlen b (lift (f (U b))) (lift y) (f (U b)).prop y.prop hyPrefix
      change (h (nextSeed b) k = true) ↔ (h (pre b (lift y)) k = true) at htest
      rw [he] at htest
      cases h₁ : h (x b) k <;> cases h₂ : h (nextSeed b) k <;> simp [h₁,h₂] at htest ⊢
    rw [recover false, recover true]
    exact hSame.trans (hAgree (complete v))

end PlanarFusionPair

end HypersmoothCounterexamples
