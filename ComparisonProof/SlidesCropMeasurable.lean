import ComparisonProof.SlidesSelection
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem borel_choose_cropWitness {X A : Type*} {D : ℕ} [MeasurableSpace X] [MeasurableSpace A]
    (g₁ g₂ : X → Quadrant D → A) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (code : A → Cantor) (hc : Measurable code) (hci : Function.Injective code)
    (hRelated : ∀ x, ShiftRel D A (g₁ x) (g₂ x)) :
    ∃ (e : ℕ → Quadrant D × Quadrant D) (w : X → ℕ), Measurable w ∧
      ∀ x, forward (e (w x)).1 (g₁ x) = forward (e (w x)).2 (g₂ x) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (Quadrant D × Quadrant D)
  let W (x : X) (n : ℕ) : Prop := forward (e n).1 (g₁ x) = forward (e n).2 (g₂ x)
  have hW (x : X) : ∃ n, W x n := by
    obtain ⟨a,b,hab⟩ := hRelated x
    obtain ⟨n,hn⟩ := he (a,b)
    exact ⟨n,by simpa [W,hn] using hab⟩
  have hmeas (n : ℕ) : MeasurableSet {x | W x n} := by
    have hEq : {x | W x n} =
        ⋂ (v : Quadrant D) (p : ℕ),
          {x | code (g₁ x (v+(e n).1)) p = code (g₂ x (v+(e n).2)) p} := by
      ext x
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h v p
        exact congrArg (fun a => code a p) (congrFun h v)
      · intro h
        funext v
        apply hci
        funext p
        exact h v p
    rw [hEq]
    apply MeasurableSet.iInter
    intro v
    apply MeasurableSet.iInter
    intro p
    exact measurableSet_eq_fun
      ((measurable_pi_apply p).comp (hc.comp ((measurable_pi_apply _).comp hg₁)))
      ((measurable_pi_apply p).comp (hc.comp ((measurable_pi_apply _).comp hg₂)))
  exact ⟨e,fun x => Nat.find (hW x),measurable_find hW hmeas,fun x => Nat.find_spec (hW x)⟩

theorem ramsey_read_nat_functions {J : Type*} [Countable J] (g : J → Increasing → ℕ)
    (hg : ∀ j, Measurable (g j)) :
    ∃ M : Set ℕ, M.Infinite ∧ ∀ j, Continuous (fun x : RamseyCone M => g j x.val) := by
  let C (p : J × ℕ) : Set Increasing := {x | g p.1 x = p.2}
  have hm (p : J × ℕ) : MeasurableSet (C p) := hg p.1 (measurableSet_singleton p.2)
  obtain ⟨M,_,hM,hCut⟩ := ramsey_read_borel_sets C hm univ infinite_univ
  refine ⟨M,hM,fun j => continuous_of_prefix_locally _ ?_⟩
  intro x
  obtain ⟨n,hn⟩ := hCut (j,g j x.val)
  refine ⟨n,fun y hy => ?_⟩
  exact (hn x.val x.property y.val y.property hy).mp rfl

theorem continuous_shellWord_apply (n : ℕ) (q : Fin (n+1)) :
    Continuous (fun s : Increasing => shellWord s n q) :=
  (continuous_apply (siteIndex (n-q.val,q.val))).comp continuous_subtype_val

theorem continuous_unmarkedWords {k : ℕ} {I : SlideAlphabets k} :
    Continuous (fun x : slideBox I => unmarkedWords x.property) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  apply continuous_pi
  intro q
  exact (continuous_shellWord_apply n _).comp ((continuous_apply j).comp continuous_subtype_val)

theorem bounded_continuous_nat_range {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℕ} (hf : Continuous f) :
    ∃ M, ∀ x, f x ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_range hf).bddAbove
  exact ⟨M,fun x => hM (mem_range_self x)⟩

theorem stable_finite_output_patterns {k D : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (hk : 0 < k)
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f) (b Q : ℕ → ℕ)
    {M : Set ℕ} (hM : M.Infinite) :
    ∃ I : SlideAlphabets k, orderedSlideAlphabets I b ∧ (∀ n j, (I n j : Set ℕ) ⊆ M) ∧
    (Finite A → ∀ (l : ℕ) (x y : TesterSpace k), x ∈ slideBox I → y ∈ slideBox I →
      agreeBefore l x y → ∀ v : Quadrant D, (∀ i, v i ≤ Q l) → f x v = f y v) := by
  let Site (l : ℕ) := Fin D → Fin (Q l+1)
  let patt (l : ℕ) (s : Increasing) (v : Site l) : A :=
    f (readPackedTester hk none false s) (fun i => (v i).val)
  have hpatt (l : ℕ) : Measurable (patt l) :=
    measurable_pi_lambda _ fun v =>
      (measurable_pi_apply (fun i => (v i).val)).comp
        (hf.comp (measurable_readPackedTester hk none false))
  let P (l : ℕ) (stem : Finset ℕ) (pool : Set ℕ) : Prop :=
    Finite A → ∀ s ⊆ stem, ∀ x ∈ ramseyNeighborhood s pool,
      ∀ y ∈ ramseyNeighborhood s pool, patt l x = patt l y
  have hThin (n : ℕ) (state : RamseyStage M) :
      ∃ R ⊆ state.pool, R.Infinite ∧ P n state.stem R := by
    classical
    by_cases hFinite : Finite A
    · letI : Finite A := hFinite
      let Q' (s : Finset ℕ) (R : Set ℕ) : Prop :=
        ∀ x ∈ ramseyNeighborhood s R, ∀ y ∈ ramseyNeighborhood s R, patt n x = patt n y
      have hmono (s : Finset ℕ) (L R : Set ℕ) (hRL : R ⊆ L) : Q' s L → Q' s R :=
        fun h x hx y hy => h x (ramseyNeighborhood_mono s hRL hx) y
          (ramseyNeighborhood_mono s hRL hy)
      have hthin (s : Finset ℕ) (hs : s ∈ state.stem.powerset)
          (R : Set ℕ) (hR : R ⊆ state.pool) (hRI : R.Infinite) :
          ∃ T ⊆ R, T.Infinite ∧ Q' s T := by
        apply finite_ramsey_constant (hpatt n) s hRI
        intro x hx y hy
        exact state.stem_below x (Finset.mem_powerset.mp hs hx) y (hR hy)
      obtain ⟨R,hR,hRI,hprop⟩ := thin_finset _ Q' hmono state.pool state.infinite_pool hthin
      exact ⟨R,hR,hRI,fun _ s hs => hprop s (Finset.mem_powerset.mpr hs)⟩
    · exact ⟨state.pool,subset_rfl,state.infinite_pool,fun h => (hFinite h).elim⟩
  obtain ⟨I,hI,hIM,hP⟩ := selectSlideAlphabets hM b P hThin
  refine ⟨I,hI,hIM,fun hFinite l x y hx hy hxy v hv => ?_⟩
  obtain ⟨stem,pool,hP,hs,hp⟩ := hP l
  obtain ⟨st,hst,hxG,hyG⟩ :=
    packedPlain_mem_neighborhood hk hI (unmarkedWords hx) l hs hp
  have he (n : ℕ) (hn : n<l) (j : Fin k) : unmarkedWords hx n j = unmarkedWords hy n j := by
    apply Subtype.ext
    funext q
    exact congrFun (hxy n hn j) _
  have hpat := hP hFinite st hst _ hxG _ (hyG (unmarkedWords hy) he)
  have hApp := congrFun hpat (fun i : Fin D => (⟨v i,Nat.lt_succ_of_le (hv i)⟩ : Fin (Q l+1)))
  unfold patt at hApp
  rw [read_unmarkedWords hk hI hx false,read_unmarkedWords hk hI hy false] at hApp
  exact hApp

end HypersmoothCounterexamples.Comparisons

