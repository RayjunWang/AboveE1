import ComparisonProof.SlidesPackedBoxes
import ComparisonProof.SlidesTaggedCollapse

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem exists_uniform_word_tag_prefix {W : ℕ → Type*}
    [∀ n, TopologicalSpace (W n)] [∀ n, CompactSpace (W n)]
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {g : (∀ n, W n) × (ℕ → Cantor) → A} (hg : Continuous g) :
    ∃ N D : ℕ, ∀ (w w' : ∀ n, W n) (r r' : ℕ → Cantor),
      (∀ n < N, w n = w' n) → (∀ m p, p < D → r m p = r' m p) →
      g (w,r) = g (w',r') := by
  classical
  let FG := (∀ n, W n) × ((ℕ × ℕ) → Bool)
  let enc (z : FG) : (∀ n, W n) × (ℕ → Cantor) := (z.1,fun m p => z.2 (m,p))
  have henc : Continuous enc := continuous_fst.prodMk <|
    continuous_pi fun m => continuous_pi fun p => (continuous_apply (m,p)).comp continuous_snd
  let G := g ∘ enc
  have hG : Continuous G := hg.comp henc
  have h (x : FG) :
      ∃ (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (U : ∀ n, Set (W n))
        (V : ℕ × ℕ → Set Bool),
        (∀ n ∈ S, IsOpen (U n) ∧ x.1 n ∈ U n) ∧
        (∀ p ∈ T, IsOpen (V p) ∧ x.2 p ∈ V p) ∧
        ((S:Set ℕ).pi U) ×ˢ ((T:Set (ℕ × ℕ)).pi V) ⊆ {z | G z = G x} := by
    obtain ⟨U₀,V₀,hU₀,hV₀,hxU,hxV,hsub⟩ :=
      isOpen_prod_iff.mp ((isOpen_discrete ({G x}:Set A)).preimage hG) x.1 x.2 (by simp)
    obtain ⟨S,U,hU,hS⟩ := isOpen_pi_iff.mp hU₀ x.1 hxU
    obtain ⟨T,V,hV,hT⟩ := isOpen_pi_iff.mp hV₀ x.2 hxV
    refine ⟨S,T,U,V,hU,hV,fun z hz => ?_⟩
    simpa using hsub ⟨hS hz.1,hT hz.2⟩
  choose S T U V hU hV hSub using h
  let R (x : FG) := ((S x : Set ℕ).pi (U x)) ×ˢ ((T x : Set (ℕ × ℕ)).pi (V x))
  have hOpen (x : FG) : IsOpen (R x) :=
    (isOpen_set_pi (S x).finite_toSet (fun n hn => (hU x n hn).1)).prod
      (isOpen_set_pi (T x).finite_toSet (fun p hp => (hV x p hp).1))
  have hCover : (univ : Set FG) ⊆ ⋃ x, R x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,⟨fun n hn => (hU x n hn).2,fun p hp => (hV x p hp).2⟩⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover R hOpen hCover
  let N := J.sup (fun x => (S x).sup id) + 1
  let D := J.sup (fun x => (T x).sup Prod.snd) + 1
  refine ⟨N,D,fun w w' r r' hw hr => ?_⟩
  let x : FG := (w,fun p => r p.1 p.2)
  let y : FG := (w',fun p => r' p.1 p.2)
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ (show x ∈ univ from mem_univ _))
  obtain ⟨hzJ,hxz⟩ := mem_iUnion.mp hz
  have hyz : y ∈ R z := by
    constructor
    · intro n hn
      have hle := (Finset.le_sup (f := id) hn).trans (Finset.le_sup (f := fun x => (S x).sup id) hzJ)
      change w' n ∈ U z n
      rw [← hw n (Nat.lt_succ_of_le hle)]
      exact hxz.1 n hn
    · intro p hp
      have hle := (Finset.le_sup (f := Prod.snd) hp).trans
        (Finset.le_sup (f := fun x => (T x).sup Prod.snd) hzJ)
      change r' p.1 p.2 ∈ V z p
      rw [← hr p.1 p.2 (Nat.lt_succ_of_le hle)]
      exact hxz.2 p hp
  exact (hSub z hxz).trans (hSub z hyz).symm

theorem exists_uniform_box_tag_depth {k D : ℕ} {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {I : SlideAlphabets k} (Q : ℕ → ℕ)
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hg : ∀ v, Continuous (fun z => g z v)) :
    ∃ depth : ℕ → ℕ, Monotone depth ∧
      ∀ l (w : PackedSlideBox I none) (r r' : ℕ → Cantor),
        (∀ m p, p < depth l → r m p = r' m p) →
        ∀ v : Quadrant D, (∀ h, v h ≤ Q l) → g (w,r) v = g (w,r') v := by
  classical
  letI (n : ℕ) (j : Fin k) : Finite (IncreasingWord (I n j) (markedWidth none n j)) :=
    increasingWord_finite _ _
  letI (n : ℕ) (j : Fin k) : CompactSpace (IncreasingWord (I n j) (markedWidth none n j)) :=
    Finite.compactSpace
  choose N δ hδ using fun v => exists_uniform_word_tag_prefix (hg v)
  let B (l : ℕ) := (Finset.univ : Finset (Fin D → Fin (Q l+1))).sup
    (fun v => δ (fun h => (v h).val))
  let depth (l : ℕ) := (Finset.range (l+1)).sup B
  have hMon : Monotone depth := fun l r h => Finset.sup_mono (Finset.range_mono (by omega))
  refine ⟨depth,hMon,fun l w r r' hr v hv => ?_⟩
  let u (h : Fin D) : Fin (Q l+1) := ⟨v h,by have := hv h; omega⟩
  have hB : δ v ≤ B l := Finset.le_sup (f := fun s : Fin D → Fin (Q l+1) =>
    δ (fun h => (s h).val)) (Finset.mem_univ u)
  have hdep : B l ≤ depth l := Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega))
  exact hδ v w w r r' (fun _ _ => rfl) (fun m p hp => hr m p (hp.trans_le (hB.trans hdep)))

end HypersmoothCounterexamples.Comparisons
