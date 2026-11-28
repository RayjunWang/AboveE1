import ComparisonProof.SlidesTester
import HypersmoothProof.PlanarBlocks
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem shellWords_injective (x y : Increasing)
    (h : ∀ n, shellWord x n = shellWord y n) : x = y := by
  apply planarLabel_injective
  funext p
  obtain ⟨i,j⟩ := p
  rw [← shellWord_eq_at (x := x) i j, ← shellWord_eq_at (x := y) i j, h]

abbrev SlideBoxProduct {k : ℕ} (I : SlideAlphabets k) :=
  ∀ (n : ℕ) (j : Fin k), BlockWord 0 (fun m => I m j) n

theorem shellOrder {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (j : Fin k) :
    ∀ n m, n < m → ∀ x ∈ I n j, ∀ y ∈ I m j, x < y :=
  fun n m h => hI.2 n m j j (Or.inl h)

noncomputable def slideBoxDecode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) : TesterSpace k :=
  fun j => blockTail 0 (fun n => I n j) (shellOrder hI j) (fun n => words n j)

theorem slideBoxDecode_shell {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) (n : ℕ)
    (j : Fin k) (q : Fin (n+1)) :
    shellWord (slideBoxDecode hI words j) n q =
      (words n j).val ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩ := by
  have hsite : siteIndex (n - q.val, q.val) = diagonalStart n + q.val := by
    unfold siteIndex
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ q.isLt)]
  change blocksVal 0 (fun m => I m j) (fun m => words m j) (siteIndex (n - q.val, q.val)) = _
  rw [hsite]
  simpa [diagonalStart] using
    (blocksVal_on_shell 0 (fun m => I m j) (fun m => words m j) n q.val
      (by simpa only [Nat.zero_add] using q.isLt))

theorem slideBoxDecode_mem {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) :
    slideBoxDecode hI words ∈ slideBox I := by
  intro n j q
  rw [slideBoxDecode_shell]
  exact (words n j).property.2 _

def slideBoxEncode {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (hx : x ∈ slideBox I) : SlideBoxProduct I :=
  fun n j => ⟨fun q => shellWord (x j) n ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩,
    fun _ _ h => shellWord_strictMono (x j) n h, fun _ => hx n j _⟩

theorem slideBoxDecode_encode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {x : TesterSpace k} (hx : x ∈ slideBox I) :
    slideBoxDecode hI (slideBoxEncode hx) = x := by
  funext j
  apply shellWords_injective
  intro n
  funext q
  rw [slideBoxDecode_shell]
  rfl

theorem continuous_slideBoxDecode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) : Continuous (slideBoxDecode hI) := by
  apply continuous_pi
  intro j
  apply (blockTail_continuous 0 (fun n => I n j) (shellOrder hI j)).comp
  exact continuous_pi fun n => (continuous_apply j).comp (continuous_apply n)

theorem isCompact_slideBox {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) : IsCompact (slideBox I) := by
  have hrange : range (slideBoxDecode hI) = slideBox I := by
    apply Subset.antisymm
    · rintro _ ⟨words, rfl⟩
      exact slideBoxDecode_mem hI words
    · intro x hx
      exact ⟨slideBoxEncode hx, slideBoxDecode_encode hI hx⟩
  rw [← hrange]
  exact isCompact_range (continuous_slideBoxDecode hI)

theorem exists_uniform_prefix_of_continuous {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    [∀ n, CompactSpace (X n)] {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {g : (∀ n, X n) → Y} (hg : Continuous g) :
    ∃ l : ℕ, ∀ x y : ∀ n, X n, (∀ n < l, x n = y n) → g x = g y := by
  classical
  have h (x : ∀ n, X n) :=
    isOpen_pi_iff.mp ((isOpen_discrete ({g x} : Set Y)).preimage hg) x (by simp)
  choose S U hU hSub using h
  let N (x : ∀ n, X n) : Set (∀ n, X n) := (S x : Set ℕ).pi (U x)
  have hopen (x : ∀ n, X n) : IsOpen (N x) :=
    isOpen_set_pi (S x).finite_toSet (fun n hn => (hU x n hn).1)
  have hcover : (univ : Set (∀ n, X n)) ⊆ ⋃ x, N x := by
    intro x _
    apply mem_iUnion.mpr
    exact ⟨x, fun n hn => (hU x n hn).2⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover N hopen hcover
  let l := J.sup (fun x => (S x).sup id) + 1
  refine ⟨l, fun x y hxy => ?_⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ (show x ∈ univ from mem_univ _))
  obtain ⟨hzJ,hxz⟩ := mem_iUnion.mp hz
  have hyz : y ∈ N z := by
    intro n hn
    have hle : n ≤ J.sup (fun x => (S x).sup id) :=
      (Finset.le_sup (f := id) hn).trans (Finset.le_sup (f := fun x => (S x).sup id) hzJ)
    rw [← hxy n (Nat.lt_succ_of_le hle)]
    exact hxz n hn
  exact (hSub z hxz).trans (hSub z hyz).symm

theorem slideBox_uniform_prefix {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {g : TesterSpace k → Y} (hg : ContinuousOn g (slideBox I)) :
    ∃ l : ℕ, ∀ x y : TesterSpace k, x ∈ slideBox I → y ∈ slideBox I →
      agreeBefore l x y → g x = g y := by
  have hc : Continuous (fun w => g (slideBoxDecode hI w)) :=
    hg.comp_continuous (continuous_slideBoxDecode hI) (slideBoxDecode_mem hI)
  obtain ⟨l,hl⟩ := exists_uniform_prefix_of_continuous hc
  refine ⟨l, fun x y hx hy hxy => ?_⟩
  have he (n : ℕ) (hn : n < l) : slideBoxEncode hx n = slideBoxEncode hy n := by
    funext j
    apply Subtype.ext
    funext q
    exact congrFun (hxy n hn j) _
  simpa only [slideBoxDecode_encode hI] using hl (slideBoxEncode hx) (slideBoxEncode hy) he

def rankLetter (I : Finset ℕ) (r : Fin I.card) : ℕ := I.orderEmbOfFin rfl r

theorem rankLetter_mem (I : Finset ℕ) (r : Fin I.card) : rankLetter I r ∈ I :=
  I.orderEmbOfFin_mem rfl r

theorem rankLetter_strictMono (I : Finset ℕ) : StrictMono (rankLetter I) :=
  (I.orderEmbOfFin rfl).strictMono

theorem rankLetter_surjOn (I : Finset ℕ) {a : ℕ} (ha : a ∈ I) :
    ∃ r, rankLetter I r = a := by
  obtain ⟨q,hq⟩ := (I.orderIsoOfFin rfl).surjective ⟨a,ha⟩
  exact ⟨q,congrArg Subtype.val hq⟩

theorem alphabetRank_rankLetter (I : Finset ℕ) (r : Fin I.card) :
    alphabetRank I (rankLetter I r) = r.val := by
  classical
  let f (q : Fin r.val) : ℕ := rankLetter I (Fin.castLE r.isLt.le q)
  have hf : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun q : Fin I.card => q.val) ((rankLetter_strictMono I).injective h))
  have he : I.filter (fun a => a < rankLetter I r) = Finset.univ.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨q,rfl⟩ := rankLetter_surjOn I (Finset.mem_filter.mp ha).1
      have hq := (rankLetter_strictMono I).lt_iff_lt.mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨⟨q.val,hq⟩,Finset.mem_univ _,rfl⟩
    · intro ha
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨rankLetter_mem _ _, (rankLetter_strictMono I) q.isLt⟩
  rw [alphabetRank, he, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

theorem rankLetter_alphabetRank (I : Finset ℕ) {a : ℕ} (ha : a ∈ I) :
    ∃ h : alphabetRank I a < I.card, rankLetter I ⟨alphabetRank I a,h⟩ = a := by
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I ha
  simpa only [alphabetRank_rankLetter] using (show ∃ h : r.val < I.card,
    rankLetter I ⟨r.val,h⟩ = rankLetter I r from ⟨r.isLt,rfl⟩)

theorem alphabetRank_injectiveOn (I : Finset ℕ) : InjOn (alphabetRank I) (I : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I hx
  obtain ⟨s,rfl⟩ := rankLetter_surjOn I hy
  rw [alphabetRank_rankLetter,alphabetRank_rankLetter] at hxy
  exact congrArg (rankLetter I) (Fin.ext hxy)

end HypersmoothCounterexamples.Comparisons

