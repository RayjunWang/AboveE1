import HypersmoothProof.GalvinPrikry
import HypersmoothProof.Overlap
import HypersmoothProof.PlanarGeometry
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

theorem siteIndex_lt_diagonalStart_iff (v : ℕ × ℕ) (n : ℕ) :
    siteIndex v < diagonalStart n ↔ v.1 + v.2 < n := by
  rw [← show siteIndex (n,0) = diagonalStart n by simp [siteIndex], siteIndex_lt_iff]
  simp

theorem siteIndex_siteEquiv_symm (k : ℕ) : siteIndex (siteEquiv.symm k) = k :=
  siteEquiv.apply_symm_apply k

def dropIncreasing (n : ℕ) (x : Increasing) : Increasing :=
  ⟨fun k => x.val (n+k), fun _ _ h => x.property (Nat.add_lt_add_left h _)⟩

def prependIncreasing (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, ∀ j, x.val i < y.val j) : Increasing :=
  ⟨fun k => if k < n then x.val k else y.val (k-n), by
    intro i j hij
    by_cases hj : j < n
    · simp [if_pos (hij.trans hj), if_pos hj, x.property hij]
    · by_cases hi : i < n
      · simpa [hi, hj] using h i hi (j-n)
      · simp only [if_neg hi, if_neg hj]
        exact y.property (show i-n < j-n by omega)⟩

theorem prependIncreasing_prefix (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) (hk : k < n) : (prependIncreasing n x y h).val k = x.val k := by
  simp [prependIncreasing, hk]

theorem prependIncreasing_tail (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) : (prependIncreasing n x y h).val (n+k) = y.val k := by
  simp [prependIncreasing]

theorem prependIncreasing_continuous (n : ℕ) (x : Increasing) {L : Set ℕ}
    (h : ∀ i < n, ∀ j ∈ L, x.val i < j) :
    Continuous (fun y : RamseyCone L => prependIncreasing n x y.val
      (fun i hi j => h i hi _ (y.property (mem_range_self j)))) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  by_cases hk : k < n
  · simpa [prependIncreasing, hk] using (continuous_const : Continuous (fun _ : RamseyCone L => x.val k))
  · simpa [prependIncreasing, hk] using
      ((continuous_apply (k-n)).comp (continuous_subtype_val.comp continuous_subtype_val) :
        Continuous (fun y : RamseyCone L => y.val.val (k-n)))

theorem prependIncreasing_cone {L R : Set ℕ} (n : ℕ) (x : RamseyCone L)
    (hRL : R ⊆ L) (h : ∀ i < n, ∀ j ∈ R, x.val.val i < j) :
    ∃ f : RamseyCone R → RamseyCone L, Continuous f ∧
      ∀ y, (f y).val = prependIncreasing n x.val y.val
        (fun i hi j => h i hi _ (y.property (mem_range_self j))) := by
  let g (y : RamseyCone R) :=
    prependIncreasing n x.val y.val (fun i hi j => h i hi _ (y.property (mem_range_self j)))
  have hg (y : RamseyCone R) : g y ∈ RamseyCone L := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < n
    · simpa [g, prependIncreasing, hk] using x.property (mem_range_self k)
    · simpa [g, prependIncreasing, hk] using hRL (y.property (mem_range_self (k-n)))
  exact ⟨fun y => ⟨g y, hg y⟩, (prependIncreasing_continuous n x.val h).subtype_mk _,
    fun _ => rfl⟩

theorem prepend_drop_of_prefix (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, x.val i = y.val i) :
    prependIncreasing n x (dropIncreasing n y)
      (fun i hi j => (h i hi) ▸ y.property (show i < n+j by omega)) = y := by
  apply Subtype.ext
  funext k
  by_cases hk : k < n
  · exact (prependIncreasing_prefix _ _ _ _ _ hk).trans (h k hk)
  · have he : n + (k-n) = k := by omega
    simp [prependIncreasing, dropIncreasing, hk, he]

section BlockProduct

variable (n : ℕ) (I : ℕ → Finset ℕ)

/-- The increasing word of the jth shell after the stem. -/
abbrev BlockWord (j : ℕ) := IncreasingWord (I j) (n+j+1)

abbrev BlockProduct := ∀ j : ℕ, BlockWord n I j

instance (j : ℕ) : Finite (BlockWord n I j) := by
  let f (u : BlockWord n I j) (k : Fin (n+j+1)) : ↥(I j) :=
    ⟨u.val k, u.property.2 k⟩
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  funext k
  exact congrArg Subtype.val (congrFun huv k)

noncomputable def blockSite (k : ℕ) : ℕ × ℕ :=
  siteEquiv.symm (diagonalStart n + k)

theorem blockSite_sum_ge (k : ℕ) : n ≤ (blockSite n k).1 + (blockSite n k).2 := by
  by_contra! h
  have hh := (siteIndex_lt_diagonalStart_iff (blockSite n k) n).mpr h
  rw [blockSite, siteIndex_siteEquiv_symm] at hh
  omega

noncomputable def blockNumber (k : ℕ) : ℕ :=
  (blockSite n k).1 + (blockSite n k).2 - n

noncomputable def blockColumn (k : ℕ) : Fin (n + blockNumber n k + 1) :=
  ⟨(blockSite n k).2, by
    have h := blockSite_sum_ge n k
    unfold blockNumber
    omega⟩

noncomputable def blocksVal (w : BlockProduct n I) (k : ℕ) : ℕ :=
  (w (blockNumber n k)).val (blockColumn n k)

theorem blocksVal_mem (w : BlockProduct n I) (k : ℕ) :
    blocksVal n I w k ∈ I (blockNumber n k) :=
  (w (blockNumber n k)).property.2 _

theorem blockNumber_lt_iff (k m : ℕ) :
    blockNumber n k < m ↔ diagonalStart n + k < diagonalStart (n+m) := by
  rw [← siteIndex_siteEquiv_symm (diagonalStart n+k), siteIndex_lt_diagonalStart_iff]
  have h := blockSite_sum_ge n k
  change blockNumber n k < m ↔ (blockSite n k).1 + (blockSite n k).2 < n+m
  unfold blockNumber
  omega

theorem block_eval_eq (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val = b.val) :
    (w j).val a = (w k).val b := by
  subst k
  exact congrArg _ (Fin.ext hab)

theorem block_eval_lt (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val < b.val) :
    (w j).val a < (w k).val b := by
  subst k
  exact (w j).property.1 hab

theorem blocksVal_on_shell (w : BlockProduct n I) (j i : ℕ) (hi : i < n+j+1) :
    blocksVal n I w (diagonalStart (n+j) + i - diagonalStart n) = (w j).val ⟨i, hi⟩ := by
  let v : ℕ×ℕ := (n+j-i,i)
  have hv0 : v.1 + v.2 = n+j := by dsimp [v]; omega
  have hstart : diagonalStart n ≤ diagonalStart (n+j) + i :=
    le_trans (diagonalStart_strictMono.monotone (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hv : siteIndex v = diagonalStart (n+j)+i := by unfold siteIndex; rw [hv0]
  let k := diagonalStart (n+j) + i - diagonalStart n
  have hs : blockSite n k = v := by
    apply siteIndex_injective
    rw [blockSite, siteIndex_siteEquiv_symm, hv]
    dsimp [k]
    omega
  have hj : blockNumber n k = j := by unfold blockNumber; rw [hs, hv0]; omega
  change (w (blockNumber n k)).val (blockColumn n k) = (w j).val ⟨i, hi⟩
  exact block_eval_eq n I w hj (congrArg Prod.snd hs)

theorem blocksVal_strictMono
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    StrictMono (blocksVal n I w) := by
  intro k l hkl
  have hsite : siteIndex (blockSite n k) < siteIndex (blockSite n l) := by
    simp only [blockSite, siteIndex_siteEquiv_symm]
    omega
  rcases siteIndex_lt_iff.mp hsite with hs | ⟨hs, hcol⟩
  · have h1 := blockSite_sum_ge n k
    have h2 := blockSite_sum_ge n l
    have hl : blockNumber n k < blockNumber n l := by unfold blockNumber; omega
    exact hI _ _ hl _ (blocksVal_mem _ _ _ _) _ (blocksVal_mem _ _ _ _)
  · have he : blockNumber n k = blockNumber n l := by unfold blockNumber; rw [hs]
    exact block_eval_lt n I w he hcol

noncomputable def blockTail
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    Increasing := ⟨blocksVal n I w, blocksVal_strictMono n I hI w⟩

theorem blockTail_continuous
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) :
    Continuous (blockTail n I hI) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact ((continuous_apply (blockColumn n k)).comp continuous_subtype_val).comp (continuous_apply _)

end BlockProduct

end HypersmoothCounterexamples
