import ComparisonProof.SlidesPacking
import ComparisonProof.ParametricTagBoxes

set_option autoImplicit false
open Set Filter Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev FiniteCantorLetter := {x : Cantor // ∃ n : ℕ, ∀ i > n, x i = false}

instance : Inhabited FiniteCantorLetter := ⟨⟨fun _ => false, ⟨0, fun _ _ => rfl⟩⟩⟩

noncomputable def finiteCantorAlphabet (n : ℕ) : Finset FiniteCantorLetter := by
  classical
  exact Finset.univ.image (fun x : Fin (n + 1) → Bool =>
    ⟨fun i => if h : i < n + 1 then x ⟨i, h⟩ else false,
      ⟨n, fun i hi => dif_neg (by omega)⟩⟩)

theorem mem_finiteCantorAlphabet {x : FiniteCantorLetter} {n : ℕ} :
    x ∈ finiteCantorAlphabet n ↔ ∀ i > n, x.val i = false := by
  classical
  unfold finiteCantorAlphabet
  constructor
  · rintro he i hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    exact dif_neg (by omega)
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨fun i => x.val i.val, Finset.mem_univ _, Subtype.ext (funext fun i => ?_)⟩
    change (if hi : i < n + 1 then x.val i else false) = x.val i
    split
    · rfl
    · exact (h i (by omega)).symm

theorem finiteCantorAlphabet_mono : Monotone finiteCantorAlphabet :=
  fun _ _ h _ he => mem_finiteCantorAlphabet.mpr fun i hi => mem_finiteCantorAlphabet.mp he i (h.trans_lt hi)

theorem finiteCantorAlphabet_exhausts (x : FiniteCantorLetter) : ∃ n, x ∈ finiteCantorAlphabet n :=
  x.property.imp (fun _ => mem_finiteCantorAlphabet.mpr)

structure ProjectionWord (α : Type*) where
  val : List α
  nonempty : val ≠ []

instance (α : Type*) : TopologicalSpace (ProjectionWord α) := ⊥
instance (α : Type*) : DiscreteTopology (ProjectionWord α) := ⟨rfl⟩

abbrev WordName (α : Type*) := ℕ → ProjectionWord α

def wordLength {α : Type*} (w : WordName α) (n : ℕ) : ℕ := (w n).val.length

theorem wordLength_pos {α : Type*} (w : WordName α) (n : ℕ) : 0 < wordLength w n :=
  List.length_pos_iff.mpr (w n).nonempty

noncomputable def wordEnds {α : Type*} (w : WordName α) : Increasing :=
  ⟨fun n => packedStart (wordLength w) (n + 1),
    fun _ _ h => packedStart_strictMono (wordLength_pos w) (Nat.succ_lt_succ h)⟩

noncomputable def wordObservation {α : Type*} [Inhabited α] (w : WordName α) (p : ℕ) : α :=
  let n := packedBlock (wordLength w) (wordLength_pos w) p
  (w n).val[p - packedStart (wordLength w) n]!

theorem wordObservation_at {α : Type*} [Inhabited α] (w : WordName α) (n : ℕ) (i : Fin (wordLength w n)) :
    wordObservation w (packedStart (wordLength w) n + i.val) = (w n).val[i.val]! := by
  have hb : packedBlock (wordLength w) (wordLength_pos w) (packedStart (wordLength w) n + i.val) = n := by
    apply packedBlock_eq_of_between (wordLength_pos w)
    · omega
    · rw [packedStart_succ]
      exact Nat.add_lt_add_left i.isLt _
  simp only [wordObservation, hb, Nat.add_sub_cancel_left]

theorem wordLength_prefix {α : Type*} {w u : WordName α} (n : ℕ)
    (he : ∀ k < n, w k = u k) : packedStart (wordLength w) n = packedStart (wordLength u) n := by
  unfold packedStart
  exact Finset.sum_congr rfl fun k hk => congrArg (fun p : ProjectionWord α => p.val.length)
    (he k (Finset.mem_range.mp hk))

theorem wordObservation_prefix {α : Type*} [Inhabited α] {w u : WordName α} (p : ℕ)
    (he : ∀ k ≤ p, w k = u k) : wordObservation w p = wordObservation u p := by
  let k := packedBlock (wordLength w) (wordLength_pos w) p
  have hk : k ≤ p := (index_le_packedStart (wordLength_pos w) _).trans
    (packedStart_packedBlock_le (wordLength_pos w) _)
  have hstart := wordLength_prefix k (fun j hj => he j (hj.le.trans hk))
  let j := packedColumn (wordLength w) (wordLength_pos w) p
  have here : p = packedStart (wordLength w) k + j.val := by
    dsimp [j, packedColumn]
    exact (Nat.add_sub_of_le (packedStart_packedBlock_le (wordLength_pos w) p)).symm
  have len : wordLength w k = wordLength u k := congrArg (fun v : ProjectionWord α => v.val.length) (he k hk)
  let i : Fin (wordLength u k) := ⟨j.val, len ▸ j.isLt⟩
  rw [here, wordObservation_at w k j]
  have there : packedStart (wordLength w) k + j.val = packedStart (wordLength u) k + i.val := by
    rw [hstart]
  rw [there, wordObservation_at u k i]
  exact congrArg (fun p : ProjectionWord α => p.val[j.val]!) (he k hk)

theorem wordName_finite_continuous {α A : Type*} [TopologicalSpace A]
    (g : WordName α → A) (N : ℕ) (hg : ∀ w u, (∀ k < N, w k = u k) → g w = g u) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hEq (k : ℕ) : ∀ᶠ u in nhds w, u k = w k :=
    (continuous_apply k).continuousAt (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _))
  have h := Filter.eventually_all_finite (I := {k : ℕ | k < N}) (Set.finite_lt_nat N) |>.mpr
    (fun k _ => hEq k)
  exact continuousAt_const.congr (h.mono fun u hu => (hg u w hu).symm)

theorem wordEnds_continuous (α : Type*) : Continuous (wordEnds (α := α)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply wordName_finite_continuous _ (n + 1)
  intro w u h
  exact wordLength_prefix _ h

theorem wordObservation_continuous (α : Type*) [Inhabited α] [TopologicalSpace α] (p : ℕ) :
    Continuous (fun w : WordName α => wordObservation w p) := by
  apply wordName_finite_continuous _ (p + 1)
  intro w u h
  exact wordObservation_prefix p (fun k hk => h k (Nat.lt_succ_of_le hk))

theorem finiteCantorLetter_countable : Countable FiniteCantorLetter := by
  apply Set.countable_coe_iff.mpr
  change Set.Countable ({x : Cantor | ∃ n : ℕ, ∀ i > n, x i = false})
  rw [show {x : Cantor | ∃ n : ℕ, ∀ i > n, x i = false} =
      ⋃ n : ℕ, (Subtype.val '' (finiteCantorAlphabet n : Set FiniteCantorLetter)) by
    ext x
    constructor
    · rintro ⟨n, hx⟩
      exact mem_iUnion.mpr ⟨n, ⟨⟨x, ⟨n,hx⟩⟩, mem_finiteCantorAlphabet.mpr hx, rfl⟩⟩
    · intro hx
      obtain ⟨n,t,ht,rfl⟩ := mem_iUnion.mp hx
      exact t.property]
  exact countable_iUnion fun n => (finiteCantorAlphabet n).finite_toSet.countable.image _

/-- Transpose the bits in a concatenation of finite-letter words. -/
noncomputable def namesToTags (w : WordName FiniteCantorLetter) (i : ℕ) : Cantor :=
  fun p => (wordObservation w p).val i

theorem namesToTags_continuous : Continuous namesToTags := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro p
  apply wordName_finite_continuous _ (p + 1)
  intro w u h
  exact congrArg (fun x : FiniteCantorLetter => x.val i)
    (wordObservation_prefix p (fun k hk => h k (Nat.lt_succ_of_le hk)))

end HypersmoothCounterexamples.Comparisons
