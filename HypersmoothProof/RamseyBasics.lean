import Definitions.Def_QuadrantShifts20261125
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

/-- The infinite extensions of a finite stem, with all remaining entries in a reservoir. -/
def ramseyNeighborhood (a : Finset ℕ) (L : Set ℕ) : Set Increasing :=
  {x | (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L}

def Above (a : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ i ∈ a, ∀ j ∈ L, i < j

theorem Above.mono {a : Finset ℕ} {L M : Set ℕ} (ha : Above a L) (h : M ⊆ L) :
    Above a M :=
  fun i hi j hj => ha i hi j (h hj)

theorem ramseyNeighborhood_mono (a : Finset ℕ) {L M : Set ℕ} (h : M ⊆ L) :
    ramseyNeighborhood a M ⊆ ramseyNeighborhood a L :=
  fun _ hx => ⟨hx.1, hx.2.trans (union_subset_union_right _ h)⟩

noncomputable def enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) : Increasing :=
  ⟨Nat.nth (· ∈ L), Nat.nth_strictMono hL⟩

@[simp] theorem range_enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) :
    range (enumerateIncreasing L hL).val = L := Nat.range_nth_of_infinite hL

theorem infinite_range_increasing (x : Increasing) : (range x.val).Infinite :=
  infinite_range_of_injective x.property.injective

theorem ramseyNeighborhood_nonempty (a : Finset ℕ) {L : Set ℕ} (hL : L.Infinite) :
    (ramseyNeighborhood a L).Nonempty := by
  let x := enumerateIncreasing ((a : Set ℕ) ∪ L) (hL.mono subset_union_right)
  refine ⟨x, ?_⟩
  change (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L
  simp [x, subset_union_left]

theorem tail_infinite {L : Set ℕ} (hL : L.Infinite) (n : ℕ) :
    (L ∩ Ioi n).Infinite := by
  have h := hL.diff (finite_Iic (a := n))
  convert h using 1
  ext k
  simp [not_le]

/-- Finite simultaneous thinning for properties stable under shrinking the reservoir. -/
theorem thin_finset {α : Type*} (A : Finset α) (P : α → Set ℕ → Prop)
    (hmono : ∀ a L M, M ⊆ L → P a L → P a M)
    (L : Set ℕ) (hL : L.Infinite)
    (hthin : ∀ a ∈ A, ∀ R ⊆ L, R.Infinite →
      ∃ M ⊆ R, M.Infinite ∧ P a M) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ a ∈ A, P a M := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨L, subset_rfl, hL, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨R, hRL, hR, hP⟩ := ih (fun b hb => hthin b (Finset.mem_insert_of_mem hb))
    obtain ⟨M, hMR, hM, hPa⟩ := hthin a (Finset.mem_insert_self a A) R hRL hR
    refine ⟨M, hMR.trans hRL, hM, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hPa
    · exact hmono b R M hMR (hP b hb)

structure RamseyStage (L : Set ℕ) where
  stem : Finset ℕ
  pool : Set ℕ
  subset_base : pool ⊆ L
  infinite_pool : pool.Infinite
  stem_below : Above stem pool

/-- Fusion with finitely many selected points and an infinite tail. -/
theorem ramsey_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → P n a R → P n a T)
    (hthin : ∀ n (s : RamseyStage L), ∃ R ⊆ s.pool, R.Infinite ∧ P n s.stem R) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P n ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let r (n : ℕ) (s : RamseyStage L) := (hthin n s).choose
  have hr (n : ℕ) (s : RamseyStage L) :
      r n s ⊆ s.pool ∧ (r n s).Infinite ∧ P n s.stem (r n s) :=
    (hthin n s).choose_spec
  let p (n : ℕ) (s : RamseyStage L) := (hr n s).2.1.nonempty.choose
  have hp (n : ℕ) (s : RamseyStage L) : p n s ∈ r n s :=
    (hr n s).2.1.nonempty.choose_spec
  let next (n : ℕ) (s : RamseyStage L) : RamseyStage L :=
    { stem := insert (p n s) s.stem
      pool := r n s ∩ Ioi (p n s)
      subset_base := fun _ hj => s.subset_base ((hr n s).1 hj.1)
      infinite_pool := tail_infinite (hr n s).2.1 _
      stem_below := fun i hi _ hj => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj.2
        · exact s.stem_below i hi _ ((hr n s).1 hj.1) }
  let S : ℕ → RamseyStage L := fun n => Nat.rec
    { stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
      stem_below := by simp [Above] } next n
  let m (n : ℕ) := p n (S n)
  have hpool (n : ℕ) : (S (n + 1)).pool = r n (S n) ∩ Ioi (m n) := rfl
  have hsub (n : ℕ) : (S (n + 1)).pool ⊆ (S n).pool :=
    fun _ hj => (hr n (S n)).1 hj.1
  have hanti : Antitone (fun n => (S n).pool) :=
    antitone_nat_of_succ_le hsub
  have hm (n : ℕ) : m n ∈ (S n).pool := (hr n (S n)).1 (hp n (S n))
  have hstem (n : ℕ) : (S n).stem = (Finset.range n).image m := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      change insert (m n) (S n).stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain h | h : j = n ∨ j < n := by omega
        · exact Or.inl (congrArg m h)
        · exact Or.inr ⟨j, h, rfl⟩
  refine ⟨m, ?_, ?_, fun n => ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have hh := hm (n + 1)
    rw [hpool] at hh
    exact hh.2
  · rintro _ ⟨n, rfl⟩
    exact (S n).subset_base (hm n)
  · rw [← hstem]
    apply hmono _ _ _ _ _ (hr n (S n)).2.2
    rintro _ ⟨j, hj, rfl⟩
    by_cases h : j = n
    · subst j
      exact hp n (S n)
    · have hj' : n + 1 ≤ j := by
        change n ≤ j at hj
        omega
      have hh := hanti hj' (hm j)
      change m j ∈ (S (n + 1)).pool at hh
      rw [hpool] at hh
      exact hh.1

/-- Settle a finite range of tests before each successive fusion point is chosen. -/
theorem ramsey_fusion_all_stems (L : Set ℕ) (hL : L.Infinite) (s : Finset ℕ)
    (Q : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → Q n a R → Q n a T)
    (hthin : ∀ n a R, R ⊆ L → R.Infinite → Above a R →
      ∃ T ⊆ R, T.Infinite ∧ Q n a T)
    (hs : Above s L) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n (a : Finset ℕ), a ⊆ (Finset.range n).image m → Q n (s ∪ a) (m '' Ici n) := by
  classical
  let P (n : ℕ) (a : Finset ℕ) (R : Set ℕ) := ∀ b ⊆ a, Q n (s ∪ b) R
  apply ramsey_fusion L hL P
  · intro n a R T hRT hR b hb
    exact hmono _ _ _ _ hRT (hR b hb)
  · intro n t
    obtain ⟨T, hTR, hT, hQ⟩ := thin_finset t.stem.powerset (fun b R => Q n (s ∪ b) R)
      (fun b R T h => hmono n (s ∪ b) R T h) t.pool t.infinite_pool (by
        intro b hb R hR hRi
        apply hthin n (s ∪ b) R (hR.trans t.subset_base) hRi
        intro i hi j hj
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hs i hi j (t.subset_base (hR hj))
        · exact t.stem_below i ((Finset.mem_powerset.mp hb) hi) j (hR hj))
    exact ⟨T, hTR, hT, fun b hb => hQ b (Finset.mem_powerset.mpr hb)⟩

theorem image_Ici_infinite {m : ℕ → ℕ} (hm : StrictMono m) (n : ℕ) :
    (m '' Ici n).Infinite := by
  apply (infinite_range_of_injective (hm.comp
    (show StrictMono (fun k : ℕ => n + k) from fun _ _ h => Nat.add_lt_add_left h _)).injective).mono
  rintro _ ⟨i, rfl⟩
  exact ⟨n + i, by simp, rfl⟩

theorem ramsey_invariant_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : Finset ℕ → Set ℕ → Prop) (hinit : P ∅ L)
    (hmono : ∀ a R T, T ⊆ R → P a R → P a T)
    (hstep : ∀ a R, R ⊆ L → R.Infinite → Above a R → P a R →
      ∃ i ∈ R, ∃ T ⊆ R ∩ Ioi i, T.Infinite ∧ P (insert i a) T) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let State := {s : RamseyStage L // P s.stem s.pool}
  let s0 : State := ⟨{ stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
                        stem_below := by simp [Above] }, hinit⟩
  have advance (s : State) := hstep _ _ s.val.subset_base s.val.infinite_pool s.val.stem_below s.prop
  let p (s : State) := (advance s).choose
  have hp (s : State) : p s ∈ s.val.pool :=
    (advance s).choose_spec.1
  let r (s : State) := (advance s).choose_spec.2.choose
  have hr (s : State) : r s ⊆ s.val.pool ∩ Ioi (p s) ∧ (r s).Infinite ∧
      P (insert (p s) s.val.stem) (r s) :=
    (advance s).choose_spec.2.choose_spec
  let next (s : State) : State :=
    ⟨{ stem := insert (p s) s.val.stem
       pool := r s
       subset_base := fun _ hj => s.val.subset_base ((hr s).1 hj).1
       infinite_pool := (hr s).2.1
       stem_below := fun i hi _ hj => by
         rcases Finset.mem_insert.mp hi with rfl | hi
         · exact ((hr s).1 hj).2
         · exact s.val.stem_below i hi _ ((hr s).1 hj).1 }, (hr s).2.2⟩
  let S (n : ℕ) := next^[n] s0
  let m (n : ℕ) := p (S n)
  have hnext (n : ℕ) : S (n + 1) = next (S n) := Function.iterate_succ_apply' _ _ _
  have hpool (n : ℕ) : (S (n + 1)).val.pool = r (S n) := by rw [hnext]
  have hsub (n : ℕ) : (S (n + 1)).val.pool ⊆ (S n).val.pool := by
    rw [hpool]
    exact fun _ hj => ((hr (S n)).1 hj).1
  have hanti : Antitone (fun n => (S n).val.pool) := antitone_nat_of_succ_le hsub
  have hstem (n : ℕ) : (S n).val.stem = (Finset.range n).image m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hnext]
      change insert (m n) (S n).val.stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases heq : j = n
        · exact Or.inl (congrArg m heq)
        · exact Or.inr ⟨j, by omega, rfl⟩
  refine ⟨m, strictMono_nat_of_lt_succ (fun n => ?_), ?_, fun n => ?_⟩
  · have hh := hp (S (n + 1))
    rw [hpool] at hh
    exact ((hr (S n)).1 hh).2
  · rintro _ ⟨n, rfl⟩
    exact (S n).val.subset_base (hp _)
  · rw [← hstem]
    apply hmono _ _ _ _ (S n).prop
    rintro _ ⟨j, hj, rfl⟩
    exact hanti hj (hp (S j))

theorem strictMono_agree_of_range_below {x y : Increasing} {B : ℕ}
    (h : ∀ i < B, i ∈ range x.val ↔ i ∈ range y.val) :
    ∀ k, x.val k < B → y.val k = x.val k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := (h (y.val k) (hlt.trans hk)).mpr (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := x.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (y.property.injective (hey.trans hj))
    · have hm := (h (x.val k) hk).mp (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := y.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (x.property.injective (hey.symm.trans hj))

/-- A finite cut of a fused reservoir fixes every selected label below that cut. -/
theorem ramsey_neighborhood_cut {s : Finset ℕ} {m : ℕ → ℕ} (hm : StrictMono m)
    {x : Increasing} (hx : x ∈ ramseyNeighborhood s (range m)) (n : ℕ) :
    ∃ a ⊆ (Finset.range n).image m,
      x ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n) ∧
      ∀ y ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n),
        ∀ k, x.val k < m n → y.val k = x.val k := by
  classical
  let a := ((Finset.range n).image m).filter (· ∈ range x.val)
  refine ⟨a, Finset.filter_subset _ _, ?_, ?_⟩
  · constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hx.1 hi
      · exact (Finset.mem_filter.mp hi).2
    · intro i hi
      rcases hx.2 hi with hi | ⟨j, rfl⟩
      · exact Or.inl (Finset.mem_union_left _ hi)
      · by_cases hj : j < n
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hi⟩))
        · exact Or.inr ⟨j, Nat.le_of_not_lt hj, rfl⟩
  · intro y hy
    apply strictMono_agree_of_range_below
    intro i hi
    constructor
    · intro hxi
      apply hy.1
      rcases hx.2 hxi with hsi | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ hsi
      · have hj := hm.lt_iff_lt.mp hi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hxi⟩)
    · intro hyi
      rcases hy.2 hyi with hui | ⟨j, hj, rfl⟩
      · rcases Finset.mem_union.mp hui with hsi | hai
        · exact hx.1 hsi
        · exact (Finset.mem_filter.mp hai).2
      · exact ((not_lt_of_ge (hm.monotone hj)) hi).elim

end HypersmoothCounterexamples
