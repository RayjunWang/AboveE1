import ComparisonProof.SlidesPacking

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

def markedWidth {k : ℕ} (marked : Option (Fin k)) (n : ℕ) (j : Fin k) : ℕ :=
  n+1 + if marked = some j then 1 else 0

abbrev PackedSlideBox {k : ℕ} (I : SlideAlphabets k) (marked : Option (Fin k)) :=
  ∀ n : ℕ, ∀ j : Fin k, IncreasingWord (I n j) (markedWidth marked n j)

theorem increasingWord_finite (A : Finset ℕ) (r : ℕ) : Finite (IncreasingWord A r) := by
  let f (w : IncreasingWord A r) (j : Fin r) : A := ⟨w.val j,w.property.2 j⟩
  refine Finite.of_injective f ?_
  intro u w h
  apply Subtype.ext
  funext j
  exact congrArg Subtype.val (congrFun h j)

theorem slot_mem_of_words {k : ℕ} (hk : 0 < k) (I : SlideAlphabets k)
    (marked : Option (Fin k)) (w : PackedSlideBox I marked) (p : ℕ)
    (i : Fin (slideSlotWidth hk marked p)) :
    (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val i ∈ I (p/k) ⟨p%k,Nat.mod_lt _ hk⟩ :=
  (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).property.2 i

theorem slot_order_of_words {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k)) (w : PackedSlideBox I marked)
    (p q : ℕ) (hpq : p<q) (i : Fin (slideSlotWidth hk marked p))
    (j : Fin (slideSlotWidth hk marked q)) :
    (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val i < (w (q/k) ⟨q%k,Nat.mod_lt _ hk⟩).val j := by
  let u : Fin k := ⟨p%k,Nat.mod_lt _ hk⟩
  let v : Fin k := ⟨q%k,Nat.mod_lt _ hk⟩
  have hu : slideSlot (p/k) u = p := slideSlot_equiv hk p
  have hv : slideSlot (q/k) v = q := slideSlot_equiv hk q
  have hslots : slideSlot (p/k) u < slideSlot (q/k) v := by rwa [hu,hv]
  exact hI.2 (p/k) (q/k) u v (slideSlot_lt_iff.mp hslots)
    _ (slot_mem_of_words hk I marked w p i) _ (slot_mem_of_words hk I marked w q j)

/-- Concatenate the chosen words into one increasing stream, in shell order. -/
noncomputable def streamOfPackedBox {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) : Increasing :=
  packedIncreasing (width := slideSlotWidth hk marked) (hwidth := slideSlotWidth_pos hk marked)
    (fun p => (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val)
    (fun p => (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).property.1)
    (fun p q h => slot_order_of_words hk hI marked w p q h)

theorem continuous_streamOfPackedBox {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k)) :
    Continuous (streamOfPackedBox hk hI marked) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro p
  let n := packedBlock (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  let q := packedColumn (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  change Continuous (fun w : PackedSlideBox I marked =>
    (w (n/k) ⟨n%k,Nat.mod_lt _ hk⟩).val q)
  exact ((continuous_apply q).comp continuous_subtype_val).comp
    ((continuous_apply _).comp (continuous_apply _))

theorem streamOfPackedBox_mem {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) {L : Set ℕ} (hL : ∀ n j, (I n j : Set ℕ) ⊆ L) :
    streamOfPackedBox hk hI marked w ∈ RamseyCone L := by
  rintro _ ⟨p,rfl⟩
  let n := packedBlock (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  let j : Fin k := ⟨n%k,Nat.mod_lt _ hk⟩
  let q := packedColumn (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  exact hL (n/k) j ((w (n/k) j).property.2 q)

theorem streamOfPackedBox_val_at {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) (n : ℕ) (j : Fin k)
    (i : Fin (markedWidth marked n j)) :
    (streamOfPackedBox hk hI marked w).val
      (packedStart (slideSlotWidth hk marked) (slideSlot n j) + i.val) =
    (w n j).val i := by
  let q : Fin (slideSlotWidth hk marked (slideSlot n j)) :=
    Fin.cast (slideSlotWidth_at hk marked n j).symm i
  let v (p : ℕ) : Fin (slideSlotWidth hk marked p) → ℕ :=
    (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val
  change packedValue (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) v
    (packedStart (slideSlotWidth hk marked) (slideSlot n j) + q.val) = _
  rw [packedValue_at v (slideSlot n j) q]
  unfold v
  have read_independent (m : ℕ) (j' : Fin k) (q' : Fin (markedWidth marked m j'))
      (hm : m = n) (hj' : j' = j) (he : q'.val = i.val) :
      (w m j').val q' = (w n j).val i := by
    subst m
    subst j'
    exact congrArg (w n j).val (Fin.ext he)
  exact read_independent _ _ q (slideSlot_div n j) (Fin.ext (slideSlot_mod n j)) rfl

theorem read_streamOfPackedBox {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) (second : Bool) (n : ℕ) (j : Fin k) (i : Fin (n+1)) :
    shellWord (readPackedTester hk marked second (streamOfPackedBox hk hI marked w) j) n i =
      (w n j).val ⟨i.val + (if marked = some j ∧ second = true then 1 else 0), by
        exact (readPackedWord_rank_lt hk marked second n j i).trans_le
          ((slideSlotWidth_at hk marked n j).le)⟩ := by
  rw [readPackedTester_shell]
  unfold readPackedWord
  rw [Nat.add_assoc]
  exact streamOfPackedBox_val_at hk hI marked w n j
    ⟨i.val + (if marked = some j ∧ second = true then 1 else 0), by
      exact (readPackedWord_rank_lt hk marked second n j i).trans_le
        ((slideSlotWidth_at hk marked n j).le)⟩

theorem read_streamOfPackedBox_mem {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) (second : Bool) :
    readPackedTester hk marked second (streamOfPackedBox hk hI marked w) ∈ slideBox I := by
  intro n j i
  rw [read_streamOfPackedBox]
  exact (w n j).property.2 _

def unmarkedWords {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (hx : x ∈ slideBox I) : PackedSlideBox I none :=
  fun n j =>
    ⟨fun i => shellWord (x j) n ⟨i.val, by simpa [markedWidth] using i.isLt⟩,
      fun _ _ h => shellWord_strictMono _ _ h,
      fun _ => hx n j _⟩

theorem read_unmarkedWords {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {x : TesterSpace k} (hx : x ∈ slideBox I)
    (second : Bool) :
    readPackedTester hk none second (streamOfPackedBox hk hI none (unmarkedWords hx)) = x := by
  funext j
  apply shellWords_injective
  intro n
  funext i
  rw [read_streamOfPackedBox]
  change shellWord (x j) n ⟨i.val + (if none = some j ∧ second = true then 1 else 0),_⟩ = _
  simp

theorem packedBlock_lt_iff {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) (p n : ℕ) :
    packedBlock width hwidth p < n ↔ p < packedStart width n := by
  constructor
  · intro h
    exact (lt_packedBlock_succ hwidth p).trans_le
      ((packedStart_strictMono hwidth).monotone (Nat.succ_le_of_lt h))
  · intro h
    by_contra! hle
    exact h.not_ge (((packedStart_strictMono hwidth).monotone hle).trans
      (packedStart_packedBlock_le hwidth p))

theorem streamOfPackedBox_agreeBefore {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k}
    {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    {w u : PackedSlideBox I marked} {N : ℕ} (h : ∀ n < N, ∀ j, w n j = u n j) :
    ∀ p < packedStart (slideSlotWidth hk marked) (k*N),
      (streamOfPackedBox hk hI marked w).val p = (streamOfPackedBox hk hI marked u).val p := by
  intro p hp
  let q := packedBlock (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  have hq : q < k*N :=
    (packedBlock_lt_iff _ _ _).mpr hp
  have hN : q/k < N := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [Nat.mul_comm] using hq)
  change (w (q/k) ⟨q%k,Nat.mod_lt _ hk⟩).val _ =
    (u (q/k) ⟨q%k,Nat.mod_lt _ hk⟩).val _
  rw [h (q/k) hN]

end HypersmoothCounterexamples.Comparisons

