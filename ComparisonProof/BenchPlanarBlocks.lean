import ComparisonProof.BenchScaledCrops
import ComparisonProof.BenchPeriodDepth

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

abbrev BlockAlphabet {d : ℕ} (m : Quadrant d) (A : Type u) :=
  BlockOffset m → A

def blockName {d : ℕ} {A : Type u} (m : Quadrant d) (x : Quadrant d → A) :
    Quadrant d → BlockAlphabet m A :=
  fun a r => x (blockScale m a + blockOffsetSite r)

def blockDecode {d : ℕ} {A : Type u} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (x : Quadrant d → BlockAlphabet m A) : Quadrant d → A :=
  fun a => x (blockDiv m a) (blockMod m hm a)

theorem blockDiv_attach {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (a : Quadrant d) (r : BlockOffset m) :
    blockDiv m (blockScale m a + blockOffsetSite r) = a := by
  funext i
  change (m i * a i + (r i).val) / m i = a i
  rw [Nat.mul_add_div (hm i), Nat.div_eq_of_lt (r i).isLt, add_zero]

theorem blockMod_attach {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (a : Quadrant d) (r : BlockOffset m) :
    blockMod m hm (blockScale m a + blockOffsetSite r) = r := by
  funext i
  apply Fin.ext
  change (m i * a i + (r i).val) % m i = (r i).val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r i).isLt]

def blockNameEquiv {d : ℕ} (A : Type u) (m : Quadrant d) (hm : ∀ i, 0 < m i) :
    (Quadrant d → A) ≃ (Quadrant d → BlockAlphabet m A) where
  toFun := blockName m
  invFun := blockDecode m hm
  left_inv x := by funext a; simp only [blockDecode, blockName, block_div_mod m hm a]
  right_inv x := by
    funext a r
    simp only [blockName, blockDecode, blockDiv_attach m hm a r, blockMod_attach m hm a r]

theorem measurable_blockName {d : ℕ} {A : Type u} [MeasurableSpace A] (m : Quadrant d) :
    Measurable (blockName (A := A) m) :=
  measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun r => measurable_pi_apply _

theorem measurable_blockDecode {d : ℕ} {A : Type u} [MeasurableSpace A]
    (m : Quadrant d) (hm : ∀ i, 0 < m i) :
    Measurable (blockDecode (A := A) m hm) :=
  measurable_pi_lambda _ fun a =>
    (measurable_pi_apply (blockMod m hm a)).comp (measurable_pi_apply (blockDiv m a))

theorem blockName_forward {d : ℕ} {A : Type u} (m a : Quadrant d) (x : Quadrant d → A) :
    blockName m (forward (blockScale m a) x) = forward a (blockName m x) := by
  funext b r
  change x (blockScale m b + blockOffsetSite r + blockScale m a) =
    x (blockScale m (b+a) + blockOffsetSite r)
  rw [blockScale_add]
  congr 1
  abel

theorem blockName_scaled_match {d : ℕ} {A : Type u} (m : Quadrant d)
    (hm : ∀ i, 0 < m i) (a b : Quadrant d) (x y : Quadrant d → A) :
    forward (blockScale m a) x = forward (blockScale m b) y ↔
      forward a (blockName m x) = forward b (blockName m y) := by
  rw [← blockName_forward, ← blockName_forward]
  exact (blockNameEquiv A m hm).injective.eq_iff.symm

def directionBlockSize {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => max 1 (h i).natAbs

theorem directionBlockSize_positive {d : ℕ} (h : Fin d → ℤ) (i : Fin d) :
    0 < directionBlockSize h i := (by decide : 0 < (1 : ℕ)).trans_le (le_max_left _ _)

def directionPositiveUnit {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => if 0 < h i then 1 else 0

def directionNegativeUnit {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => if h i < 0 then 1 else 0

def directionUnitLag {d : ℕ} (h : Fin d → ℤ) : Fin d → ℤ :=
  cropDifference (directionPositiveUnit h) (directionNegativeUnit h)

theorem directionBlockSize_neg {d : ℕ} (h : Fin d → ℤ) :
    directionBlockSize (-h) = directionBlockSize h := by
  funext i
  simp [directionBlockSize]

theorem directionBlockScale_pos {d : ℕ} (h : Fin d → ℤ) :
    blockScale (directionBlockSize h) (directionPositiveUnit h) = periodPositivePart h := by
  funext i
  by_cases H : 0 < h i
  · have pos : 0 < (h i).natAbs := Int.natAbs_pos.mpr H.ne'
    have eq : (h i).natAbs = (h i).toNat := by omega
    simp [blockScale, directionBlockSize, directionPositiveUnit, periodPositivePart, H,
      eq, max_eq_right (show 1 ≤ (h i).toNat by omega)]
  · have eq : (h i).toNat = 0 := by omega
    simp [blockScale, directionPositiveUnit, periodPositivePart, H, eq]

theorem directionBlockScale_neg {d : ℕ} (h : Fin d → ℤ) :
    blockScale (directionBlockSize h) (directionNegativeUnit h) = periodNegativePart h := by
  rw [← directionBlockSize_neg]
  have he : directionNegativeUnit h = directionPositiveUnit (-h) := by
    funext i
    simp [directionNegativeUnit, directionPositiveUnit]
  rw [he, directionBlockScale_pos]
  rfl

theorem blockScale_cropDifference {d : ℕ} (m a b : Quadrant d) :
    cropDifference (blockScale m a) (blockScale m b) = fun i => (m i : ℤ) * cropDifference a b i := by
  funext i
  change ((m i * a i : ℕ) : ℤ) - ((m i * b i : ℕ) : ℤ) = (m i : ℤ) * ((a i : ℤ) - (b i : ℤ))
  push_cast
  ring

theorem directionUnitLag_to_lag {d : ℕ} (h : Fin d → ℤ) :
    (fun i => (directionBlockSize h i : ℤ) * directionUnitLag h i) = h := by
  unfold directionUnitLag
  rw [← blockScale_cropDifference, directionBlockScale_pos, directionBlockScale_neg,
    signedCrop_positive_negative]

theorem blockName_direction_match {d : ℕ} {A : Type u} (x y : Quadrant d → A) (h : Fin d → ℤ) :
    forward (periodPositivePart h) x = forward (periodNegativePart h) y ↔
      forward (directionPositiveUnit h) (blockName (directionBlockSize h) x) =
      forward (directionNegativeUnit h) (blockName (directionBlockSize h) y) := by
  rw [← directionBlockScale_pos h, ← directionBlockScale_neg h]
  exact blockName_scaled_match _ (directionBlockSize_positive h) _ _ _ _

theorem blockName_direction_period {d : ℕ} {A : Type u} (x : Quadrant d → A) (h : Fin d → ℤ) :
    h ∈ periodGroup x ↔ directionUnitLag h ∈ periodGroup (blockName (directionBlockSize h) x) := by
  let m := directionBlockSize h
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := exists_onePeriodWorks (⟨x,hp⟩ : OnePeriodArray A h)
    let a := directionPositiveUnit h + periodDiagonal d n
    let b := directionNegativeUnit h + periodDiagonal d n
    have hAB : cropDifference a b = directionUnitLag h := by
      dsimp only [a,b]
      rw [signedCrop_add, signedCrop_same, add_zero]
      rfl
    have hLag : cropDifference (blockScale m a) (blockScale m b) = h := by
      rw [blockScale_cropDifference, hAB]
      exact directionUnitLag_to_lag h
    refine ⟨a,b,(blockName_scaled_match _ (directionBlockSize_positive h) _ _ _ _).mp ?_,hAB⟩
    funext u
    apply hn
    · intro i
      change n ≤ u i + m i * (directionPositiveUnit h i + n)
      have h := Nat.le_mul_of_pos_left (directionPositiveUnit h i + n) (show 0 < m i from directionBlockSize_positive h i)
      omega
    · intro i
      change n ≤ u i + m i * (directionNegativeUnit h i + n)
      have h := Nat.le_mul_of_pos_left (directionNegativeUnit h i + n) (show 0 < m i from directionBlockSize_positive h i)
      omega
    · rw [signedCrop_add, signedCrop_same, zero_add]
      exact hLag
  · rintro ⟨a,b,e,hAB⟩
    refine ⟨blockScale m a, blockScale m b,
      (blockName_scaled_match _ (directionBlockSize_positive h) _ _ _ _).mpr e, ?_⟩
    rw [blockScale_cropDifference, hAB]
    exact directionUnitLag_to_lag h

theorem bounded_witness_normalized_crop {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} {h : Fin d → ℤ} {r : ℕ}
    (ha : ∀ i, a i ≤ r) (hab : cropDifference a b = h)
    (e : forward a x = forward b y) :
    forward (periodPositivePart h) (forward (periodDiagonal d r) x) =
      forward (periodNegativePart h) (forward (periodDiagonal d r) y) := by
  let p := periodPositivePart h + periodDiagonal d r
  let q := periodNegativePart h + periodDiagonal d r
  let v := p - a
  have hp : a ≤ p := fun i => (ha i).trans (Nat.le_add_left _ _)
  have hP : a + v = p := quadrant_add_sub_of_le hp
  have hL : cropDifference p q = cropDifference a b := by
    change cropDifference (periodPositivePart h + periodDiagonal d r)
      (periodNegativePart h + periodDiagonal d r) = _
    rw [signedCrop_add, signedCrop_same, add_zero, signedCrop_positive_negative, hab]
  have hQ : b + v = q := by
    apply add_left_cancel (a := a)
    calc
      a + (b+v) = (a+v)+b := by abel
      _ = p+b := by rw [hP]
      _ = a+q := (signedCrop_eq_iff_add _ _ _ _).mp hL
  have eq : forward p x = forward q y := by
    have e' := congrArg (forward v) e
    simpa only [quadrantForward_add, add_comm v a, add_comm v b, hP, hQ] using e'
  simpa only [quadrantForward_add] using eq

theorem bounded_witness_block_edge {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} {h : Fin d → ℤ} {r : ℕ}
    (ha : ∀ i, a i ≤ r) (hab : cropDifference a b = h)
    (e : forward a x = forward b y) :
    forward (directionPositiveUnit h) (blockName (directionBlockSize h) (forward (periodDiagonal d r) x)) =
      forward (directionNegativeUnit h) (blockName (directionBlockSize h) (forward (periodDiagonal d r) y)) :=
  (blockName_direction_match _ _ h).mp (bounded_witness_normalized_crop ha hab e)

end HypersmoothCounterexamples.Comparisons
