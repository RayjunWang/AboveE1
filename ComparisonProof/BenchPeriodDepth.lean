import ComparisonProof.PeriodsCrop
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def OnePeriodWorks {d : ℕ} {A : Type u} (z : Quadrant d → A) (h : Fin d → ℤ) (m : ℕ) : Prop :=
  ∀ a b : Quadrant d, (∀ i, m ≤ a i) → (∀ i, m ≤ b i) → cropDifference a b = h → z a = z b

abbrev OnePeriodArray {d : ℕ} (A : Type u) (h : Fin d → ℤ) :=
  {z : Quadrant d → A // h ∈ periodGroup z}

theorem exists_onePeriodWorks {d : ℕ} {A : Type u} {h : Fin d → ℤ} (z : OnePeriodArray A h) :
    ∃ m, OnePeriodWorks z.val h m := by
  obtain ⟨m, hm⟩ := exists_periodCropWorks z.val
  refine ⟨m, fun a b ha hb hh => ?_⟩
  let p := a - periodDiagonal d m
  let q := b - periodDiagonal d m
  have hpa : p + periodDiagonal d m = a := by
    rw [add_comm]
    exact quadrant_add_sub_of_le ha
  have hqb : q + periodDiagonal d m = b := by
    rw [add_comm]
    exact quadrant_add_sub_of_le hb
  have hpq : cropDifference p q = h := by
    rw [← hh, ← hpa, ← hqb, signedCrop_add, signedCrop_same, add_zero]
  have hz := congrFun (hm p q (hpq.symm ▸ z.property)) 0
  simpa only [forward, zero_add, hpa, hqb] using hz

theorem measurableSet_onePeriodWorks {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (h : Fin d → ℤ) (m : ℕ) :
    MeasurableSet {z : Quadrant d → A | OnePeriodWorks z h m} := by
  rw [show {z : Quadrant d → A | OnePeriodWorks z h m} =
    ⋂ a : Quadrant d, ⋂ b : Quadrant d,
      ⋂ (_ : ∀ i, m ≤ a i), ⋂ (_ : ∀ i, m ≤ b i), ⋂ (_ : cropDifference a b = h),
        {z | z a = z b} by ext z; simp [OnePeriodWorks]]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)

noncomputable def onePeriodDepth {d : ℕ} {A : Type u} {h : Fin d → ℤ} (z : OnePeriodArray A h) : ℕ :=
  letI : ∀ m, Decidable (OnePeriodWorks z.val h m) := Classical.decPred _
  Nat.find (exists_onePeriodWorks z)

theorem onePeriodDepth_spec {d : ℕ} {A : Type u} {h : Fin d → ℤ} (z : OnePeriodArray A h) :
    OnePeriodWorks z.val h (onePeriodDepth z) := by
  classical
  exact Nat.find_spec (exists_onePeriodWorks z)

theorem measurable_onePeriodDepth {d : ℕ} {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    {h : Fin d → ℤ} : Measurable (onePeriodDepth (A := A) (h := h)) := by
  classical
  exact measurable_find exists_onePeriodWorks (fun n =>
    (measurableSet_onePeriodWorks (A := A) h n).preimage measurable_subtype_coe)

theorem bounded_crop_match_sites {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} (e : forward a x = forward b y) (p : Quadrant d) (hp : b ≤ p) :
    x ((p - b) + a) = y p := by
  have hpa : p - b + b = p := by rw [add_comm]; exact quadrant_add_sub_of_le hp
  have he := congrFun e (p - b)
  simpa only [forward, hpa] using he

theorem onePeriodWorks_transfer {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} {r m : ℕ} {h : Fin d → ℤ}
    (e : forward a x = forward b y) (hBound : ∀ i, b i ≤ r)
    (hWorks : OnePeriodWorks x h m) : OnePeriodWorks y h (m + r) := by
  intro p q hp hq he
  have bp : b ≤ p := fun i => by change b i ≤ p i; exact (hBound i).trans ((Nat.le_add_left r m).trans (hp i))
  have bq : b ≤ q := fun i => by change b i ≤ q i; exact (hBound i).trans ((Nat.le_add_left r m).trans (hq i))
  have hP : ∀ i, m ≤ ((p - b) + a) i := fun i => by
    change m ≤ p i - b i + a i
    have := hp i
    have := hBound i
    omega
  have hQ : ∀ i, m ≤ ((q - b) + a) i := fun i => by
    change m ≤ q i - b i + a i
    have := hq i
    have := hBound i
    omega
  have diff : cropDifference ((p - b) + a) ((q - b) + a) = h := by
    rw [← he]
    funext i
    change ((p i - b i + a i : ℕ) : ℤ) - ((q i - b i + a i : ℕ) : ℤ) =
      (p i : ℤ) - (q i : ℤ)
    have hbp : b i ≤ p i := bp i
    have hbq : b i ≤ q i := bq i
    omega
  rw [← bounded_crop_match_sites e p bp, ← bounded_crop_match_sites e q bq]
  exact hWorks _ _ hP hQ diff

theorem onePeriodDepth_close {d : ℕ} {A : Type u} {h : Fin d → ℤ}
    (x y : OnePeriodArray A h) {a b : Quadrant d} {r : ℕ}
    (hx : ∀ i, a i ≤ r) (hy : ∀ i, b i ≤ r)
    (he : forward a x.val = forward b y.val) :
    onePeriodDepth x ≤ onePeriodDepth y + r ∧ onePeriodDepth y ≤ onePeriodDepth x + r := by
  classical
  exact ⟨Nat.find_min' (exists_onePeriodWorks x)
    (onePeriodWorks_transfer he.symm hx (onePeriodDepth_spec y)),
    Nat.find_min' (exists_onePeriodWorks y) (onePeriodWorks_transfer he hy (onePeriodDepth_spec x))⟩

theorem eq_of_bounded_diff_modEq {a b r : ℕ}
    (ha : a ≤ b + r) (hb : b ≤ a + r) (he : a % (r + 1) = b % (r + 1)) : a = b := by
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (show a ≡ b [MOD (r + 1)] from he)
  by_cases htz : t = 0
  · simp [htz] at ht
    omega
  · have hnon : 0 < t.natAbs := Int.natAbs_pos.mpr htz
    have h := congrArg Int.natAbs ht
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    have lower : r + 1 ≤ ((b : ℤ) - (a : ℤ)).natAbs := by
      rw [h]
      exact Nat.le_mul_of_pos_right _ hnon
    omega

end HypersmoothCounterexamples.Comparisons
