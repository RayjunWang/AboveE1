import ComparisonProof.BenchFiniteCycles
import ComparisonProof.BenchPeriodDepth

set_option autoImplicit false
set_option maxHeartbeats 900000

open Function

namespace HypersmoothCounterexamples.Comparisons

abbrev PhaseSamples (d n : ℕ) := Fin n → Quadrant d → Bool

def nextPhase {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

def rotatePhase {d n : ℕ} (hn : 0 < n) (z : PhaseSamples d n) : PhaseSamples d n :=
  fun i => z (nextPhase hn i)

theorem measurable_rotatePhase {d n : ℕ} (hn : 0 < n) :
    Measurable (rotatePhase (d := d) hn) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (nextPhase hn i)

theorem rotatePhase_iterate {d n : ℕ} (hn : 0 < n) (z : PhaseSamples d n) (m : ℕ) (i : Fin n) :
    ((rotatePhase hn)^[m]) z i = z ⟨(i.val + m) % n, Nat.mod_lt _ hn⟩ := by
  induction m generalizing i with
  | zero =>
    have eq : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [eq]
    rfl
  | succ m ih =>
    rw [iterate_succ_apply' (rotatePhase hn), rotatePhase, ih]
    congr 1
    apply Fin.ext
    change (((i.val + 1) % n + m) % n) = (i.val + (m+1)) % n
    rw [Nat.mod_add_mod]
    congr 1
    omega

theorem rotatePhase_period {d n : ℕ} (hn : 0 < n) (z : PhaseSamples d n) :
    ((rotatePhase hn)^[n]) z = z := by
  funext i
  rw [rotatePhase_iterate hn]
  have eq : (⟨(i.val + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [eq]

def phaseCrop {d : ℕ} (v : Fin d → ℤ) (n r m k : ℕ) : Quadrant d :=
  periodDiagonal d (m + r) + k • periodPositivePart v + (n - k) • periodNegativePart v

theorem phaseCrop_deep {d : ℕ} (v : Fin d → ℤ) (n r m k : ℕ) (i : Fin d) :
    m + r ≤ phaseCrop v n r m k i := by
  change m + r ≤ (m + r + k * (periodPositivePart v i)) + (n - k) * periodNegativePart v i
  omega

theorem phaseCrop_succ {d : ℕ} (v : Fin d → ℤ) (n r m k : ℕ) (hk : k < n) :
    cropDifference (phaseCrop v n r m (k + 1)) (phaseCrop v n r m k) = v := by
  funext i
  let p := periodPositivePart v i
  let q := periodNegativePart v i
  change ((m + r + (k + 1) * p + (n - (k + 1)) * q : ℕ) : ℤ) -
    ((m + r + k * p + (n - k) * q : ℕ) : ℤ) = v i
  have hq : (n - k) * q = (n - (k + 1)) * q + q := by
    rw [show n - k = n - (k + 1) + 1 by omega, Nat.add_mul, one_mul]
  rw [Nat.succ_mul k p, hq]
  have hv := congrFun (signedCrop_positive_negative v) i
  change (p : ℤ) - (q : ℤ) = v i at hv
  omega

theorem phaseCrop_wrap {d : ℕ} (v : Fin d → ℤ) (n r m : ℕ) :
    cropDifference (phaseCrop v n r m n) (phaseCrop v n r m 0) = n • v := by
  funext i
  let p := periodPositivePart v i
  let q := periodNegativePart v i
  change ((m + r + n * p + (n - n) * q : ℕ) : ℤ) -
    ((m + r + 0 * p + (n - 0) * q : ℕ) : ℤ) = (n : ℤ) * v i
  simp only [Nat.sub_self, zero_mul, add_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_mul]
  have hv := congrFun (signedCrop_positive_negative v) i
  change (p : ℤ) - (q : ℤ) = v i at hv
  rw [← hv]
  ring

noncomputable def phaseName {d : ℕ} (v : Fin d → ℤ) (n r : ℕ)
    (z : OnePeriodArray Bool (n • v)) : PhaseSamples d n :=
  fun i => forward (phaseCrop v n r (onePeriodDepth z) i.val) z.val

theorem measurable_phaseName {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) : Measurable (phaseName v n r) := by
  classical
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro u
  exact Measurable.find
    (f := fun m (z : OnePeriodArray Bool (n • v)) => z.val (u + phaseCrop v n r m i.val))
    (p := fun m z => OnePeriodWorks z.val (n • v) m)
    (fun m => (measurable_pi_apply _).comp measurable_subtype_coe)
    (fun m => (measurableSet_onePeriodWorks (n • v) m).preimage measurable_subtype_coe)
    exists_onePeriodWorks

theorem phaseName_not_fixed {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) (hn : 0 < n)
    (z : OnePeriodArray Bool (n • v)) (hv : v ∉ periodGroup z.val) :
    rotatePhase hn (phaseName v n r z) ≠ phaseName v n r z := by
  intro h
  have hN : 1 < n := by
    by_contra! hn'
    have e : n = 1 := by omega
    have ev : n • v = v := by rw [e, one_nsmul]
    exact hv ((congrArg (fun w => w ∈ periodGroup z.val) ev).mp z.property)
  let zero : Fin n := ⟨0, hn⟩
  have hZ : (nextPhase hn zero).val = 1 := Nat.mod_eq_of_lt hN
  have hEq := congrFun h zero
  change forward (phaseCrop v n r (onePeriodDepth z) (nextPhase hn zero).val) z.val =
    forward (phaseCrop v n r (onePeriodDepth z) 0) z.val at hEq
  rw [hZ] at hEq
  exact hv ⟨_, _, hEq, phaseCrop_succ v n r (onePeriodDepth z) 0 hn⟩

theorem matched_site_cropDifference {d : ℕ} (a b p : Quadrant d) (hp : b ≤ p) :
    cropDifference ((p - b) + a) p = cropDifference a b := by
  funext i
  change ((p i - b i + a i : ℕ) : ℤ) - (p i : ℤ) = (a i : ℤ) - (b i : ℤ)
  have hb : b i ≤ p i := hp i
  omega

theorem phaseName_match {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) (hn : 0 < n)
    (x y : OnePeriodArray Bool (n • v)) {a b : Quadrant d}
    (hB : ∀ i, b i ≤ r) (hAB : cropDifference a b = v)
    (he : forward a x.val = forward b y.val) (hM : onePeriodDepth x = onePeriodDepth y) :
    phaseName v n r y = rotatePhase hn (phaseName v n r x) := by
  funext k u
  let m := onePeriodDepth x
  let p := u + phaseCrop v n r m k.val
  let q := u + phaseCrop v n r m (k.val + 1)
  have hP (i : Fin d) : m + r ≤ p i :=
    (phaseCrop_deep v n r m k.val i).trans (Nat.le_add_left _ _)
  have hQ (i : Fin d) : m + r ≤ q i :=
    (phaseCrop_deep v n r m (k.val + 1) i).trans (Nat.le_add_left _ _)
  have hbp : b ≤ p := fun i => by change b i ≤ p i; exact (hB i).trans ((Nat.le_add_left r m).trans (hP i))
  have hMatch := bounded_crop_match_sites he p hbp
  have dq : cropDifference q p = v := by
    rw [show q = u + phaseCrop v n r m (k.val + 1) by rfl,
      show p = u + phaseCrop v n r m k.val by rfl, signedCrop_add, signedCrop_same, zero_add]
    exact phaseCrop_succ v n r m k.val k.isLt
  have hQeq : ((p - b) + a) = q := by
    have eq := (matched_site_cropDifference a b p hbp).trans (hAB.trans dq.symm)
    exact add_right_cancel ((signedCrop_eq_iff_add _ _ _ _).mp eq)
  rw [hQeq] at hMatch
  change y.val (u + phaseCrop v n r (onePeriodDepth y) k.val) =
    x.val (u + phaseCrop v n r m (nextPhase hn k).val)
  rw [← hM]
  by_cases hNext : k.val + 1 < n
  · rw [show (nextPhase hn k).val = k.val + 1 from Nat.mod_eq_of_lt hNext]
    exact hMatch.symm
  · have hEnd : k.val + 1 = n := by have := k.isLt; omega
    let t := u + phaseCrop v n r m 0
    have ht : (nextPhase hn k).val = 0 := by
      change (k.val + 1) % n = 0
      rw [hEnd, Nat.mod_self]
    have hPt (i : Fin d) : m ≤ t i :=
      (Nat.le_add_right _ _).trans ((phaseCrop_deep v n r m 0 i).trans (Nat.le_add_left _ _))
    have hD : cropDifference q t = n • v := by
      change cropDifference (u + phaseCrop v n r m (k.val+1)) (u + phaseCrop v n r m 0) = _
      rw [hEnd, signedCrop_add, signedCrop_same, zero_add, phaseCrop_wrap]
    have hW := onePeriodDepth_spec x q t
      (fun i => (Nat.le_add_right _ _).trans (hQ i)) hPt hD
    rw [ht]
    exact hMatch.symm.trans hW

theorem exists_bounded_phaseColor {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) (hn : 0 < n) :
    ∃ c : OnePeriodArray Bool (n • v) → Fin (r + 1) × Fin 3,
      Measurable c ∧ ∀ (x y : OnePeriodArray Bool (n • v)),
        v ∉ periodGroup x.val → ∀ a b : Quadrant d,
        (∀ i, a i ≤ r) → (∀ i, b i ≤ r) → cropDifference a b = v →
        forward a x.val = forward b y.val → c x ≠ c y := by
  obtain ⟨paint, hPaint, hDiff⟩ := exists_measurable_cycleColor (rotatePhase (d := d) hn)
    (measurable_rotatePhase hn) n hn (rotatePhase_period hn)
  let depthColor (m : ℕ) : Fin (r+1) := ⟨m % (r+1), Nat.mod_lt _ (by omega)⟩
  let color (z : OnePeriodArray Bool (n • v)) :=
    (depthColor (onePeriodDepth z), paint (phaseName v n r z))
  refine ⟨color, ((measurable_of_countable depthColor).comp measurable_onePeriodDepth).prodMk
    (hPaint.comp (measurable_phaseName v n r)), ?_⟩
  intro x y hNon a b ha hb hab hf e
  have hClose := onePeriodDepth_close x y ha hb hf
  have modEq : onePeriodDepth x % (r+1) = onePeriodDepth y % (r+1) :=
    congrArg (fun p => p.1.val) e
  have hM := eq_of_bounded_diff_modEq hClose.1 hClose.2 modEq
  have e2 := congrArg Prod.snd e
  change paint (phaseName v n r x) = paint (phaseName v n r y) at e2
  rw [phaseName_match v n r hn x y hb hab hf hM] at e2
  exact hDiff _ (phaseName_not_fixed v n r hn x hNon) e2.symm

end HypersmoothCounterexamples.Comparisons
