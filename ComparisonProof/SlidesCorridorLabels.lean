import ComparisonProof.SlidesPaddedWalk
import ComparisonProof.SlidesPairs

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def corridorBaseLabel (b : ℕ) (t : ℤ) : ℤ := (b : ℤ) + 4*t

/-- The original side uses equally spaced ranks. The other side has a changed
middle letter or a slid window, with an increasing extension beyond it. -/
def initialCorridorLabel (b n : ℕ) (useSlide marked : Bool) (t : ℤ) : ℤ :=
  if marked then
    if useSlide then
      if 0 ≤ t ∧ t < (n : ℤ)+1 then corridorBaseLabel b (t+1)
      else if t = (n : ℤ)+1 then corridorBaseLabel b t + 1
      else corridorBaseLabel b t
    else corridorBaseLabel b t + if t = ((n/2 : ℕ) : ℤ) then 1 else 0
  else corridorBaseLabel b t

theorem initialCorridorLabel_bounds (b n : ℕ) (useSlide marked : Bool) (t : ℤ) :
    (b : ℤ)+4*t ≤ initialCorridorLabel b n useSlide marked t ∧
      initialCorridorLabel b n useSlide marked t ≤ (b : ℤ)+4*t+4 := by
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem initialCorridorLabel_strictMono (b n : ℕ) (useSlide marked : Bool) :
    StrictMono (initialCorridorLabel b n useSlide marked) := by
  intro t u h
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

/-- After the turnaround both paths use the same labelling. -/
def returnCorridorLabel (b n : ℕ) (e t : ℤ) : ℤ :=
  if 0 < e then
    if t < ((n:ℤ)+3)*e then corridorBaseLabel b (t-e) else corridorBaseLabel b t
  else
    if t < e then corridorBaseLabel b t else corridorBaseLabel b (t-e)

theorem returnCorridorLabel_strictMono (b n : ℕ) (e : ℤ) :
    StrictMono (returnCorridorLabel b n e) := by
  intro t u h
  unfold returnCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem returnedLabel_eq_initial (b n : ℕ) (e : ℤ) (q : Fin (n+1)) :
    returnCorridorLabel b n e (e+q.val) = corridorBaseLabel b q.val := by
  unfold returnCorridorLabel
  by_cases he : 0 < e
  · have hmul : (n : ℤ)+2 ≤ ((n : ℤ)+2)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have hq := q.isLt
    rw [if_pos he,if_pos (by rw [hsplit]; omega)]
    congr 1
    omega
  · rw [if_neg he,if_neg (by have hq := q.isLt; omega)]
    congr 1
    omega

theorem turnaroundLabels_agree (b n : ℕ) (useSlide marked : Bool)
    {e : ℤ} (he : e ≠ 0) (q : Fin (n+1)) :
    initialCorridorLabel b n useSlide marked (((n:ℤ)+3)*e + q.val) =
      returnCorridorLabel b n e (((n:ℤ)+3)*e + q.val) := by
  let t := ((n:ℤ)+3)*e + (q.val:ℤ)
  have hq := q.isLt
  by_cases hepos : 0 < e
  · have hmul : (n : ℤ)+3 ≤ ((n : ℤ)+3)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    have ht : (n:ℤ)+1 < t := by dsimp [t]; omega
    have htm : ¬ t < ((n:ℤ)+3)*e := by dsimp [t]; omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    unfold initialCorridorLabel returnCorridorLabel
    have hmid : ¬ t = (n:ℤ)/2 := by omega
    simp [hepos,htm,show ¬ (0 ≤ t ∧ t < (n:ℤ)+1) by omega,
      show ¬ t = (n:ℤ)+1 by omega,hmid] <;> omega
  · have hmul : ((n:ℤ)+2)*e ≤ -((n:ℤ)+2) := by
      simpa using mul_le_mul_of_nonneg_left (show e ≤ (-1:ℤ) by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have ht : t < e := by dsimp [t]; rw [hsplit]; omega
    have htneg : t < 0 := by omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    simp [initialCorridorLabel,returnCorridorLabel,hepos,ht,
      show ¬ 0 ≤ t by omega, show ¬ t = (n:ℤ)+1 by omega,
      show ¬ t = (n:ℤ)/2 by omega]

def corridorRadius (n : ℕ) (K : ℕ → ℕ) : ℕ :=
  (slidePeak (n+1)+1)*K n

theorem corridorPadding_slack {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) :
    4*(corridorRadius n K + (n+1) + K n)+4+slideLength N+1 ≤ b n := by
  have hL := slideLength_monotone hn
  have hb := hBounds.2.2.2 n
  rw [Nat.mul_assoc] at hb
  have hA : corridorRadius n K + (n+1) + K n ≤
      (slidePeak (n+1)+(n+1)+2)*(K n+1) := by
    unfold corridorRadius
    have hh : 0 ≤ (n+1)*K n := Nat.zero_le _
    nlinarith
  omega

theorem nearCenter_is_padding {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1)
    {z : ℤ} (hlo : (b n:ℤ)-4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)-4 ≤ z)
    (hhi : z ≤ (b n:ℤ)+4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4) :
    (slideLength N:ℤ) ≤ z ∧ z+(slideLength N:ℤ) < I.card := by
  have hSlack := corridorPadding_slack hBounds hn
  have hSlack' : 4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4+(slideLength N:ℤ)+1 ≤ b n := by
    exact_mod_cast hSlack
  rw [hI]
  push_cast
  omega

theorem padding_initialCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (useSlide marked : Bool) (p : ℤ)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (initialCorridorLabel (b n) n useSlide marked) p := by
  intro q
  obtain ⟨hlo,hhi⟩ := initialCorridorLabel_bounds (b n) n useSlide marked (p+(q.val:ℤ))
  have hq := q.isLt
  exact nearCenter_is_padding hBounds hn hI (by omega) (by omega)

theorem padding_returnCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (e p : ℤ)
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (returnCorridorLabel (b n) n e) p := by
  intro q
  apply nearCenter_is_padding hBounds hn hI <;>
  unfold returnCorridorLabel corridorBaseLabel <;>
  have hq := q.isLt <;>
  split_ifs <;> omega

theorem corridorRankWindow_at_zero {k : ℕ} (b : ℕ → ℕ) (j₀ j : Fin k)
    (useSlide second : Bool) (n : ℕ) (q : Fin (n+1)) :
    (initialCorridorLabel (b n) n useSlide (decide (second=true ∧ j=j₀)) (q.val:ℤ)).toNat =
    corridorRank b j₀ useSlide second n j q.val := by
  unfold initialCorridorLabel corridorRank corridorBaseLabel
  have hq := q.isLt
  by_cases h : second = true ∧ j=j₀
  · cases useSlide with
    | false =>
        by_cases hm : q.val = n/2
        · have hm' : (q.val:ℤ) = (n:ℤ)/2 := by omega
          simp [h,hm,hm'] <;> omega
        · have hm' : (q.val:ℤ) ≠ (n:ℤ)/2 := by omega
          simp [h,hm,hm'] <;> omega
    | true =>
        have hq' : (q.val:ℤ) < (n:ℤ)+1 := by omega
        simp [h,hq'] <;> omega
  · simp [h]
    omega

end HypersmoothCounterexamples.Comparisons

