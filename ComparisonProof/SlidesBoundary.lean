import ComparisonProof.SlidesBudgets
import ComparisonProof.SlidesTransport

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def slideIdentity (D : ℕ) : SlideMatrix D D := fun i j => if i=j then 1 else 0

theorem slideMatInt_identity {D : ℕ} (c : IntSite D) :
    slideMatInt (slideIdentity D) c = c := by
  funext i
  unfold slideMatInt
  rw [Finset.sum_eq_single i]
  · simp [slideIdentity]
  · intro j _ hj
    simp [slideIdentity,Ne.symm hj]
  · simp

theorem slideMatReal_identity {D : ℕ} (c : Fin D → ℝ) :
    slideMatReal (slideIdentity D) c = c := by
  funext i
  unfold slideMatReal
  rw [Finset.sum_eq_single i]
  · simp [slideIdentity]
  · intro j _ hj
    simp [slideIdentity,Ne.symm hj]
  · simp

def goodSlideMatrix {D k : ℕ} (T : SlideMatrix D k) : Prop :=
  Function.Injective (slideMatReal T) ∧
    ∀ x ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0

theorem exists_integer_signedIdentity {k : ℕ} (hk : 0 < k) {T : SlideMatrix (k+1) k}
    (hT : goodSlideMatrix T) (i : Fin (k+1)) :
    ∃ c : IntSite k, c ⟨0,hk⟩ ≠ 0 ∧ slideMatInt T c i < 0 ∧
      (∀ h, h ≠ i → 0 < slideMatInt T c h) := by
  let W := slideIdentity (k+1)
  have hW : Function.Injective (slideMatReal W) := fun x y h => by
    simpa [W,slideMatReal_identity] using h
  have hPos (h j : Fin (k+1)) : 0 ≤ W h j := by
    simp only [W,slideIdentity]
    split <;> omega
  have hSub : Set.range (slideMatReal T) ⊆ Set.range (slideMatReal W) :=
    fun x _ => ⟨x,slideMatReal_identity x⟩
  obtain ⟨c,w,hEq,hc,hi,hh⟩ := exists_integer_signedChart hk T hT.1 hT.2 W hW hPos hSub i ⟨0,hk⟩
  rw [show slideMatInt W w = w from slideMatInt_identity w] at hEq
  exact ⟨c,hc,by rwa [hEq],by rwa [hEq]⟩

def signedIdentityChoicesFit {k : ℕ} (hk : 0 < k) (K : ℕ → ℕ) : Prop :=
  ∀ n ≥ 1, ∀ T : SlideMatrix (k+1) k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
    goodSlideMatrix T → ∀ i : Fin (k+1),
    ∃ c : IntSite k, c ⟨0,hk⟩ ≠ 0 ∧
      slideMatInt T c i < 0 ∧ (∀ h, h ≠ i → 0 < slideMatInt T c h) ∧
      coefficientWithin T n (K n) c

theorem exists_signedIdentityChoices {k : ℕ} (hk : 0 < k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      nonnegativeChoicesFit (k+1) k K ∧ signedIdentityChoicesFit hk K := by
  classical
  let c (T : SlideMatrix (k+1) k) (p : Option (Fin (k+1))) : IntSite k := match p with
    | none => if h : badSlideMatrix T then (exists_integer_nonnegativeCoefficients h).choose else 0
    | some i => if h : goodSlideMatrix T then (exists_integer_signedIdentity hk h i).choose else 0
  obtain ⟨b,K,hBounds,hRanks,hFit⟩ := exists_slideBudget c
  refine ⟨b,K,hBounds,hRanks,?_,?_⟩
  · intro n hn T hT hbad
    have hc : c T none ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T (c T none) i := by
      simpa [c,hbad] using (exists_integer_nonnegativeCoefficients hbad).choose_spec
    exact ⟨c T none,hc.1,hc.2,hFit n hn T hT none⟩
  · intro n hn T hT hg i
    have hc : c T (some i) ⟨0,hk⟩ ≠ 0 ∧ slideMatInt T (c T (some i)) i < 0 ∧
        (∀ h, h ≠ i → 0 < slideMatInt T (c T (some i)) h) := by
      simpa [c,hg] using (exists_integer_signedIdentity hk hg i).choose_spec
    exact ⟨c T (some i),hc.1,hc.2.1,hc.2.2,hFit n hn T hT (some i)⟩

def slideHeight (K : ℕ → ℕ) (l : ℕ) : ℕ :=
  (slidePeak (l+1)+5)*(K l+1)+l

theorem slideHeight_monotone {K : ℕ → ℕ} (hK : Monotone K) :
    Monotone (slideHeight K) := by
  intro l m hl
  unfold slideHeight
  gcongr
  · exact slidePeak_monotone (Nat.add_le_add_right hl _)
  · exact hK hl

theorem slideHeight_self_le (K : ℕ → ℕ) (l : ℕ) : l ≤ slideHeight K l :=
  Nat.le_add_left _ _

theorem boundary_shell_for_site {D N : ℕ} {K : ℕ → ℕ} (hK : Monotone K)
    (v : Quadrant D) (i : Fin D) (hmax : ∀ h, v h ≤ v i) (hvi : slideHeight K N < v i) :
    ∃ l > N, (∀ h, v h + K N ≤ slideHeight K l) ∧
      (slidePeak l+3)*K N < v i := by
  let P (l : ℕ) : Prop := v i+K N ≤ slideHeight K l
  have hP : ∃ l, P l := ⟨v i+K N,slideHeight_self_le K _⟩
  let l := Nat.find hP
  have hL : P l := Nat.find_spec hP
  have hl : N < l := by
    by_contra h
    have h' := slideHeight_monotone hK (show l ≤ N by omega)
    unfold P at hL
    omega
  have hlPrev : l-1 < l := by omega
  have hPrev : ¬ P (l-1) := Nat.find_min hP hlPrev
  have hPrevLower : (slidePeak l+3)*K N + K N ≤ slideHeight K (l-1) := by
    have hKn : K N ≤ K (l-1) := hK (by omega)
    unfold slideHeight
    rw [show l-1+1 = l by omega]
    calc
      (slidePeak l+3)*K N + K N = (slidePeak l+4)*K N := by ring
      _ ≤ (slidePeak l+5)*(K (l-1)+1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  unfold P at hPrev hL
  refine ⟨l,hl,fun h => (Nat.add_le_add_right (hmax h) _).trans hL,by omega⟩

theorem boundaryCorridor_deep {D N l : ℕ} {K : ℕ → ℕ}
    (hl : N ≤ l) (v : Quadrant D) (i : Fin D) (t : IntSite D)
    (hv : ∀ h, 2*K N ≤ v h)
    (hi : (slidePeak l+3)*K N < v i)
    (hT : ∀ h, (t h).natAbs ≤ K N)
    (hPos : ∀ h, h ≠ i → 0 < t h) :
    ∀ m h, (2*K N:ℤ) ≤ siteShiftBy (fun h => (v h:ℤ)) t (total ((slideSigns N l).take m)) h := by
  intro m h
  set z := total ((slideSigns N l).take m)
  obtain ⟨hz,hzP⟩ := prefix_slideSigns hl m
  change 0 ≤ z at hz
  change z ≤ (slidePeak l:ℤ) at hzP
  change (2*K N:ℤ) ≤ (v h:ℤ) + z*t h
  have hvZ : (2*K N:ℤ) ≤ v h := by exact_mod_cast hv h
  by_cases hh : h=i
  · subst h
    have hTi := hT i
    have hNeg : -(K N : ℤ) ≤ t i := by omega
    have hKZ : (0:ℤ) ≤ K N := by positivity
    have hmul : -(slidePeak l:ℤ)*(K N:ℤ) ≤ z*t i := by
      calc
        -(slidePeak l:ℤ)*(K N:ℤ) ≤ z * -(K N:ℤ) := by
          have := mul_le_mul_of_nonneg_right hzP hKZ
          linarith only [this,neg_mul (slidePeak l:ℤ) (K N:ℤ),mul_neg z (K N:ℤ)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hNeg hz
    have hiZ : ((slidePeak l:ℤ)+3)*(K N:ℤ) < v i := by exact_mod_cast hi
    nlinarith only [hmul,hiZ,hKZ]
  · exact hvZ.trans (le_add_of_nonneg_right (mul_nonneg hz (hPos h hh).le))

end HypersmoothCounterexamples.Comparisons
