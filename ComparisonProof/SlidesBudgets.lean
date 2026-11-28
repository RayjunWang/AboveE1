import ComparisonProof.SlidesIntegerGeometry

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev BoundedSlideMatrices (D k J : ℕ) :=
  {T : SlideMatrix D k // ∀ i j, (T i j).natAbs ≤ J}

instance boundedSlideMatrices_finite (D k J : ℕ) : Finite (BoundedSlideMatrices D k J) := by
  let f (T : BoundedSlideMatrices D k J) (i : Fin D) (j : Fin k) : Fin (2*J+1) :=
    ⟨(T.val i j+J).toNat,by have := T.property i j; omega⟩
  apply Finite.of_injective f
  intro T W h
  apply Subtype.ext
  funext i j
  have hval := congrArg Fin.val (congrFun (congrFun h i) j)
  change (T.val i j+J).toNat = (W.val i j+J).toNat at hval
  have hT := T.property i j
  have hW := W.property i j
  omega

def slideWitnessCost {D k : ℕ} (T : SlideMatrix D k) (n : ℕ) (c : IntSite k) : ℕ :=
  coefficientNorm c + cropBound n * coefficientNorm c + ∑ i, (slideMatInt T c i).natAbs

theorem coefficientWithin_of_cost {D k : ℕ} (T : SlideMatrix D k) (n L : ℕ) (c : IntSite k)
    (hc : slideWitnessCost T n c ≤ L) :
    coefficientWithin T n L c := by
  unfold slideWitnessCost at hc
  refine ⟨by omega,fun i => ?_,by omega⟩
  have hi : (slideMatInt T c i).natAbs ≤ ∑ j, (slideMatInt T c j).natAbs :=
    Finset.single_le_sum (f := fun i => (slideMatInt T c i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

noncomputable def slideWitnessBudget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) (n : ℕ) : ℕ := by
  letI := Fintype.ofFinite (BoundedSlideMatrices D k (cropBound n))
  exact Finset.univ.sup
    (fun p : BoundedSlideMatrices D k (cropBound n) × ι => slideWitnessCost p.1.val n (witness p.1.val p.2))

theorem slideWitnessCost_le_budget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) (n : ℕ) (T : SlideMatrix D k)
    (hT : ∀ i j, (T i j).natAbs ≤ cropBound n) (i : ι) :
    slideWitnessCost T n (witness T i) ≤ slideWitnessBudget witness n := by
  unfold slideWitnessBudget
  exact Finset.le_sup (f := fun p : BoundedSlideMatrices D k (cropBound n) × ι =>
    slideWitnessCost p.1.val n (witness p.1.val p.2))
    (Finset.mem_univ (⟨T,hT⟩,i))

theorem exists_slideBudget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      ∀ n ≥ 1, ∀ T : SlideMatrix D k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
        ∀ i : ι, coefficientWithin T n (K n) (witness T i) := by
  let K : ℕ → ℕ := Nat.rec 1 fun n val => max val (max (cropBound (n+1)) (slideWitnessBudget witness (n+1)))
  let r (n : ℕ) := slidePeak (n+1) + (n+1) + 2
  let b (n : ℕ) := 20 * r n * (K n+1) + 10 * (slideLength n+1)
  have hMon : Monotone K := monotone_nat_of_le_succ fun n =>
    show K n ≤ max (K n) _ from le_max_left _ _
  have hBound (n : ℕ) (hn : 1 ≤ n) :
      cropBound n ≤ K n ∧ slideWitnessBudget witness n ≤ K n := by
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨b,K,⟨hMon,rfl,fun n hn => ⟨hMon (Nat.zero_le _),(hBound n hn).1⟩,fun n => le_rfl⟩,?_,?_⟩
  · intro n
    change r n ≤ 2 * b n + 1
    calc
      r n ≤ 20 * r n := by omega
      _ ≤ 20 * r n * (K n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ b n := Nat.le_add_right _ _
      _ ≤ 2 * b n + 1 := by omega
  · intro n hn T hT i
    exact coefficientWithin_of_cost T n (K n) _
      ((slideWitnessCost_le_budget witness n T hT i).trans (hBound n hn).2)

theorem exists_nonnegativeSlideChoices (D k : ℕ) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧ nonnegativeChoicesFit D k K := by
  classical
  let c (T : SlideMatrix D k) (_ : Unit) : IntSite k :=
    if h : badSlideMatrix T then (exists_integer_nonnegativeCoefficients h).choose else 0
  obtain ⟨b,K,hBounds,hRanks,hFit⟩ := exists_slideBudget c
  refine ⟨b,K,hBounds,hRanks,?_⟩
  intro n hn T hT hbad
  have hc : c T () ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T (c T ()) i := by
    simpa [c,hbad] using (exists_integer_nonnegativeCoefficients hbad).choose_spec
  exact ⟨c T (),hc.1,hc.2,hFit n hn T hT ()⟩

end HypersmoothCounterexamples.Comparisons
