import ComparisonProof.SlidesTransportUnits

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def corridorMacro {k N : ℕ} {I : SlideAlphabets k} (c : IntSite k)
    (X Y : CorridorTailProduct I N) : Prop :=
  ∀ j n, paddedMove (c j) (X j n) (Y j n)

def prefixCoefficients {k : ℕ} (c : IntSite k) (m : ℕ) : IntSite k :=
  fun j => if j.val < m then c j else 0

def mixCorridorTail {k N : ℕ} {I : SlideAlphabets k}
    (X Y : CorridorTailProduct I N) (m : ℕ) : CorridorTailProduct I N :=
  fun j => if j.val < m then Y j else X j

theorem slideMatInt_add {D k : ℕ} (T : SlideMatrix D k) (c e : IntSite k) :
    slideMatInt T (c+e) = slideMatInt T c + slideMatInt T e := by
  funext i
  simp [slideMatInt,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem slideMatInt_single {D k : ℕ} (T : SlideMatrix D k) (j : Fin k) (e : ℤ) (i : Fin D) :
    slideMatInt T (Pi.single j e) i = T i j * e := by
  unfold slideMatInt
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem slideMatInt_neg {D k : ℕ} (T : SlideMatrix D k) (c : IntSite k) :
    slideMatInt T (-c) = -slideMatInt T c := by
  funext i
  simp [slideMatInt,Pi.neg_apply]

theorem coefficientNorm_neg {k : ℕ} (c : IntSite k) :
    coefficientNorm (-c) = coefficientNorm c := by
  simp [coefficientNorm,Pi.neg_apply]

theorem natAbs_sum_bound {ι : Type*} {s : Finset ι} (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left hs _)

theorem slideMatInt_natAbs_bound {D k : ℕ} (T : SlideMatrix D k) (J : ℕ)
    (hT : ∀ i j, (T i j).natAbs ≤ J) (c : IntSite k) (i : Fin D) :
    (slideMatInt T c i).natAbs ≤ J * coefficientNorm c := by
  unfold slideMatInt coefficientNorm
  rw [Finset.mul_sum]
  exact (natAbs_sum_bound _).trans (Finset.sum_le_sum fun j _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (hT i j))

theorem natAbs_total_unitSlideSigns_le (e : ℤ) (m : ℕ) :
    (total ((unitSlideSigns e).take m)).natAbs ≤ e.natAbs := by
  obtain ⟨ha,hb⟩ := prefix_total_unitSlideSigns e m
  by_cases he : 0 ≤ e
  · rw [min_eq_left he] at ha
    rw [max_eq_right he] at hb
    omega
  · rw [min_eq_right (by omega : e ≤ 0)] at ha
    rw [max_eq_left (by omega : e ≤ 0)] at hb
    omega

theorem prefixCoefficients_add_single {k : ℕ} (c : IntSite k) (j : Fin k) :
    prefixCoefficients c (j.val+1) = prefixCoefficients c j.val + Pi.single j (c j) := by
  classical
  funext i
  by_cases hi : i=j
  · subst i
    simp [prefixCoefficients]
  · have hval : i.val ≠ j.val := fun h => hi (Fin.ext h)
    have hiff : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp [prefixCoefficients,hiff,Pi.single_eq_of_ne hi]

theorem coefficientNorm_prefix_add_single {k : ℕ}
    (c : IntSite k) (j : Fin k) (z : ℤ) (hz : z.natAbs ≤ (c j).natAbs) :
    coefficientNorm (prefixCoefficients c j.val + Pi.single j z) ≤ coefficientNorm c := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=j
  · subst i
    simpa [prefixCoefficients] using hz
  · simp only [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero,prefixCoefficients]
    split <;> simp

theorem corridorMacro_forward_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} (hMove : corridorMacro c X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (v + slideMatInt (slideMatrix a a') c)) := by
  classical
  let T := slideMatrix a a'
  let s (m : ℕ) : IntSite D := v + slideMatInt T (prefixCoefficients c m)
  let w (m : ℕ) := mixCorridorTail X Y m
  have hT := slideMatrix_columns_bound hStab.2.2.2.2.2.1
  have hCrop : cropBound N ≤ K N := (hBounds.2.2.1 N hStab.2.2.1).2
  have hAll (m : ℕ) (hm : m ≤ k) :
      f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
        f (corridorTester hStab.1 hStab.2.1 (w m)) (quadrantOfIntSite (s m)) := by
    induction m with
    | zero =>
      have hw : w 0 = X := by funext j; simp [w,mixCorridorTail]
      have hs : s 0 = v := by funext i; simp [s,slideMatInt,prefixCoefficients]
      rw [hw,hs]
    | succ m ih =>
      let j : Fin k := ⟨m,by omega⟩
      have hOther (j' : Fin k) (hj' : j' ≠ j) : w m j' = w (m+1) j' := by
        have hVal : j'.val ≠ m := fun h => hj' (Fin.ext h)
        have hIff : j'.val < m ↔ j'.val < m+1 := by omega
        simp [w,mixCorridorTail,hIff]
      have hMoves (n : {n : ℕ // N ≤ n}) : paddedMove (c j) (w m j n) (w (m+1) j n) := by
        simpa [w,mixCorridorTail,j] using hMove j n
      have hWalk := one_component_corridor hOther hMoves
      have hSite (z : ℤ) : siteShiftBy (s m) (fun i => T i j) z =
          v + slideMatInt T (prefixCoefficients c m + Pi.single j z) := by
        funext i
        rw [slideMatInt_add]
        simp only [siteShiftBy,s,Pi.add_apply,slideMatInt_single]
        ring
      have hDeep (r : ℕ) (i : Fin D) :
          (cropBound N : ℤ) ≤ siteShiftBy (s m) (fun i => slideMatrix a a' i j)
            (total ((unitSlideSigns (c j)).take r)) i := by
        rw [show (fun i => slideMatrix a a' i j) = (fun i => T i j) from rfl,hSite]
        let z := total ((unitSlideSigns (c j)).take r)
        let e := prefixCoefficients c m + Pi.single j z
        have hz := natAbs_total_unitSlideSigns_le (c j) r
        have he : coefficientNorm e ≤ coefficientNorm c := coefficientNorm_prefix_add_single c j z hz
        have hDisp : (slideMatInt T e i).natAbs ≤ K N :=
          (slideMatInt_natAbs_bound T (cropBound N) hT e i).trans
            ((Nat.mul_le_mul_left _ he).trans hCoefficient.2.2)
        change (cropBound N : ℤ) ≤ v i + slideMatInt T e i
        have := hv i
        omega
      have hEq := paddedTail_walk_transport hStab j hWalk (s m) hDeep
      change _ = f (corridorTester hStab.1 hStab.2.1 (w (m+1)))
        (quadrantOfIntSite (siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))))) at hEq
      have hEnd : siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))) = s (m+1) := by
        rw [total_unitSlideSigns,hSite,← prefixCoefficients_add_single c j]
      rw [hEnd] at hEq
      exact (ih (Nat.le_of_succ_le hm)).trans hEq
  have hw : w k = Y := by funext j; simp [w,mixCorridorTail,j.isLt]
  have hs : prefixCoefficients c k = c := by funext j; simp [prefixCoefficients,j.isLt]
  simpa only [hw,s,hs] using hAll k le_rfl

theorem corridorMacro_reverse {k N : ℕ} {I : SlideAlphabets k} {c : IntSite k}
    {X Y : CorridorTailProduct I N} (h : corridorMacro c X Y) : corridorMacro (-c) Y X := by
  intro j n
  have hw := (h j n).reverse
  simpa only [inverse_unitSlideSigns,Pi.neg_apply] using hw

theorem corridorMacro_edge_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} {sgn : Bool} (hMove : oriented (corridorMacro c) sgn X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (step sgn))) := by
  cases sgn
  · have hNeg : coefficientWithin (slideMatrix a a') N (K N) (-c) := by
      simpa [coefficientWithin,coefficientNorm_neg,slideMatInt_neg,Pi.neg_apply] using hCoefficient
    have hEq := corridorMacro_forward_transport hStab hBounds (-c) hNeg (corridorMacro_reverse hMove) v hv
    rw [slideMatInt_neg] at hEq
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step false) =
        v + (-slideMatInt (slideMatrix a a') c) := by funext i; simp [siteShiftBy,step]
    rwa [hSite]
  · have hEq := corridorMacro_forward_transport hStab hBounds c hCoefficient hMove v hv
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step true) =
        v + slideMatInt (slideMatrix a a') c := by funext i; simp [siteShiftBy,step]
    rwa [hSite]

theorem corridorMacro_walk_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} {s : List Bool} (hWalk : Walk (corridorMacro c) s X Y)
    (v : IntSite D) (hv : ∀ m i, (2 * K N : ℤ) ≤
      siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (s.take m)) i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (total s))) := by
  let t := slideMatInt (slideMatrix a a') c
  induction hWalk generalizing v with
  | nil w =>
    have hz : siteShiftBy v t 0 = v := by funext i; simp [siteShiftBy]
    rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
    let w := siteShiftBy v t (step sign)
    have hStep0 (i : Fin D) : (2 * K N : ℤ) ≤ v i := by
      simpa [siteShiftBy,total] using hv 0 i
    have hOne := corridorMacro_edge_transport hStab hBounds c hCoefficient he v hStep0
    have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
        siteShiftBy v t (total ((sign :: s).take (m+1))) := by
      funext i
      change v i + step sign*t i+total (s.take m)*t i =
        v i+(step sign+total (s.take m))*t i
      ring
    have hTailDeep (m : ℕ) (i : Fin D) :
        (2 * K N : ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
      rw [hAdd]
      exact hv (m+1) i
    have hLong := ih w hTailDeep
    change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite w) at hOne
    rw [hOne,hLong]
    have hFull := hAdd s.length
    rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
    rw [hFull]

end HypersmoothCounterexamples.Comparisons
