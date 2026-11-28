import ComparisonProof.SlidesTaggedPaths
import ComparisonProof.SlidesTransportMacro

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev TaggedCorridorTail {k : ℕ} (I : SlideAlphabets k) (N : ℕ) (j : Fin k) :=
  ∀ n : {n : ℕ // N ≤ n}, TaggedPaddedWord (I n.val j) (n.val+1) (slideLength N)

abbrev TaggedCorridorTailProduct {k : ℕ} (I : SlideAlphabets k) (N : ℕ) :=
  ∀ j : Fin k, TaggedCorridorTail I N j

def taggedTailAdjacent {k N : ℕ} {I : SlideAlphabets k} (j : Fin k)
    (X Y : TaggedCorridorTailProduct I N) : Prop :=
  (∀ i : Fin k, i ≠ j → X i = Y i) ∧
    ∀ n : {n : ℕ // N ≤ n}, taggedPaddedOverlap (X j n) (Y j n)

def taggedCorridorMacro {k N : ℕ} {I : SlideAlphabets k} (c : IntSite k)
    (X Y : TaggedCorridorTailProduct I N) : Prop :=
  ∀ j n, taggedPaddedMove (c j) (X j n) (Y j n)

def mixTaggedCorridorTail {k N : ℕ} {I : SlideAlphabets k}
    (X Y : TaggedCorridorTailProduct I N) (m : ℕ) : TaggedCorridorTailProduct I N :=
  fun j => if j.val < m then Y j else X j

def TaggedCropWitnesses {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    (f : TaggedCorridorTailProduct I N → Quadrant D → A) (a b : Fin k → Quadrant D) : Prop :=
  (∀ j i, a j i ≤ cropBound N ∧ b j i ≤ cropBound N) ∧
    (∀ j X Y, taggedTailAdjacent j X Y → forward (a j) (f X) = forward (b j) (f Y))

theorem tagged_one_component_corridor {k N : ℕ} {I : SlideAlphabets k}
    {j : Fin k} {X Y : TaggedCorridorTailProduct I N} {e : ℤ}
    (hOther : ∀ i, i ≠ j → X i = Y i)
    (hWalk : ∀ n : {n : ℕ // N ≤ n}, taggedPaddedMove e (X j n) (Y j n)) :
    Walk (taggedTailAdjacent j) (unitSlideSigns e) X Y := by
  classical
  let update (w : TaggedCorridorTail I N j) : TaggedCorridorTailProduct I N := Function.update X j w
  have hw : Walk (fun x y : TaggedCorridorTail I N j => ∀ n, taggedPaddedOverlap (x n) (y n))
      (unitSlideSigns e) (X j) (Y j) := Walk.pi hWalk
  have hm := hw.map update (fun U V huv => show taggedTailAdjacent j (update U) (update V) from
    ⟨fun i hi => by simp [update,Function.update_of_ne hi],fun n => by simpa [update] using huv n⟩)
  have hX : update (X j) = X := Function.update_eq_self _ _
  have hY : update (Y j) = Y := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [update]
    · simp [update,Function.update_of_ne hi,hOther i hi]
  rwa [hX,hY] at hm

theorem taggedTail_edge_transport {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {f : TaggedCorridorTailProduct I N → Quadrant D → A} {a b : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a b)
    (j : Fin k) {X Y : TaggedCorridorTailProduct I N} {sgn : Bool}
    (hAdj : oriented (taggedTailAdjacent j) sgn X Y) (v : IntSite D)
    (hv : ∀ i, (cropBound N:ℤ) ≤ v i) :
    let t : IntSite D := fun i => slideMatrix a b i j
    f X (quadrantOfIntSite v) = f Y (quadrantOfIntSite (siteShiftBy v t (step sgn))) := by
  dsimp only
  cases sgn
  · have hW := hCrops.2 j Y X hAdj
    have hEq := symbol_of_cropWitness hW.symm v (fun i =>
      (show (b j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrops.1 j i).2).trans (hv i))
    convert hEq using 2
    funext i
    simp [quadrantOfIntSite,siteShiftBy,slideMatrix,step]
  · have hW := hCrops.2 j X Y hAdj
    have hEq := symbol_of_cropWitness hW v (fun i =>
      (show (a j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrops.1 j i).1).trans (hv i))
    have hSite : siteShiftBy v (fun i => slideMatrix a b i j) (step true) =
        (fun i => v i+((b j i:ℤ)-(a j i:ℤ))) := by
      funext i
      simp [siteShiftBy,slideMatrix,step]
    rwa [hSite]

theorem taggedTail_walk_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {a b' : Fin k → Quadrant D} (hCrops : TaggedCropWitnesses f a b')
    (j : Fin k) {X Y : TaggedCorridorTailProduct I N} {s : List Bool}
    (hWalk : Walk (taggedTailAdjacent j) s X Y) (v : IntSite D)
    (hv : ∀ m i, (cropBound N:ℤ) ≤ siteShiftBy v (fun i => slideMatrix a b' i j)
      (total (s.take m)) i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f X (quadrantOfIntSite v) =
      f Y (quadrantOfIntSite (siteShiftBy v t (total s))) := by
  let t : IntSite D := fun i => slideMatrix a b' i j
  change _ = f Y (quadrantOfIntSite (siteShiftBy v t (total s)))
  induction hWalk generalizing v with
  | nil w =>
      have hz : siteShiftBy v t 0 = v := by
        funext i
        simp [siteShiftBy]
      rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
      let w := siteShiftBy v t (step sign)
      have hStep0 (i : Fin D) : (cropBound N:ℤ) ≤ v i := by
        simpa [siteShiftBy,total] using hv 0 i
      have hOne := taggedTail_edge_transport hCrops j he v hStep0
      have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
          siteShiftBy v t (total ((sign :: s).take (m+1))) := by
        funext i
        change v i + step sign*t i+total (s.take m)*t i =
          v i+(step sign+total (s.take m))*t i
        ring
      have hTailDeep (m : ℕ) (i : Fin D) :
          (cropBound N:ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
        rw [hAdd]
        exact hv (m+1) i
      have hLong := ih w hTailDeep
      change _ = f Y (quadrantOfIntSite w) at hOne
      rw [hOne,hLong]
      have hFull := hAdd s.length
      rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
      rw [hFull]

theorem taggedCorridorMacro_forward_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {b K : ℕ → ℕ} {a a' : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a a') (hN : 1 ≤ N)
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : TaggedCorridorTailProduct I N} (hMove : taggedCorridorMacro c X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f X (quadrantOfIntSite v) =
      f Y
        (quadrantOfIntSite (v + slideMatInt (slideMatrix a a') c)) := by
  classical
  let T := slideMatrix a a'
  let s (m : ℕ) : IntSite D := v + slideMatInt T (prefixCoefficients c m)
  let w (m : ℕ) := mixTaggedCorridorTail X Y m
  have hT := slideMatrix_columns_bound hCrops.1
  have hCrop : cropBound N ≤ K N := (hBounds.2.2.1 N hN).2
  have hAll (m : ℕ) (hm : m ≤ k) :
      f X (quadrantOfIntSite v) =
        f (w m) (quadrantOfIntSite (s m)) := by
    induction m with
    | zero =>
      have hw : w 0 = X := by funext j; simp [w,mixTaggedCorridorTail]
      have hs : s 0 = v := by funext i; simp [s,slideMatInt,prefixCoefficients]
      rw [hw,hs]
    | succ m ih =>
      let j : Fin k := ⟨m,by omega⟩
      have hOther (j' : Fin k) (hj' : j' ≠ j) : w m j' = w (m+1) j' := by
        have hVal : j'.val ≠ m := fun h => hj' (Fin.ext h)
        have hIff : j'.val < m ↔ j'.val < m+1 := by omega
        simp [w,mixTaggedCorridorTail,hIff]
      have hMoves (n : {n : ℕ // N ≤ n}) : taggedPaddedMove (c j) (w m j n) (w (m+1) j n) := by
        simpa [w,mixTaggedCorridorTail,j] using hMove j n
      have hWalk := tagged_one_component_corridor hOther hMoves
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
      have hEq := taggedTail_walk_transport hCrops j hWalk (s m) hDeep
      change _ = f (w (m+1))
        (quadrantOfIntSite (siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))))) at hEq
      have hEnd : siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))) = s (m+1) := by
        rw [total_unitSlideSigns,hSite,← prefixCoefficients_add_single c j]
      rw [hEnd] at hEq
      exact (ih (Nat.le_of_succ_le hm)).trans hEq
  have hw : w k = Y := by funext j; simp [w,mixTaggedCorridorTail,j.isLt]
  have hs : prefixCoefficients c k = c := by funext j; simp [prefixCoefficients,j.isLt]
  simpa only [hw,s,hs] using hAll k le_rfl

theorem taggedCorridorMacro_reverse {k N : ℕ} {I : SlideAlphabets k} {c : IntSite k}
    {X Y : TaggedCorridorTailProduct I N} (h : taggedCorridorMacro c X Y) : taggedCorridorMacro (-c) Y X := by
  intro j n
  have hw := (h j n).reverse
  simpa only [inverse_unitSlideSigns,Pi.neg_apply] using hw

theorem taggedCorridorMacro_edge_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {b K : ℕ → ℕ} {a a' : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a a') (hN : 1 ≤ N)
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : TaggedCorridorTailProduct I N} {sgn : Bool} (hMove : oriented (taggedCorridorMacro c) sgn X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f X (quadrantOfIntSite v) =
      f Y
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (step sgn))) := by
  cases sgn
  · have hNeg : coefficientWithin (slideMatrix a a') N (K N) (-c) := by
      simpa [coefficientWithin,coefficientNorm_neg,slideMatInt_neg,Pi.neg_apply] using hCoefficient
    have hEq := taggedCorridorMacro_forward_transport hCrops hN hBounds (-c) hNeg (taggedCorridorMacro_reverse hMove) v hv
    rw [slideMatInt_neg] at hEq
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step false) =
        v + (-slideMatInt (slideMatrix a a') c) := by funext i; simp [siteShiftBy,step]
    rwa [hSite]
  · have hEq := taggedCorridorMacro_forward_transport hCrops hN hBounds c hCoefficient hMove v hv
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step true) =
        v + slideMatInt (slideMatrix a a') c := by funext i; simp [siteShiftBy,step]
    rwa [hSite]

theorem taggedCorridorMacro_walk_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {b K : ℕ → ℕ} {a a' : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a a') (hN : 1 ≤ N)
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : TaggedCorridorTailProduct I N} {s : List Bool} (hWalk : Walk (taggedCorridorMacro c) s X Y)
    (v : IntSite D) (hv : ∀ m i, (2 * K N : ℤ) ≤
      siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (s.take m)) i) :
    f X (quadrantOfIntSite v) =
      f Y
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
    have hOne := taggedCorridorMacro_edge_transport hCrops hN hBounds c hCoefficient he v hStep0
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
    change _ = f Y (quadrantOfIntSite w) at hOne
    rw [hOne,hLong]
    have hFull := hAdd s.length
    rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
    rw [hFull]

end HypersmoothCounterexamples.Comparisons
