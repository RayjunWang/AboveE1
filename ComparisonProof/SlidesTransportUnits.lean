import ComparisonProof.SlidesTailData
import ComparisonProof.SlidesRank

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def quadrantOfIntSite {D : ℕ} (v : IntSite D) : Quadrant D := fun i => (v i).toNat

def siteShiftBy {D : ℕ} (v t : IntSite D) (n : ℤ) : IntSite D := fun i => v i+n*t i

theorem symbol_of_cropWitness {D : ℕ} {A : Type*} {x y : Quadrant D → A} {a b : Quadrant D}
    (h : forward a x = forward b y) (v : IntSite D)
    (hv : ∀ i, (a i : ℤ) ≤ v i) :
    x (quadrantOfIntSite v) =
      y (quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ)))) := by
  let w : Quadrant D := fun i => (v i).toNat-a i
  have he : x (w+a) = y (w+b) := congrFun h w
  have ha : w+a = quadrantOfIntSite v := by
    funext i
    change (v i).toNat - a i + a i = (v i).toNat
    have := hv i
    omega
  have hb : w+b = quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ))) := by
    funext i
    change (v i).toNat - a i + b i = (v i+((b i:ℤ)-(a i:ℤ))).toNat
    have := hv i
    omega
  rw [ha,hb] at he
  exact he

def paddedTailAdjacent {k N : ℕ} {I : SlideAlphabets k} (j : Fin k)
    (X Y : CorridorTailProduct I N) : Prop :=
  (∀ i : Fin k, i ≠ j → X i = Y i) ∧
    ∀ n : {n : ℕ // N ≤ n}, paddedOverlap (X j n) (Y j n)

theorem one_component_corridor {k N : ℕ} {I : SlideAlphabets k}
    {j : Fin k} {X Y : CorridorTailProduct I N} {e : ℤ}
    (hOther : ∀ i, i ≠ j → X i = Y i)
    (hWalk : ∀ n : {n : ℕ // N ≤ n}, paddedMove e (X j n) (Y j n)) :
    Walk (paddedTailAdjacent j) (unitSlideSigns e) X Y := by
  classical
  let update (w : CorridorTail I N j) : CorridorTailProduct I N := Function.update X j w
  have hw : Walk (fun x y : CorridorTail I N j => ∀ n, paddedOverlap (x n) (y n))
      (unitSlideSigns e) (X j) (Y j) := Walk.pi hWalk
  have hm := hw.map update (fun U V huv => show paddedTailAdjacent j (update U) (update V) from
    ⟨fun i hi => by simp [update,Function.update_of_ne hi],fun n => by simpa [update] using huv n⟩)
  have hX : update (X j) = X := Function.update_eq_self _ _
  have hY : update (Y j) = Y := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [update]
    · simp [update,Function.update_of_ne hi,hOther i hi]
  rwa [hX,hY] at hm

theorem paddedTail_edge_transport {k D : ℕ} {A : Type*} {f : TesterSpace k → Quadrant D → A}
    {code : A → Cantor} {b Q : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {a b' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a b')
    (j : Fin k) {X Y : CorridorTailProduct I N} {sgn : Bool}
    (hAdj : oriented (paddedTailAdjacent j) sgn X Y) (v : IntSite D)
    (hv : ∀ i, (cropBound N:ℤ) ≤ v i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (step sgn))) := by
  dsimp only
  have hCrop j i := hStab.2.2.2.2.2.1 j i
  cases sgn
  · have hSlide := corridorTester_paddedSlide hStab.1 hStab.2.1 j hAdj.1 hAdj.2
    have hW := hStab.2.2.2.2.2.2 j _ _ (corridorTester_head_word hStab.1 hStab.2.1 Y) hSlide
    have hEq := symbol_of_cropWitness hW.symm v (fun i =>
      (show (b' j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrop j i).2).trans (hv i))
    convert hEq using 2
    funext i
    unfold quadrantOfIntSite siteShiftBy slideMatrix step
    simp
  · have hSlide := corridorTester_paddedSlide hStab.1 hStab.2.1 j hAdj.1 hAdj.2
    have hW := hStab.2.2.2.2.2.2 j _ _ (corridorTester_head_word hStab.1 hStab.2.1 X) hSlide
    have hEq := symbol_of_cropWitness hW v (fun i =>
      (show (a j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrop j i).1).trans (hv i))
    have hSite :
        siteShiftBy v (fun i => slideMatrix a b' i j) (step true) =
          (fun i => v i+((b' j i:ℤ)-(a j i:ℤ))) := by
      funext i
      simp [siteShiftBy,slideMatrix,step]
    rw [hSite]
    exact hEq

theorem paddedTail_walk_transport {k D : ℕ} {A : Type*} {f : TesterSpace k → Quadrant D → A}
    {code : A → Cantor} {b Q : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {a b' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a b')
    (j : Fin k) {X Y : CorridorTailProduct I N} {s : List Bool}
    (hWalk : Walk (paddedTailAdjacent j) s X Y) (v : IntSite D)
    (hv : ∀ m i, (cropBound N:ℤ) ≤ siteShiftBy v (fun i => slideMatrix a b' i j)
      (total (s.take m)) i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (total s))) := by
  let t : IntSite D := fun i => slideMatrix a b' i j
  change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (total s)))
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
      have hOne := paddedTail_edge_transport hStab j he v hStep0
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
      change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite w) at hOne
      rw [hOne,hLong]
      have hFull := hAdd s.length
      rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
      rw [hFull]

end HypersmoothCounterexamples.Comparisons

