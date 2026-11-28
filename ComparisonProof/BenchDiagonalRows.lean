import ComparisonProof.BenchRowEnds
import ComparisonProof.BenchRayColors
import ComparisonProof.SiteAxis

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

abbrev diagonalUnit : Quadrant 2 := fun _ => 1

def diagonalPoint (a b : ℕ) : Quadrant 2 := Fin.cons a (fun _ => b)

@[simp] theorem diagonalPoint_first (a b : ℕ) : diagonalPoint a b 0 = a := rfl

@[simp] theorem diagonalPoint_second (a b : ℕ) : diagonalPoint a b 1 = b := rfl

theorem diagonalPoint_eta (v : Quadrant 2) : diagonalPoint (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

def diagonalShear (flip : Bool) : (ℕ × ℕ) →+ Quadrant 2 where
  toFun v := if flip then diagonalPoint (v.1+v.2) v.1 else diagonalPoint v.1 (v.1+v.2)
  map_zero' := by
    cases flip <;> funext i <;> fin_cases i <;> rfl
  map_add' := by
    intro u v
    cases flip <;> funext i <;> fin_cases i <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem diagonalShear_false_apply (i j : ℕ) :
    diagonalShear false (i,j) = diagonalPoint i (i+j) := rfl

@[simp] theorem diagonalShear_true_apply (i j : ℕ) :
    diagonalShear true (i,j) = diagonalPoint (i+j) i := rfl

@[simp] theorem diagonalShear_horizontal (flip : Bool) :
    diagonalShear flip (1,0) = diagonalUnit := by
  cases flip <;> funext i <;> fin_cases i <;> rfl

def diagonalRows {A : Type u} (flip : Bool) (x : Quadrant 2 → A) : ℕ → ℕ → A :=
  fun j i => x (diagonalShear flip (i,j))

theorem measurable_diagonalRows {A : Type u} [MeasurableSpace A] (flip : Bool) :
    Measurable (diagonalRows (A := A) flip) := by
  exact measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem diagonalRows_crop {A : Type u} (flip : Bool) (x : Quadrant 2 → A) (p : ℕ × ℕ) :
    diagonalRows flip (forward (diagonalShear flip p) x) =
      fun j i => diagonalRows flip x (j+p.2) (i+p.1) := by
  funext j i
  unfold diagonalRows forward
  rw [← map_add]
  rfl

theorem diagonalRows_ray {A : Type u} (flip : Bool) (x : Quadrant 2 → A) (j : ℕ) :
    diagonalRows flip x j = alongRay x diagonalUnit (diagonalShear flip (0,j)) := by
  funext i
  unfold diagonalRows alongRay
  have he : i • diagonalUnit = diagonalShear flip (i,0) := by
    rw [← diagonalShear_horizontal flip,← map_nsmul]
    congr 1
    exact Prod.ext (by simp [nsmul_eq_mul]) (by simp [nsmul_eq_mul])
  rw [he,← map_add]
  change x (diagonalShear flip (i,j)) = x (diagonalShear flip (0+i,j+0))
  simp

theorem diagonalRows_allEventuallyConstant {A : Type u} (flip : Bool) {x : Quadrant 2 → A}
    (h : ¬HasNonconstantRay x diagonalUnit) :
    ∀ j, ∃ a, StableRowFrom (diagonalRows flip x j) a := by
  classical
  intro j
  have hn : ¬NonconstantTail (diagonalRows flip x j) := by
    rw [diagonalRows_ray]
    exact fun h' => h ⟨_,h'⟩
  unfold NonconstantTail at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  exact ⟨a,stableRowFrom_iff_same.mpr ha⟩

theorem exists_diagonalShear_crops (flip : Bool) (a b : Quadrant 2) :
    ∃ t : Quadrant 2, ∃ p q : ℕ × ℕ,
      diagonalShear flip p = a+t ∧ diagonalShear flip q = b+t := by
  cases flip
  · refine ⟨diagonalPoint 0 (a 0+b 0),(a 0,a 1+b 0),(b 0,b 1+a 0),?_,?_⟩
    all_goals
      funext i
      fin_cases i <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  · refine ⟨diagonalPoint (a 1+b 1) 0,(a 1,a 0+b 1),(b 1,b 0+a 1),?_,?_⟩
    all_goals
      funext i
      fin_cases i <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem diagonalRows_unbounded_forward {A : Type u} (flip : Bool) (x : Quadrant 2 → A)
    (a : Quadrant 2) :
    RowEndsUnbounded (diagonalRows flip (forward a x)) ↔ RowEndsUnbounded (diagonalRows flip x) := by
  obtain ⟨t,p,q,hp,hq⟩ := exists_diagonalShear_crops flip a 0
  rw [zero_add] at hq
  calc
    RowEndsUnbounded (diagonalRows flip (forward a x)) ↔
      RowEndsUnbounded (diagonalRows flip (forward (diagonalShear flip q) (forward a x))) := by
        rw [diagonalRows_crop,rowEndsUnbounded_shift]
    _ ↔ RowEndsUnbounded (diagonalRows flip (forward (diagonalShear flip p) x)) := by
      rw [forward_add_eq, hq, hp, add_comm t a]
    _ ↔ RowEndsUnbounded (diagonalRows flip x) := by
      rw [diagonalRows_crop,rowEndsUnbounded_shift]

theorem diagonalRows_unbounded_shiftRel {A : Type u} (flip : Bool) {x y : Quadrant 2 → A}
    (h : ShiftRel 2 A x y) :
    RowEndsUnbounded (diagonalRows flip x) ↔ RowEndsUnbounded (diagonalRows flip y) := by
  obtain ⟨a,b,he⟩ := h
  rw [← diagonalRows_unbounded_forward flip x a,← diagonalRows_unbounded_forward flip y b,he]

theorem rows_uniform_end_of_bounded {A : Type u} (rows : ℕ → ℕ → A)
    (hR : ∀ j, ∃ a, StableRowFrom (rows j) a) (hB : ¬ RowEndsUnbounded rows) :
    ∃ N, ∀ j, StableRowFrom (rows j) N := by
  classical
  unfold RowEndsUnbounded at hB
  push Not at hB
  obtain ⟨a,b,hab⟩ := hB
  choose U hU using hR
  let N := max a ((Finset.range (b+1)).sup U)
  refine ⟨N,fun j => ?_⟩
  by_cases hj : b<j
  · exact stableRowFrom_mono (le_max_left _ _) (hab j hj)
  · have hmem : j ∈ Finset.range (b+1) := Finset.mem_range.mpr (by omega)
    exact stableRowFrom_mono ((Finset.le_sup (f := U) hmem).trans (le_max_right _ _)) (hU j)

theorem diagonalRows_some_unbounded {A : Type u} (x : FreeArray 2 A)
    (hBad : ¬ HasNonconstantRay x.val diagonalUnit) :
    ∃ flip : Bool, RowEndsUnbounded (diagonalRows flip x.val) := by
  classical
  by_contra! hn
  obtain ⟨N0,h0⟩ := rows_uniform_end_of_bounded (diagonalRows false x.val)
    (diagonalRows_allEventuallyConstant false hBad) (hn false)
  obtain ⟨N1,h1⟩ := rows_uniform_end_of_bounded (diagonalRows true x.val)
    (diagonalRows_allEventuallyConstant true hBad) (hn true)
  let N := max N0 N1
  let a : Quadrant 2 := fun _ => N
  have he : forward a x.val = forward (a+diagonalUnit) x.val := by
    funext v
    let w := v+a
    have hww (i : Fin 2) : N≤w i := Nat.le_add_left _ _
    change x.val w = x.val (w+diagonalUnit)
    by_cases h : w 0 ≤ w 1
    · let b := w 1-w 0
      have hw : diagonalShear false (w 0,b)=w := by
        rw [diagonalShear_false_apply,Nat.add_sub_of_le h,diagonalPoint_eta]
      have hStep : diagonalShear false (w 0+1,b)=w+diagonalUnit := by
        rw [← hw,← diagonalShear_horizontal false,← map_add]
        rfl
      have hEq := h0 b (w 0) ((le_max_left _ _).trans (hww 0))
      unfold diagonalRows at hEq
      rwa [hw,hStep] at hEq
    · have h' : w 1≤w 0 := by omega
      let b := w 0-w 1
      have hw : diagonalShear true (w 1,b)=w := by
        rw [diagonalShear_true_apply,Nat.add_sub_of_le h',diagonalPoint_eta]
      have hStep : diagonalShear true (w 1+1,b)=w+diagonalUnit := by
        rw [← hw,← diagonalShear_horizontal true,← map_add]
        rfl
      have hEq := h1 b (w 1) ((le_max_right _ _).trans (hww 1))
      unfold diagonalRows at hEq
      rwa [hw,hStep] at hEq
  have hEq := congrFun (x.property he) (0 : Fin 2)
  change N = N+1 at hEq
  omega

end HypersmoothCounterexamples.Comparisons
