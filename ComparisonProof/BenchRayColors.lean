import ComparisonProof.BenchPeriodDepth

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace HypersmoothCounterexamples.Comparisons

universe u

def NonconstantTail {A : Type u} (x : ℕ → A) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ x k ≠ x n

theorem nonconstantTail_shift {A : Type u} (x : ℕ → A) (t : ℕ) :
    NonconstantTail (fun n => x (n+t)) ↔ NonconstantTail x := by
  constructor
  · intro h n
    by_cases he : x (n+t) = x n
    · obtain ⟨k,hk,hne⟩ := h n
      exact ⟨k+t, by omega, fun e => hne (e.trans he.symm)⟩
    · exact ⟨n+t, by omega, he⟩
  · intro h n
    obtain ⟨k,hk,hne⟩ := h (n+t)
    exact ⟨k-t, by omega, by simpa only [Nat.sub_add_cancel (by omega : t ≤ k)] using hne⟩

theorem measurableSet_nonconstantTail {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : ℕ → A | NonconstantTail x} := by
  change MeasurableSet {x : ℕ → A | ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ x k ≠ x n}
  simp only [Set.setOf_forall, Set.setOf_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter ((measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply n)).compl)

abbrev NonconstantTailSeq (A : Type u) := {x : ℕ → A // NonconstantTail x}

/-- The current letter and parity of its remaining run separate exact unilateral shifts. -/
theorem exists_nonconstantTail_palette (A : Type u) [MeasurableSpace A] [MeasurableEq A] :
    ∃ color : NonconstantTailSeq A → A × Fin 2, Measurable color ∧
      ∀ x y : NonconstantTailSeq A, (∀ k, y.val k = x.val (k+1)) → color x ≠ color y := by
  classical
  have hasExit (x : NonconstantTailSeq A) : ∃ k, x.val k ≠ x.val 0 := by
    obtain ⟨k,_,hk⟩ := x.property 0
    exact ⟨k,hk⟩
  let length (x : NonconstantTailSeq A) := Nat.find (hasExit x)
  have hApply (j : ℕ) : Measurable (fun x : NonconstantTailSeq A => x.val j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  have lengthMeas : Measurable length :=
    measurable_find hasExit (fun k => (measurableSet_eq_fun (hApply k) (hApply 0)).compl)
  let parity (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun x => (x.val 0, parity (length x)),
    ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
      ((measurable_of_countable parity).comp lengthMeas), ?_⟩
  intro x y h e
  have hFirst : x.val 0 = y.val 0 := congrArg Prod.fst e
  have h0 : length x ≠ 0 := fun h => by
    have hs : x.val (length x) ≠ x.val 0 := Nat.find_spec (hasExit x)
    rw [h] at hs
    exact hs rfl
  have hu : length y + 1 = length x := by
    have h1 : length x ≤ length y + 1 := Nat.find_min' (hasExit x) (by
      have hs : y.val (length y) ≠ y.val 0 := Nat.find_spec (hasExit y)
      rwa [h (length y), ← hFirst] at hs)
    have h2 : length y ≤ length x - 1 := Nat.find_min' (hasExit y) (by
      have hs : x.val (length x) ≠ x.val 0 := Nat.find_spec (hasExit x)
      rw [h, ← hFirst, show length x - 1 + 1 = length x by omega]
      exact hs)
    omega
  have hp : length x % 2 = length y % 2 := congrArg (fun p => p.2.val) e
  omega

def alongRay {d : ℕ} {A : Type u} (x : Quadrant d → A) (p u : Quadrant d) (n : ℕ) : A :=
  x (u + n • p)

theorem measurable_alongRay {d : ℕ} {A : Type u} [MeasurableSpace A] (p u : Quadrant d) :
    Measurable (fun x : Quadrant d → A => alongRay x p u) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def HasNonconstantRay {d : ℕ} {A : Type u} (x : Quadrant d → A) (p : Quadrant d) : Prop :=
  ∃ u : Quadrant d, NonconstantTail (alongRay x p u)

theorem measurableSet_hasNonconstantRay {d : ℕ} {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (p : Quadrant d) : MeasurableSet {x : Quadrant d → A | HasNonconstantRay x p} := by
  simp only [HasNonconstantRay, Set.setOf_exists]
  exact MeasurableSet.iUnion fun u =>
    measurableSet_nonconstantTail.preimage (measurable_alongRay p u)

theorem alongRay_forward {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (a p u : Quadrant d) (n : ℕ) :
    alongRay (forward a x) p u n = alongRay x p (u+a) n := by
  unfold alongRay forward
  congr 1
  abel

theorem alongRay_step {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (p u : Quadrant d) (n : ℕ) :
    alongRay (forward p x) p u n = alongRay x p u (n+1) := by
  unfold alongRay forward
  rw [succ_nsmul, add_assoc]

theorem hasNonconstantRay_crop {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (p a : Quadrant d) (hp : ∀ i, 0 < p i) :
    HasNonconstantRay (forward a x) p ↔ HasNonconstantRay x p := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u+a, ?_⟩
    simpa only [show alongRay (forward a x) p u = alongRay x p (u+a) from
      funext (alongRay_forward x a p u)] using hu
  · rintro ⟨u,hu⟩
    obtain ⟨N,hN⟩ := exists_diagonal_bound a
    let v := (u + N • p) - a
    have ha : a ≤ u + N • p := fun i => by
      change a i ≤ u i + N * p i
      exact (hN i).trans ((Nat.le_mul_of_pos_right _ (hp i)).trans (Nat.le_add_left _ _))
    have hVa : v+a = u + N • p := by rw [add_comm]; exact quadrant_add_sub_of_le ha
    refine ⟨v, ?_⟩
    have hFun : alongRay (forward a x) p v = fun n => alongRay x p u (n+N) := by
      funext n
      rw [alongRay_forward, hVa]
      unfold alongRay
      rw [add_nsmul]
      congr 1
      abel
    rw [hFun]
    exact (nonconstantTail_shift _ _).mpr hu

abbrev NonconstantRayArray {d : ℕ} (A : Type u) (p : Quadrant d) :=
  {x : Quadrant d → A // HasNonconstantRay x p}

theorem exists_nonconstantRay_palette {d : ℕ} (A : Type u) [MeasurableSpace A] [MeasurableEq A]
    (p : Quadrant d) :
    ∃ color : NonconstantRayArray A p → A × Fin 2, Measurable color ∧
      ∀ x y : NonconstantRayArray A p, y.val = forward p x.val → color x ≠ color y := by
  classical
  obtain ⟨seqColor, hM, hProper⟩ := exists_nonconstantTail_palette A
  obtain ⟨site,hs⟩ := exists_surjective_nat (Quadrant d)
  let good (n : ℕ) (x : NonconstantRayArray A p) := NonconstantTail (alongRay x.val p (site n))
  have all (x : NonconstantRayArray A p) : ∃ n, good n x := by
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨n,rfl⟩ := hs u
    exact ⟨n,hu⟩
  let index (x : NonconstantRayArray A p) := Nat.find (all x)
  let name (x : NonconstantRayArray A p) : NonconstantTailSeq A :=
    ⟨alongRay x.val p (site (index x)), Nat.find_spec (all x)⟩
  have hn : Measurable name := by
    apply Measurable.subtype_mk
    exact Measurable.find
      (f := fun n x => alongRay x.val p (site n)) (p := good)
      (fun n => (measurable_alongRay p (site n)).comp measurable_subtype_coe)
      (fun n => measurableSet_nonconstantTail.preimage
        ((measurable_alongRay p (site n)).comp measurable_subtype_coe)) all
  refine ⟨seqColor ∘ name, hM.comp hn, ?_⟩
  intro x y he
  have hG (n : ℕ) : good n y ↔ good n x := by
    change NonconstantTail (alongRay y.val p (site n)) ↔ NonconstantTail (alongRay x.val p (site n))
    rw [he, show alongRay (forward p x.val) p (site n) =
      (fun k => alongRay x.val p (site n) (k+1)) from funext (alongRay_step x.val p (site n))]
    exact nonconstantTail_shift _ _
  have idx : index x = index y := le_antisymm
    (Nat.find_min' (all x) ((hG _).mp (Nat.find_spec (all y))))
    (Nat.find_min' (all y) ((hG _).mpr (Nat.find_spec (all x))))
  apply hProper
  intro k
  change alongRay y.val p (site (index y)) k = alongRay x.val p (site (index x)) (k+1)
  rw [← idx, he, alongRay_step]

end HypersmoothCounterexamples.Comparisons
