import ComparisonProof.BenchE3

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private abbrev Prefix := Σ n : ℕ, Fin n → Bool

private def withPrefix (p : Prefix) (x : Cantor) (i : ℕ) : Bool :=
  if h : i < p.1 then p.2 ⟨i, h⟩ else x i

private theorem withPrefix_measurable (p : Prefix) : Measurable (withPrefix p) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h : i < p.1
  · simpa only [withPrefix, dif_pos h] using
      (measurable_const : Measurable (fun _ : Cantor => p.2 ⟨i,h⟩))
  · simpa only [withPrefix, dif_neg h] using (measurable_pi_apply i : Measurable (fun x : Cantor => x i))

private theorem withPrefix_eventual (p : Prefix) (x : Cantor) : E0 (withPrefix p x) x :=
  ⟨p.1, fun _ hi => dif_neg (not_lt_of_ge hi)⟩

private theorem exists_withPrefix_of_eventual {x y : Cantor} (h : E0 x y) :
    ∃ p : Prefix, withPrefix p y = x := by
  obtain ⟨n, hn⟩ := h
  let p : Prefix := ⟨n, fun i => x i.val⟩
  refine ⟨p, funext (fun i => ?_)⟩
  by_cases hi : i < n
  · exact dif_pos hi
  · simpa only [withPrefix, p, dif_neg hi] using (hn i (le_of_not_gt hi)).symm

theorem bench_E3_to_equalCountableSets : BorelReducible E3 EqualCountableSets := by
  obtain ⟨code, hCode, hInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  obtain ⟨enum, hEnum⟩ := exists_surjective_nat (ℕ × Prefix)
  let f (x : ℕ → Cantor) (n : ℕ) := code ((enum n).1, withPrefix (enum n).2 (x (enum n).1))
  have heq : Equivalence E0 := bench_eventualEq_equivalence
  have subset {x y : ℕ → Cantor} (h : E3 x y) : range (f x) ⊆ range (f y) := by
    rintro _ ⟨i, rfl⟩
    have hh : E0 (withPrefix (enum i).2 (x (enum i).1)) (y (enum i).1) :=
      heq.trans (withPrefix_eventual _ _) (h _)
    obtain ⟨p, hp⟩ := exists_withPrefix_of_eventual hh
    obtain ⟨n, hn⟩ := hEnum ((enum i).1,p)
    exact ⟨n, by simp only [f, hn, hp]⟩
  refine ⟨f, measurable_pi_lambda _ (fun n => hCode.comp (measurable_const.prodMk
    ((withPrefix_measurable (enum n).2).comp (measurable_pi_apply (enum n).1)))), ?_⟩
  intro x y
  constructor
  · intro h
    exact (subset h).antisymm (subset (fun i => heq.symm (h i)))
  · intro h i
    let p : Prefix := ⟨0, fun j => Fin.elim0 j⟩
    obtain ⟨n, hn⟩ := hEnum (i,p)
    have hMem : f x n ∈ range (f y) := by rw [← h]; exact ⟨n,rfl⟩
    obtain ⟨m, hm⟩ := hMem
    have hname := hInj hm
    change ((enum m).1, withPrefix (enum m).2 (y (enum m).1)) =
      ((enum n).1, withPrefix (enum n).2 (x (enum n).1)) at hname
    rw [hn] at hname
    have hi : (enum m).1 = i := congrArg Prod.fst hname
    have hrow : withPrefix (enum m).2 (y i) = x i := by
      have hr := congrArg Prod.snd hname
      simpa only [hi, withPrefix, p, Nat.not_lt_zero, dite_false] using hr
    rw [← hrow]
    exact withPrefix_eventual _ _

theorem bench_summableSymmetricDifference_to_ModLp :
    BorelReducible SummableSymmetricDifference (ModLp 1) := by
  let f (x : Cantor) (n : ℕ) :=
    if x n then 1 / ((n : ℝ) + 1) else 0
  refine ⟨f, measurable_pi_lambda _ (fun n =>
    (measurable_of_finite (fun b : Bool => if b then 1 / ((n : ℝ) + 1) else 0)).comp
      (measurable_pi_apply n)), ?_⟩
  intro x y
  have heq (n : ℕ) : |f x n - f y n| ^ (1 : ℝ) =
      if x n = y n then 0 else 1 / ((n : ℝ) + 1) := by
    cases hx : x n <;> cases hy : y n <;> simp [f, hx, hy] <;> positivity
  simp only [SummableSymmetricDifference, ModLp, heq]

end HypersmoothCounterexamples.Comparisons
