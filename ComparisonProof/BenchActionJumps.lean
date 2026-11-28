import ComparisonProof.BenchE3
import ComparisonProof.BenchJumpLower
import ComparisonProof.BenchJumpQuotient
import ComparisonProof.BenchOneMap

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private def diagonal (k : ℕ) : ℕ →+ Quadrant (k + 1) where
  toFun n _ := n
  map_zero' := rfl
  map_add' _ _ := rfl

private def quotientCoordinates (k : ℕ) : Quadrant (k + 1) →+ (Fin k → ℤ) where
  toFun a i := (a i.castSucc : ℤ) - a (Fin.last k)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp only [Pi.add_apply, Nat.cast_add]; ring

private def sectionPadding {k : ℕ} (g : Fin k → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (-g i).toNat)

private def quotientSection {k : ℕ} (g : Fin k → ℤ) : Quadrant (k + 1) :=
  Fin.lastCases (sectionPadding g) (fun i => (g i + sectionPadding g).toNat)

private theorem quotientSection_rightInverse (k : ℕ) :
    Function.RightInverse quotientSection (quotientCoordinates k) := by
  intro g
  funext i
  have hp : (-g i).toNat ≤ sectionPadding g :=
    Finset.le_sup (f := fun i => (-g i).toNat) (Finset.mem_univ i)
  have hgi : 0 ≤ g i + sectionPadding g := by omega
  change (quotientSection g i.castSucc : ℤ) - quotientSection g (Fin.last k) = g i
  simp only [quotientSection, Fin.lastCases_castSucc, Fin.lastCases_last, Int.toNat_of_nonneg hgi]
  omega

private theorem quotientCoordinates_align {k : ℕ} (a b : Quadrant (k + 1))
    (h : quotientCoordinates k a = quotientCoordinates k b) :
    ∃ u v : ℕ, a + diagonal k u = b + diagonal k v := by
  refine ⟨b (Fin.last k), a (Fin.last k), ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change a (Fin.last k) + b (Fin.last k) = b (Fin.last k) + a (Fin.last k)
    exact add_comm _ _
  · have hJ := congrFun h j
    change (a j.castSucc : ℤ) - a (Fin.last k) = (b j.castSucc : ℤ) - b (Fin.last k) at hJ
    change a j.castSucc + b (Fin.last k) = b j.castSucc + a (Fin.last k)
    omega

private theorem diagonal_cofinal {k : ℕ} (a : Quadrant (k + 1)) :
    ∃ u : ℕ, a ≤ diagonal k u :=
  ⟨Finset.univ.sup a, fun i => Finset.le_sup (f := a) (Finset.mem_univ i)⟩

private theorem diagonal_future_borelReducible {k : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (k + 1)) X]
    (hT : ∀ a : Quadrant (k + 1), Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (SubactionFuture (X := X) (diagonal k)) E1 := by
  let f : X → X := fun x => diagonal k 1 +ᵥ x
  have hf : Measurable f := hT _
  have hi (n : ℕ) (x : X) : f^[n] x = diagonal k n +ᵥ x := by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Function.iterate_succ_apply', ihn]
      change diagonal k 1 +ᵥ (diagonal k n +ᵥ x) = diagonal k (n + 1) +ᵥ x
      rw [← add_vadd, ← map_add, add_comm 1 n]
  obtain ⟨c, hc, hv⟩ := bench_iteratedFuture_borelReducible_E1 f hf
  refine ⟨c, hc, fun x y => ?_⟩
  exact (show SubactionFuture (diagonal k) x y ↔ IteratedFuture f x y from by
    simp only [SubactionFuture, IteratedFuture, hi]).trans (hv x y)

/-- The subgroup of diagonal differences has quotient `ℤ^(d-1)`. -/
theorem bench_action_jump_upper {d : ℕ} (hd : 0 < d) {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X))
        (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelReducible (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) := by
  cases d with
  | zero => omega
  | succ k =>
    simpa only [Nat.succ_sub_one] using bench_quotient_jump_bounds hT
      (diagonal k) (quotientCoordinates k) quotientSection
      (quotientSection_rightInverse k) quotientCoordinates_align diagonal_cofinal
      (diagonal_future_borelReducible hT)

theorem bench_action_jump_strict {d : ℕ} (hd : 2 ≤ d) {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelStrict (ActionRel (d := d) (X := X))
        (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) := by
  obtain ⟨hBJ, hFS⟩ := bench_action_jump_upper (by omega : 0 < d) hT
  let i : Fin (d - 1) := ⟨0, by omega⟩
  letI : Infinite (Fin (d - 1) → ℤ) :=
    Infinite.of_injective (fun z : ℤ => fun _ => z) (fun _ _ h => congrFun h i)
  have hn := bench_e3_not_borelReducible_action hT
  exact ⟨⟨hBJ, fun h => hn ((bench_E3_borelReducible_bernoulliJump _).trans h)⟩,
    ⟨hFS, fun h => hn (bench_E3_borelReducible_friedmanStanleyJump.trans h)⟩⟩

end HypersmoothCounterexamples.Comparisons
