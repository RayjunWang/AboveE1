import ComparisonProof.BenchRowFusion

set_option autoImplicit false

open Set Function Topology TopologicalSpace

namespace HypersmoothCounterexamples.Comparisons

/-- A complete separable additive group continuously embedded into a product
of reals has Borel row witnesses given by the unique difference. -/
theorem bench_E1_not_borelReducible_cosets
    {H : Type*} [TopologicalSpace H] [PolishSpace H] [AddGroup H]
    [IsTopologicalAddGroup H] [MeasurableSpace H] [BorelSpace H]
    (ι : H →+ (ℕ → ℝ)) (hι : Continuous ι) (hi : Injective ι)
    {E : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (hE : ∀ x y, E x y ↔ ∃ a : H, ι a + x = y) :
    ¬ BorelReducible E1 E := by
  classical
  rintro ⟨f, hf, hred⟩
  letI : AddAction H (ℕ → ℝ) :=
    { vadd := fun g x => ι g + x
      zero_vadd := fun x => by change ι 0 + x = x; simp
      add_vadd := fun g h x => by
        change ι (g + h) + x = ι g + (ι h + x)
        rw [map_add, add_assoc] }
  letI : ContinuousVAdd H (ℕ → ℝ) :=
    ⟨((hι.comp continuous_fst).add continuous_snd :
      Continuous (fun p : H × (ℕ → ℝ) => ι p.1 + p.2))⟩
  let repl (n : ℕ) (x : ℕ → Cantor) := Function.update x n (fun _ => false)
  have related (n : ℕ) (x : ℕ → Cantor) : E1 (repl n x) x :=
    ⟨n+1, fun k hk => Function.update_of_ne (by omega) _ _⟩
  have name (n : ℕ) (x : ℕ → Cantor) : ∃ a : H, ι a + f (repl n x) = f x :=
    (hE _ _).mp ((hred _ _).mp (related n x))
  choose w hw using name
  have hwM (n : ℕ) : Measurable (w n) := by
    apply (hι.measurable.measurableEmbedding hi).measurable_comp_iff.mp
    have hw' : ι ∘ w n = fun x => f x - f (repl n x) := by
      funext x
      exact eq_sub_of_add_eq (hw n x)
    rw [hw']
    have hr : Measurable (repl n) := (continuous_id.update n continuous_const).measurable
    exact hf.sub (hf.comp hr)
  exact bench_E1_not_addOrbit_of_rowWitnesses f hf w hwM hw
    (fun x y h => (hred x y).mpr ((hE (f x) (f y)).mpr h))

end HypersmoothCounterexamples.Comparisons
