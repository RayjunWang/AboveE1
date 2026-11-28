import ComparisonProof.BenchFoundations

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- Each real carries both the row's tag and the current bit. -/
private def taggedRow (i : ℕ) (x : Cantor) (n : ℕ) : Cantor
  | 0 => x n
  | j + 1 => decide (i = j)

private theorem measurable_taggedRow (i : ℕ) : Measurable (taggedRow i) := by
  apply measurable_pi_lambda
  intro n
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact measurable_pi_apply n
  | succ j => exact measurable_const

private theorem taggedRow_eventual_iff (i j : ℕ) (x y : Cantor) :
    E1 (taggedRow i x) (taggedRow j y) ↔ i = j ∧ E0 x y := by
  constructor
  · rintro ⟨n, h⟩
    have hTag := congrFun (h n le_rfl) (i + 1)
    have hij : i = j := by
      change decide (i = i) = decide (j = i) at hTag
      simpa [eq_comm] using hTag
    exact ⟨hij, ⟨n, fun k hk => congrFun (h k hk) 0⟩⟩
  · rintro ⟨rfl, n, h⟩
    refine ⟨n, fun k hk => funext ?_⟩
    intro b
    cases b with
    | zero => exact h k hk
    | succ b => rfl

theorem bench_E3_borelReducible_friedmanStanleyJump :
    BorelReducible E3 (FriedmanStanleyJump E1) := by
  refine ⟨fun (x : ℕ → Cantor) i => taggedRow i (x i), ?_, ?_⟩
  · exact measurable_pi_lambda _ (fun i => (measurable_taggedRow i).comp (measurable_pi_apply i))
  · intro x y
    constructor
    · intro h
      exact ⟨fun i => ⟨i, (taggedRow_eventual_iff i i _ _).mpr ⟨rfl, h i⟩⟩,
        fun i => ⟨i, (taggedRow_eventual_iff i i _ _).mpr ⟨rfl, h i⟩⟩⟩
    · intro h i
      obtain ⟨j, hj⟩ := h.1 i
      obtain ⟨rfl, hxy⟩ := (taggedRow_eventual_iff i j _ _).mp hj
      exact hxy

theorem bench_E3_borelReducible_bernoulliJump (G : Type*) [AddMonoid G]
    [Countable G] [Infinite G] :
    BorelReducible E3 (BernoulliJump (G := G) E1) := by
  classical
  let e : G ≃ ℕ := Classical.choice (inferInstance : Nonempty (G ≃ ℕ))
  refine ⟨fun (x : ℕ → Cantor) g => taggedRow (e g) (x (e g)), ?_, ?_⟩
  · exact measurable_pi_lambda _ (fun g =>
      (measurable_taggedRow (e g)).comp (measurable_pi_apply (e g)))
  · intro x y
    constructor
    · intro h
      refine ⟨0, fun g => ?_⟩
      rw [add_zero]
      exact (taggedRow_eventual_iff (e g) (e g) _ _).mpr ⟨rfl, h (e g)⟩
    · rintro ⟨c, h⟩
      have hc : c = 0 := by
        have htag := (taggedRow_eventual_iff (e (0 + c)) (e 0) _ _).mp (h 0)
        exact (zero_add c).symm.trans (e.injective htag.1)
      intro i
      subst c
      obtain ⟨g, rfl⟩ := e.surjective i
      have hg := h g
      rw [add_zero] at hg
      exact ((taggedRow_eventual_iff (e g) (e g) _ _).mp hg).2

end HypersmoothCounterexamples.Comparisons
