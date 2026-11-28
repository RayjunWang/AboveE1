import ComparisonProof.BenchFoundations
import ComparisonProof.BenchObservationStrata

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

universe u v

/-- Countably many invariant Borel pieces can use their own classifiers. -/
theorem bench_hypersmooth_of_countable_invariant_cover {X : Type u} [MeasurableSpace X]
    {J : Type v} [Countable J] [Nonempty J]
    (E : X → X → Prop) (S : J → Set X) (hS : ∀ j, MeasurableSet (S j))
    (hCover : ∀ x, ∃ j, x ∈ S j)
    (hInv : ∀ x y, E x y → ∀ j, x ∈ S j ↔ y ∈ S j)
    (hSmooth : ∀ j, Hypersmooth (fun x y : S j => E x.val y.val)) :
    Hypersmooth E := by
  classical
  apply bench_hypersmooth_iff_borelReducible_E1.mpr
  obtain ⟨j, hj⟩ := exists_surjective_nat J
  have hC (x : X) : ∃ n, x ∈ S (j n) := by
    obtain ⟨a, ha⟩ := hCover x
    obtain ⟨n, rfl⟩ := hj a
    exact ⟨n, ha⟩
  let chosen (x : X) := Nat.find (hC x)
  choose f hf hFr using fun n => bench_hypersmooth_iff_borelReducible_E1.mp (hSmooth (j n))
  obtain ⟨code,hcode,hcodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let labeled (n : ℕ) (x : S (j n)) (k : ℕ) := code (n, f n x k)
  have labelMeas (n : ℕ) : Measurable (labeled n) := by
    apply measurable_pi_lambda
    intro k
    exact hcode.comp (measurable_const.prodMk ((measurable_pi_apply k).comp (hf n)))
  let sample (n : ℕ) (x : X) : ℕ → Cantor :=
    if h : x ∈ S (j n) then labeled n ⟨x,h⟩ else fun _ _ => false
  have sampleMeas (n : ℕ) : Measurable (sample n) :=
    Measurable.dite (labelMeas n) measurable_const (hS (j n))
  let result (x : X) := sample (chosen x) x
  refine ⟨result, Measurable.find sampleMeas (fun n => hS (j n)) hC, ?_⟩
  intro x y
  have hx : x ∈ S (j (chosen x)) := Nat.find_spec (hC x)
  have hy : y ∈ S (j (chosen y)) := Nat.find_spec (hC y)
  have form (z : X) (k : ℕ) : result z k = code (chosen z, f (chosen z) ⟨z, Nat.find_spec (hC z)⟩ k) := by
    unfold result sample
    rw [dif_pos (Nat.find_spec (hC z))]
  have same (he : E x y) : chosen x = chosen y := by
    exact le_antisymm (Nat.find_min' _ ((hInv x y he _).mpr hy))
      (Nat.find_min' _ ((hInv x y he _).mp hx))
  have hSame (eq : chosen x = chosen y) :
      E x y ↔ E1 (result x) (result y) := by
    let n := chosen x
    have hy' : y ∈ S (j n) := by
      rw [show n = chosen y from eq]
      exact hy
    have equal₀ (k : ℕ) :
        result x k = result y k ↔ f n ⟨x,hx⟩ k = f n ⟨y,hy'⟩ k := by
      rw [form, form]
      have tagEq (l m : ℕ) (e : l = m) (hl : y ∈ S (j l)) (hm : y ∈ S (j m)) :
          code (l, f l ⟨y,hl⟩ k) = code (m, f m ⟨y,hm⟩ k) := by
        subst m
        rfl
      have right := tagEq (chosen y) n eq.symm (Nat.find_spec (hC y)) hy'
      rw [right]
      constructor
      · intro h
        exact congrArg Prod.snd (hcodeInj h)
      · intro h
        exact congrArg (fun c => code (n,c)) h
    refine (hFr n ⟨x,hx⟩ ⟨y,hy'⟩).trans ?_
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q,fun k hk => (equal₀ k).mpr (hq k hk)⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,fun k hk => (equal₀ k).mp (hq k hk)⟩
  constructor
  · intro he
    exact (hSame (same he)).mp he
  · rintro ⟨n,hn⟩
    have h := hn n le_rfl
    rw [form, form] at h
    have e := congrArg Prod.fst (hcodeInj h)
    exact (hSame e).mpr ⟨n,hn⟩

theorem hypersmooth_of_observationRankStrata {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i))
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (h : ∀ N P, Hypersmooth (fun x y : observationRankStratum φ N P => ActionRel (d := d) x.val y.val)) :
    Hypersmooth (ActionRel (d := d) (X := X)) := by
  letI : Countable (AddSubgroup (Fin d → ℤ)) := countable_periodSubgroups d
  letI : Nonempty (AddSubgroup (Fin d → ℤ)) := ⟨⊥⟩
  let S (a : ℕ × AddSubgroup (Fin d → ℤ)) := observationRankStratum φ a.1 a.2
  apply bench_hypersmooth_of_countable_invariant_cover (ActionRel (d := d)) S
  · intro a
    exact measurableSet_observationRankStratum φ hφ a.1 a.2
  · intro x
    obtain ⟨N,P,hx⟩ := exists_mem_observationRankStratum φ x
    exact ⟨(N,P),hx⟩
  · intro x y he a
    exact observationRankStratum_invariant φ hCov a.1 a.2 x y he
  · intro a
    exact h a.1 a.2

end HypersmoothCounterexamples.Comparisons
