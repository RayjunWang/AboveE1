import ComparisonProof.BenchPeriodSaturation

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

universe u

def observationPrefix {d : ℕ} {X : Type u} (φ : ℕ → X → Quadrant d → Bool)
    (n : ℕ) (x : X) (u : Quadrant d) (i : Fin (n + 1)) : Bool := φ i.val x u

theorem measurable_observationPrefix {d : ℕ} {X : Type u} [MeasurableSpace X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i)) (n : ℕ) :
    Measurable (observationPrefix φ n) := by
  apply measurable_pi_lambda
  intro u
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply u).comp (hφ i.val)

theorem observationPrefix_covariant {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (φ : ℕ → X → Quadrant d → Bool)
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (n : ℕ) (a : Quadrant d) (x : X) :
    observationPrefix φ n (a +ᵥ x) = forward a (observationPrefix φ n x) := by
  funext u i
  exact congrFun (hCov i.val a x) u

theorem observationPrefix_periodGroup {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) (n : ℕ) (x : X) (v : Fin d → ℤ) :
    v ∈ periodGroup (observationPrefix φ n x) ↔ ∀ i ≤ n, v ∈ periodGroup (φ i x) := by
  constructor
  · rintro ⟨a, b, he, lag⟩ i hi
    let j : Fin (n+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    refine ⟨a,b,?_,lag⟩
    funext u
    exact congrFun (congrFun he u) j
  · intro h
    let p := periodPositivePart v
    let q := periodNegativePart v
    have hv : cropDifference p q = v := signedCrop_positive_negative v
    have existsCrop (i : Fin (n+1)) : ∃ m : ℕ, ∀ t ≥ m,
        forward (p + periodDiagonal d t) (φ i.val x) = forward (q + periodDiagonal d t) (φ i.val x) :=
      period_crop_eventually (hv.symm ▸ h i.val (Nat.le_of_lt_succ i.isLt))
    choose m hm using existsCrop
    let b := Finset.univ.sup m
    refine ⟨p + periodDiagonal d b, q + periodDiagonal d b, ?_, ?_⟩
    · funext u i
      exact congrFun (hm i b (Finset.le_sup (f := m) (Finset.mem_univ i))) u
    · rw [signedCrop_add, signedCrop_same, add_zero, hv]

theorem observationPrefix_periodGroup_antitone {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) (x : X) :
    Antitone (fun n => periodGroup (observationPrefix φ n x)) := by
  intro i j h v hv
  rw [observationPrefix_periodGroup] at hv ⊢
  exact fun t ht => hv t (ht.trans h)

noncomputable def observationRank {d : ℕ} {X : Type u} (φ : ℕ → X → Quadrant d → Bool)
    (n : ℕ) (x : X) : ℕ :=
  Module.finrank ℚ (periodRationalSpan (periodGroup (observationPrefix φ n x)))

theorem measurable_observationRank {d : ℕ} {X : Type u} [MeasurableSpace X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i)) (n : ℕ) :
    Measurable (observationRank φ n) := by
  letI : Countable (AddSubgroup (Fin d → ℤ)) := countable_periodSubgroups d
  apply measurable_to_countable'
  intro k
  rw [show observationRank φ n ⁻¹' {k} =
      ⋃ P : AddSubgroup (Fin d → ℤ), ⋃ (_ : Module.finrank ℚ (periodRationalSpan P) = k),
        {x | periodGroup (observationPrefix φ n x) = P} by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨P, h, hP⟩
      unfold observationRank
      rw [hP, h]]
  exact MeasurableSet.iUnion fun P => MeasurableSet.iUnion fun _ =>
    (measurableSet_periodGroup_eq P).preimage (measurable_observationPrefix φ hφ n)

def observationRankStratum {d : ℕ} {X : Type u} (φ : ℕ → X → Quadrant d → Bool)
    (N : ℕ) (P : AddSubgroup (Fin d → ℤ)) : Set X :=
  {x | periodGroup (observationPrefix φ N x) = P ∧
    (∀ n : ℕ, Module.finrank ℚ (periodRationalSpan P) ≤ observationRank φ n x) ∧
    ∀ n < N, Module.finrank ℚ (periodRationalSpan P) < observationRank φ n x}

theorem measurableSet_observationRankStratum {d : ℕ} {X : Type u} [MeasurableSpace X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i)) (N : ℕ)
    (P : AddSubgroup (Fin d → ℤ)) : MeasurableSet (observationRankStratum φ N P) := by
  rw [show observationRankStratum φ N P =
    {x | periodGroup (observationPrefix φ N x) = P} ∩
      ((⋂ n : ℕ, {x | Module.finrank ℚ (periodRationalSpan P) ≤ observationRank φ n x}) ∩
       ⋂ n : Fin N, {x | Module.finrank ℚ (periodRationalSpan P) < observationRank φ n.val x}) by
    ext x
    simp only [observationRankStratum, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h n => h n.val n.isLt, fun h n hn => h ⟨n, hn⟩⟩]
  exact ((measurableSet_periodGroup_eq P).preimage (measurable_observationPrefix φ hφ N)).inter
    ((MeasurableSet.iInter fun n => measurableSet_le measurable_const (measurable_observationRank φ hφ n)).inter
      (MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_observationRank φ hφ n.val)))

theorem exists_mem_observationRankStratum {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) (x : X) :
    ∃ N P, x ∈ observationRankStratum φ N P := by
  classical
  have h : ∃ r : ℕ, ∃ i, observationRank φ i x = r := ⟨_, 0, rfl⟩
  let r := Nat.find h
  have hasRank : ∃ i, observationRank φ i x = r := Nat.find_spec h
  let N := Nat.find hasRank
  let P := periodGroup (observationPrefix φ N x)
  have hRank : Module.finrank ℚ (periodRationalSpan P) = r := Nat.find_spec hasRank
  have hLower (n : ℕ) : r ≤ observationRank φ n x := Nat.find_min' h ⟨n, rfl⟩
  refine ⟨N, P, rfl, ?_, ?_⟩
  · intro n
    rw [hRank]
    exact hLower n
  · intro n hn
    rw [hRank]
    exact lt_of_le_of_ne (hLower n) (fun he =>
      (not_le_of_gt hn) (Nat.find_min' hasRank he.symm))

theorem observationRankStratum_invariant {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (φ : ℕ → X → Quadrant d → Bool)
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (N : ℕ) (P : AddSubgroup (Fin d → ℤ)) (x y : X) (hRel : ActionRel (d := d) x y) :
    x ∈ observationRankStratum φ N P ↔ y ∈ observationRankStratum φ N P := by
  obtain ⟨a,b,h⟩ := hRel
  have hf (n : ℕ) : CommonFuture (observationPrefix φ n x) (observationPrefix φ n y) :=
    ⟨a,b,by rw [← observationPrefix_covariant φ hCov, ← observationPrefix_covariant φ hCov, h]⟩
  have hP (n : ℕ) : periodGroup (observationPrefix φ n x) = periodGroup (observationPrefix φ n y) :=
    periodGroup_eq_of_commonFuture (hf n)
  have hr (n : ℕ) : observationRank φ n x = observationRank φ n y := by
    unfold observationRank
    rw [hP]
  simp only [observationRankStratum, Set.mem_setOf_eq, hP, hr]

theorem observationRankStratum_span_stable {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) {N : ℕ} {P : AddSubgroup (Fin d → ℤ)}
    {x : X} (hx : x ∈ observationRankStratum φ N P) {n : ℕ} (hN : N ≤ n) :
    periodRationalSpan (periodGroup (observationPrefix φ n x)) = periodRationalSpan P := by
  have hle : periodRationalSpan (periodGroup (observationPrefix φ n x)) ≤
    periodRationalSpan (periodGroup (observationPrefix φ N x)) :=
    periodRationalSpan_monotone (observationPrefix_periodGroup_antitone φ x hN)
  rw [show periodGroup (observationPrefix φ N x) = P from hx.1] at hle
  refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
  exact hx.2.1 n

def periodRationalSaturation {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : AddSubgroup (Fin d → ℤ) where
  carrier := {v | rationalSite v ∈ periodRationalSpan P}
  zero_mem' := by simpa [rationalSite] using (periodRationalSpan P).zero_mem
  add_mem' := by
    intro a b ha hb
    have eq : rationalSite (a+b) = rationalSite a + rationalSite b := by funext i; exact Int.cast_add _ _
    change rationalSite (a+b) ∈ periodRationalSpan P
    rw [eq]
    exact (periodRationalSpan P).add_mem ha hb
  neg_mem' := by
    intro a ha
    have eq : rationalSite (-a) = -rationalSite a := by funext i; exact Int.cast_neg _
    change rationalSite (-a) ∈ periodRationalSpan P
    rw [eq]
    exact (periodRationalSpan P).neg_mem ha

theorem observationRankStratum_torsion {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) {N : ℕ} {P : AddSubgroup (Fin d → ℤ)}
    {x : X} (hx : x ∈ observationRankStratum φ N P) {v : Fin d → ℤ}
    (hv : v ∈ periodRationalSaturation P) (i : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ periodGroup (φ i x) := by
  have hS := observationRankStratum_span_stable φ hx (le_max_left N i)
  have h : rationalSite v ∈ periodRationalSpan (periodGroup (observationPrefix φ (max N i) x)) := by
    rw [hS]
    exact hv
  obtain ⟨k, hk, hkv⟩ := (periodRationalSpan_mem_iff _).mp h
  exact ⟨k, hk, (observationPrefix_periodGroup φ _ x _).mp hkv i (le_max_right _ _)⟩

end HypersmoothCounterexamples.Comparisons
