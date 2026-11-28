import ComparisonProof.TaggedTester
import ComparisonProof.SlidesCropMeasurable

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem taggedCommonFuture_sameTags {k : ℕ} (x y : TesterSpace k) (r : TesterTags)
    (h : TesterRel k x y) : TaggedTesterRel k (x, r) (y, r) := by
  obtain ⟨a, b, gr, he⟩ := h
  refine ⟨a, b, gr, he, ?_⟩
  intro v
  funext j
  have e : (slideName x (v + a)).2 = (slideName y (v + b)).2 := by
    rw [slideName_observation_add, slideName_observation_add, he]
  exact congrArg r (congrFun e j)

noncomputable def taggedPackedOutput {k D : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (side : Bool)
    (combine : (Fin k → Cantor) → Cantor) (f : (Quadrant (k + 1) → Cantor) → Quadrant D → ℕ)
    (p : Increasing × TesterTags) : Quadrant D → ℕ :=
  f (taggedTesterEncoding combine (readPackedTester hk marked side p.1, p.2))

theorem taggedPackedOutput_measurable {k D : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (side : Bool)
    {combine : (Fin k → Cantor) → Cantor} (hc : Continuous combine)
    {f : (Quadrant (k + 1) → Cantor) → Quadrant D → ℕ} (hf : Measurable f) :
    Measurable (taggedPackedOutput hk marked side combine f) :=
  hf.comp ((taggedTesterEncoding_measurable hc).comp
    (((measurable_readPackedTester hk marked side).comp measurable_fst).prodMk measurable_snd))

theorem exists_taggedPackedCropWitness {k D : ℕ} (hk : 0 < k) (j : Fin k)
    {combine : (Fin k → Cantor) → Cantor} (hc : Continuous combine) (hi : Function.Injective combine)
    {f : (Quadrant (k + 1) → Cantor) → Quadrant D → ℕ} (hf : Measurable f)
    (hom : ∀ x y, ShiftRel (k + 1) Cantor x y → ShiftRel D ℕ (f x) (f y)) :
    ∃ (e : ℕ → Quadrant D × Quadrant D) (w : Increasing × TesterTags → ℕ), Measurable w ∧
      ∀ p, forward (e (w p)).1 (taggedPackedOutput hk (.some j) false combine f p) =
        forward (e (w p)).2 (taggedPackedOutput hk (.some j) true combine f p) := by
  let code (n : ℕ) : Cantor := fun i => decide (n = i)
  have inj : Function.Injective code := by
    intro n m h
    simpa [code, eq_comm] using congrFun h n
  apply borel_choose_cropWitness _ _ (taggedPackedOutput_measurable hk _ _ hc hf)
    (taggedPackedOutput_measurable hk _ _ hc hf) code (measurable_of_countable _) inj
  intro p
  apply hom
  exact (taggedTesterEncoding_iff hi _ _).mp (taggedCommonFuture_sameTags _ _ p.2
    (positiveSlide_testerRel (readPackedTester_slide hk j p.1)))

end HypersmoothCounterexamples.Comparisons
