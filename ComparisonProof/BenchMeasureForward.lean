import ComparisonProof.BenchMeasureAccuracy

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchMeasureForwardRows := ℕ → Cantor
private abbrev BenchMeasureForwardProba := ProbabilityMeasure Cantor

private noncomputable def budget (n : ℕ) : ℝ := ((1 : ℝ) / 2)^n
private theorem budget_pos (n : ℕ) : 0 < budget n := by unfold budget; positivity
private theorem budget_tendsto : Tendsto budget atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private structure MeasureStage (S : Set BenchMeasureForwardRows) (f : BenchMeasureForwardRows → BenchMeasureForwardProba) (x₀ : BenchMeasureForwardRows) (n : ℕ) where
  x : BenchMeasureForwardRows
  x_mem : x ∈ S
  related : E1 x₀ x
  U : Set BenchMeasureForwardRows
  U_open : IsOpen U
  x_mem_U : x ∈ U
  b : ℝ
  b_pos : 0 < b
  b_small : b ≤ budget n
  b_good : ∀ A : Set Cantor, MeasurableSet A → (f x).toMeasure.real A ≤ b →
      (f x₀).toMeasure.real A ≤ budget n

/-- Total-variation control after each row change can protect absolute
continuity in both directions at the limiting probability measure. -/
theorem bench_E1_not_borelReducible_equivalentCantorMeasures :
    ¬ BorelReducible E1 EquivalentCantorMeasures := by
  classical
  rintro ⟨f,hf,hred⟩
  letI : Countable (Clopens Cantor) := bench_cantor_clopens_countable
  let vals (x : BenchMeasureForwardRows) (C : Clopens Cantor) : ℝ := (f x).toMeasure.real C
  have hVals : Measurable vals := measurable_pi_lambda _ fun C =>
    ((Measure.measurable_coe C.isClopen.isOpen.measurableSet).comp
      (measurable_subtype_coe.comp hf)).ennreal_toReal
  obtain ⟨D,hDG,hDd,hDvals⟩ := bench_measurable_continuousOn_denseGdelta vals hVals
  obtain ⟨U,hUo,hUd,hUc,hIn⟩ := mem_residual_iff.mp (residual_of_dense_Gδ hDG hDd)
  letI : Countable U := hUc.to_subtype
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (Option U)
  let Ustep (n : ℕ) : Set BenchMeasureForwardRows := (enum n).elim univ Subtype.val
  have hUstep (n : ℕ) : IsOpen (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep,he]
    | some u => simpa [Ustep,he] using hUo u u.property
  have hUstepDense (n : ℕ) : Dense (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep,he]
    | some u => simpa [Ustep,he] using hUd u u.property
  have hD (x : BenchMeasureForwardRows) (hx : ∀ n, x ∈ Ustep n) : x ∈ D := by
    apply hIn
    intro u hu
    obtain ⟨n,hn⟩ := hEnum (some ⟨u,hu⟩)
    simpa [Ustep,hn] using hx n
  let Good (x : BenchMeasureForwardRows) : Prop := ∀ n k : ℕ, ∃ W : Set Cantor, IsOpen W ∧ x n ∈ W ∧
    ∀ᶠ r in residual Cantor, r ∈ W →
      TVClose (budget k) (f x) (f (Function.update x n r))
  have hGood : setOf Good ∈ residual BenchMeasureForwardRows := by
    apply eventually_countable_forall.mpr
    intro n
    apply eventually_countable_forall.mpr
    intro k
    let P : Set (BenchMeasureForwardRows × Cantor) :=
      {p | TVClose (budget k) (f p.1) (f (Function.update p.1 n p.2))}
    have hP : MeasurableSet P := tvClose_measurable (hf.comp measurable_fst)
      (hf.comp (continuous_update n).measurable) _
    apply bench_localizeRowCover P hP n
    intro x
    let g (r : Cantor) := f (Function.update x n r)
    have hg : Measurable g := hf.comp (continuous_const.update n continuous_id).measurable
    have hAbs (r : Cantor) : (g r).toMeasure ≪ (f x).toMeasure := by
      have h : E1 (Function.update x n r) x :=
        ⟨n+1, fun i hi => Function.update_of_ne (by omega) _ _⟩
      exact ((hred _ _).mp h).1
    obtain ⟨V,hVm,hVC,hVP⟩ := tvClose_countable_cover g hg (f x) hAbs (budget_pos k)
    refine ⟨V,hVm,hVC,fun i r t hr ht => ?_⟩
    change TVClose (budget k) (g r) (f (Function.update (Function.update x n r) n t))
    rw [Function.update_idem]
    exact (show TVClose (budget k) (g r) (g t) from hVP i r t hr ht)
  let Needed : Set BenchMeasureForwardRows := {x | Good x ∧ ∀ n, x ∈ Ustep n}
  have hNeeded : Needed ∈ residual BenchMeasureForwardRows := (Filter.Eventually.and hGood
    (eventually_countable_forall.mpr (fun n => residual_of_dense_open (hUstep n) (hUstepDense n))))
  obtain ⟨S,hS,hSN,hSRows⟩ := bench_residual_rowClosed hNeeded
  obtain ⟨x₀,hx₀⟩ := (dense_of_mem_residual hS).nonempty
  let first : MeasureStage S f x₀ 0 :=
    ⟨x₀,hx₀,bench_eventualEq_equivalence.refl _,univ,isOpen_univ,trivial,
      budget 0,budget_pos 0,le_rfl,fun _ _ h => h⟩
  let Spec (n : ℕ) (a : MeasureStage S f x₀ n) (b : MeasureStage S f x₀ (n+1)) :=
    (∀ i, i ≠ n → b.x i = a.x i) ∧ b.x n ≠ a.x n ∧
      closure b.U ⊆ a.U ∩ Ustep n ∧ b.b ≤ a.b/2 ∧ TVClose (a.b/2) (f a.x) (f b.x)
  have next (n : ℕ) (a : MeasureStage S f x₀ n) : ∃ b, Spec n a b := by
    obtain ⟨k,hk⟩ := ((tendsto_order.mp budget_tendsto).2 (a.b/2) (half_pos a.b_pos)).exists
    obtain ⟨W,hWo,hWm,hW⟩ := (hSN a.x_mem).1 n k
    let Q := a.U ∩ Ustep n
    have hQo : IsOpen Q := a.U_open.inter (hUstep n)
    have haQ : a.x ∈ Q := ⟨a.x_mem_U,(hSN a.x_mem).2 n⟩
    let update (r : Cantor) := Function.update a.x n r
    have hu : Continuous update := continuous_const.update n continuous_id
    let V : Set Cantor := (update ⁻¹' Q) ∩ W
    have hV : IsOpen V := (hQo.preimage hu).inter hWo
    have hv : a.x n ∈ V := ⟨by simpa only [update, mem_preimage, Function.update_eq_self]
      using haQ, hWm⟩
    obtain ⟨r,hrV,hrne,hrS,hrF⟩ := (dense_of_mem_residual
      ((bench_residual_otherRow (a.x n)).and ((hSRows a.x a.x_mem n).and hW))).inter_open_nonempty
        V hV ⟨_,hv⟩
    obtain ⟨B,hB,hrB,hsub⟩ := normal_exists_closure_subset isClosed_singleton hQo
      (singleton_subset_iff.mpr (show update r ∈ Q from hrV.1))
    have hE : E1 x₀ (update r) := bench_eventualEq_equivalence.trans a.related
      ⟨n+1, fun i hi => (Function.update_of_ne (by omega) _ _).symm⟩
    obtain ⟨δ,hδ,hδgood⟩ := bench_ac_uniform ((hred _ _).mp hE).1 (budget_pos (n+1))
    let b' := min δ (min (a.b/2) (budget (n+1)))
    have hb' : 0 < b' := lt_min hδ (lt_min (half_pos a.b_pos) (budget_pos _))
    let b : MeasureStage S f x₀ (n+1) := ⟨update r,hrS,hE,B,hB,hrB (mem_singleton _),
      b',hb', (min_le_right _ _).trans (min_le_right _ _),fun A hA hAb =>
        hδgood A hA (hAb.trans (min_le_left _ _))⟩
    refine ⟨b,fun i hi => Function.update_of_ne hi _ _, ?_, hsub,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · simpa [b,update] using hrne
    · exact fun C => (hrF hrV.2 C).trans hk.le
  let stage : ∀ n, MeasureStage S f x₀ n :=
    Nat.rec first (fun n a => Classical.choose (next n a))
  have hStep (n : ℕ) : Spec n (stage n) (stage (n+1)) := Classical.choose_spec (next n (stage n))
  let z (n : ℕ) : BenchMeasureForwardRows := (stage n).x
  have hPast (i n : ℕ) (hn : i+1 ≤ n) : z n i = z (i+1) i := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hStep n).1 i (by omega)).trans ih
  have hFuture (i n : ℕ) (hn : n ≤ i) : z n i = x₀ i := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((hStep n).1 i (by omega)).trans (ih (by omega))
  let y : BenchMeasureForwardRows := fun i => z (i+1) i
  have hy : Tendsto z atTop (𝓝 y) := tendsto_pi_nhds.mpr (fun i =>
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i+1,fun n hn => (hPast i n hn).symm⟩))
  have hMono : Antitone (fun n => (stage n).U) := antitone_nat_of_succ_le (fun n =>
    subset_closure.trans ((hStep n).2.2.1.trans inter_subset_left))
  have hyD : y ∈ D := hD y fun n =>
    inter_subset_right ((hStep n).2.2.1 (isClosed_closure.mem_of_tendsto hy
      (eventually_atTop.mpr ⟨n+1, fun m hm => subset_closure (hMono hm (stage m).x_mem_U)⟩)))
  have hlim : Tendsto (fun n => vals (z n)) atTop (𝓝 (vals y)) :=
    (hDvals y hyD).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hy
      (Filter.Eventually.of_forall (fun n => hD (z n) (hSN (stage n).x_mem).2)))
  have hTail (n m : ℕ) (hnm : n ≤ m) (C : Clopens Cantor) :
      |vals (z n) C - vals (z m) C| ≤ (stage n).b - (stage m).b := by
    induction m,hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h₁ := (hStep m).2.2.2.1
      have h₂ := (hStep m).2.2.2.2 C
      exact (abs_sub_le _ (vals (z m) C) _).trans (by linarith)
  have hClose (n : ℕ) : TVClose (stage n).b (f (z n)) (f y) := by
    intro C
    have hAt := (continuous_apply C).continuousAt.tendsto.comp hlim
    have ht : Tendsto (fun _ : ℕ => vals (z n) C) atTop (𝓝 (vals (z n) C)) := tendsto_const_nhds
    have hAt' := (ht.sub hAt).abs
    refine le_of_tendsto hAt' (eventually_atTop.mpr ⟨n,fun m hm => ?_⟩)
    exact (hTail n m hm C).trans (sub_le_self _ (stage m).b_pos.le)
  have hequiv : EquivalentCantorMeasures (f x₀) (f y) := by
    constructor <;> apply Measure.AbsolutelyContinuous.mk <;> intro A hA hA₀
    · apply (measureReal_eq_zero_iff (μ := (f x₀).toMeasure) (s := A)).mp
      have hz : (f y).toMeasure.real A = 0 :=
        (measureReal_eq_zero_iff (μ := (f y).toMeasure) (s := A)).mpr hA₀
      have hBound (n : ℕ) : (f x₀).toMeasure.real A ≤ budget n := by
        apply (stage n).b_good A hA
        simpa only [hz, sub_zero, abs_of_nonneg measureReal_nonneg] using
          tvClose_apply_measurable (hClose n) hA
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds budget_tendsto
        (Filter.Eventually.of_forall hBound)) measureReal_nonneg
    · apply (measureReal_eq_zero_iff (μ := (f y).toMeasure) (s := A)).mp
      have hBound (n : ℕ) : (f y).toMeasure.real A ≤ budget n := by
        have hz : (f (z n)).toMeasure.real A = 0 :=
          (measureReal_eq_zero_iff (μ := (f (z n)).toMeasure) (s := A)).mpr
            (((hred _ _).mp (stage n).related).2 hA₀)
        have ht := tvClose_apply_measurable (tvClose_symm (hClose n)) hA
        exact (by simpa only [hz, sub_zero, abs_of_nonneg measureReal_nonneg] using ht :
          (f y).toMeasure.real A ≤ (stage n).b).trans (stage n).b_small
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds budget_tendsto
        (Filter.Eventually.of_forall hBound)) measureReal_nonneg
  obtain ⟨n, hn⟩ := (hred _ _).mpr hequiv
  exact (hStep n).2.1 ((hn n le_rfl).symm.trans (hFuture n n le_rfl).symm)

end HypersmoothCounterexamples.Comparisons
