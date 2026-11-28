import ComparisonProof.BenchCategory
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.MulAction

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchRowFusionRows := ℕ → Cantor

theorem bench_isOpenMap_replaceRow (n : ℕ) :
    IsOpenMap (fun p : BenchRowFusionRows × Cantor => Function.update p.1 n p.2) := by
  let e : (BenchRowFusionRows × Cantor) ≃ₜ (BenchRowFusionRows × Cantor) :=
    { toFun := fun p => (Function.update p.1 n p.2, p.1 n)
      invFun := fun p => (Function.update p.1 n p.2, p.1 n)
      left_inv := fun p => Prod.ext (by simp) (by simp)
      right_inv := fun p => Prod.ext (by simp) (by simp)
      continuous_toFun := (continuous_update n).prodMk ((continuous_apply n).comp continuous_fst)
      continuous_invFun := (continuous_update n).prodMk ((continuous_apply n).comp continuous_fst) }
  exact isOpenMap_fst.comp e.isOpenMap

theorem bench_residual_replaceRow {S : Set BenchRowFusionRows} (hS : S ∈ residual BenchRowFusionRows) :
    ∀ᶠ x in residual BenchRowFusionRows, ∀ n : ℕ, ∀ᶠ r in residual Cantor, Function.update x n r ∈ S :=
  eventually_countable_forall.mpr fun n =>
    bench_residual_sections (bench_preimage_residual (continuous_update n) (bench_isOpenMap_replaceRow n) hS)

/-- A residual set can be refined so that a generic replacement of any one
row remains in the refined set. -/
theorem bench_residual_rowClosed {D : Set BenchRowFusionRows} (hD : D ∈ residual BenchRowFusionRows) :
    ∃ S : Set BenchRowFusionRows, S ∈ residual BenchRowFusionRows ∧ S ⊆ D ∧
      ∀ x ∈ S, ∀ n : ℕ, ∀ᶠ r in residual Cantor, Function.update x n r ∈ S := by
  let P : ℕ → Set BenchRowFusionRows := Nat.rec D (fun _ U =>
    {x | ∀ k : ℕ, ∀ᶠ r in residual Cantor, Function.update x k r ∈ U})
  have hp (n : ℕ) : P n ∈ residual BenchRowFusionRows := by
    induction n with
    | zero => exact hD
    | succ n ih => exact bench_residual_replaceRow ih
  let S : Set BenchRowFusionRows := {x | ∀ n, x ∈ P n}
  have hS : S ∈ residual BenchRowFusionRows := eventually_countable_forall.mpr hp
  refine ⟨S, hS, fun _ hx => hx 0, fun x hx n => ?_⟩
  exact eventually_countable_forall.mpr (fun k => hx (k+1) n)

theorem bench_residual_otherRow (c : Cantor) : ∀ᶠ r in residual Cantor, r ≠ c := by
  change ({c}ᶜ : Set Cantor) ∈ residual Cantor
  refine residual_of_dense_open isClosed_singleton.isOpen_compl ?_
  refine dense_iff_inter_open.mpr (fun U hU hn => ?_)
  obtain ⟨r, hr⟩ := hn
  obtain ⟨I, W, _, hW, hWU⟩ := bench_open_cylinder hU hr
  let k := I.sup id + 1
  have hk : k ∉ I := fun h =>
    (Nat.not_succ_le_self _) (Finset.le_sup (f := id) h)
  refine ⟨Function.update r k (!c k), hWU (fun i hi => ?_), ?_⟩
  · have hi' : i ≠ k := fun e => hk (e ▸ (Finset.mem_coe.mp hi))
    rw [Function.update_of_ne hi']
    exact hW i
  · intro heq
    have h := congrFun heq k
    simp only [Function.update_self] at h
    cases hc : c k <;> simp [hc] at h

section Group

private structure FusionStage (S : Set BenchRowFusionRows) (G : Type*) where
  x : BenchRowFusionRows
  x_mem : x ∈ S
  g : G
  U : Set BenchRowFusionRows
  U_open : IsOpen U
  x_mem_U : x ∈ U

/-- Single-row changes with Borel group witnesses suffice to obstruct a
reduction of row-tail equality to the orbit relation. -/
@[to_additive bench_E1_not_addOrbit_of_rowWitnesses]
theorem bench_E1_not_orbit_of_rowWitnesses
    {G Y : Type*} [TopologicalSpace G] [IsCompletelyMetrizableSpace G] [SecondCountableTopology G]
    [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MulAction G Y] [ContinuousSMul G Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : BenchRowFusionRows → Y) (hf : Measurable f)
    (w : ℕ → BenchRowFusionRows → G) (hw : ∀ n, Measurable (w n))
    (hWitness : ∀ n x, w n x • f (Function.update x n (fun _ => false)) = f x)
    (hReflect : ∀ x y, (∃ g : G, g • f x = f y) → E1 x y) : False := by
  classical
  letI := upgradeIsCompletelyMetrizable G
  obtain ⟨D₀, hD₀G, hD₀d, hD₀f⟩ := bench_measurable_continuousOn_denseGdelta f hf
  choose D₁ hD₁G hD₁d hD₁w using fun n =>
    bench_measurable_continuousOn_denseGdelta (w n) (hw n)
  let D := D₀ ∩ ⋂ n, D₁ n
  have hRow : ∀ᶠ x in residual BenchRowFusionRows, ∀ n : ℕ, x ∈ D₁ n :=
    eventually_countable_forall.mpr (fun n => residual_of_dense_Gδ (hD₁G n) (hD₁d n))
  have hD : D ∈ residual BenchRowFusionRows := (Filter.Eventually.and
    (residual_of_dense_Gδ hD₀G hD₀d) hRow).mono fun _ hx => ⟨hx.1, mem_iInter.mpr hx.2⟩
  have hDf : ContinuousOn f D := hD₀f.mono (fun _ hx => hx.1)
  have hDw (n : ℕ) : ContinuousOn (w n) D :=
    (hD₁w n).mono fun _ hx => mem_iInter.mp hx.2 n
  obtain ⟨Dopen, hOpen, hDDense, hDc, hIncl⟩ := mem_residual_iff.mp hD
  letI : Countable Dopen := hDc.to_subtype
  obtain ⟨enum, hEnum⟩ := exists_surjective_nat (Option Dopen)
  let Ustep (n : ℕ) : Set BenchRowFusionRows := (enum n).elim univ Subtype.val
  have hUstep (n : ℕ) : IsOpen (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep, he]
    | some U => simpa [Ustep, he] using hOpen U U.property
  have hDU (n : ℕ) : Dense (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep, he]
    | some U => simpa [Ustep, he] using hDDense U U.property
  let D' : Set BenchRowFusionRows := {x | ∀ n, x ∈ Ustep n}
  have hD' : D' ∈ residual BenchRowFusionRows := eventually_countable_forall.mpr fun n =>
    residual_of_dense_open (hUstep n) (hDU n)
  have hD'D : D' ⊆ D := by
    intro x hx
    apply hIncl
    intro U hU
    obtain ⟨n, hn⟩ := hEnum (some ⟨U,hU⟩)
    simpa [Ustep, hn] using hx n
  obtain ⟨S, hS, hSD', hSRows⟩ := bench_residual_rowClosed hD'
  have hSD := hSD'.trans hD'D
  obtain ⟨x₀, hx₀⟩ := (dense_of_mem_residual hS).nonempty
  let initial : FusionStage S G := ⟨x₀, hx₀, 1, univ, isOpen_univ, trivial⟩
  let good (n : ℕ) (a b : FusionStage S G) : Prop :=
    (∀ i : ℕ, i ≠ n → b.x i = a.x i) ∧ b.x n ≠ a.x n ∧
      closure b.U ⊆ a.U ∩ Ustep n ∧
      dist a.g b.g ≤ ((1 : ℝ) / 2) ^ n ∧
      b.g • f x₀ = f b.x
  have step (n : ℕ) (a : FusionStage S G) (ha : a.g • f x₀ = f a.x) :
      ∃ b, good n a b := by
    let g' (x : BenchRowFusionRows) := w n x * (w n a.x)⁻¹ * a.g
    have hg'a : g' a.x = a.g := by simp [g']
    have hg' : ContinuousOn g' D :=
      ((hDw n).mul continuousOn_const).mul continuousOn_const
    have hε : 0 < ((1 : ℝ) / 2) ^ n := by positivity
    have hn : {x | dist (g' x) a.g < ((1 : ℝ) / 2) ^ n} ∈ 𝓝[D] a.x :=
      hg' a.x (hSD a.x_mem) (show Metric.ball a.g (((1 : ℝ) / 2) ^ n) ∈ 𝓝 (g' a.x) from
        hg'a.symm ▸ Metric.ball_mem_nhds _ hε)
    obtain ⟨W, hW, hWU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
    obtain ⟨V, hVW, hVo, haV⟩ := mem_nhds_iff.mp hW
    let Q := (a.U ∩ Ustep n) ∩ V
    have hQo : IsOpen Q := (a.U_open.inter (hUstep n)).inter hVo
    have haQ : a.x ∈ Q := ⟨⟨a.x_mem_U, hSD' a.x_mem n⟩, haV⟩
    have hQ (v : Cantor) : Function.update a.x n v ∈ Q →
        v ≠ a.x n → Function.update a.x n v ∈ S →
          ∃ b, good n a b := by
      intro hvQ hvNe hvS
      let y := Function.update a.x n v
      obtain ⟨O, hOo, hyO, hO⟩ := normal_exists_closure_subset isClosed_singleton hQo
        (singleton_subset_iff.mpr hvQ)
      let b : FusionStage S G := ⟨y, hvS, g' y, O, hOo, hyO (mem_singleton y)⟩
      have hf' : w n y • f (Function.update a.x n (fun _ => false)) = f y := by
        simpa [y, Function.update_idem] using hWitness n y
      refine ⟨b, fun i hi => Function.update_of_ne hi _ _, ?_, ?_, ?_, ?_⟩
      · simpa [b, y] using hvNe
      · exact hO.trans inter_subset_left
      · have hlt : dist (g' y) a.g < ((1 : ℝ) / 2) ^ n :=
          hWU ⟨hVW hvQ.2, hSD hvS⟩
        exact (lt_of_eq_of_lt (dist_comm a.g (g' y)) hlt).le
      · change (w n y * (w n a.x)⁻¹ * a.g) • f x₀ = f y
        rw [mul_smul, ha, ← hWitness n a.x, mul_smul, ← mul_smul (w n a.x)⁻¹,
          inv_mul_cancel, one_smul, hf']
    have hCont : Continuous (fun v : Cantor => Function.update a.x n v) :=
      (continuous_update (A := fun _ : ℕ => Cantor) n).comp
        ((continuous_const : Continuous (fun _ : Cantor => a.x)).prodMk continuous_id)
    have hPre : IsOpen ((fun v : Cantor => Function.update a.x n v) ⁻¹' Q) :=
      hQo.preimage hCont
    have hPreN : ((fun v : Cantor => Function.update a.x n v) ⁻¹' Q).Nonempty :=
      ⟨a.x n, by simpa only [mem_preimage, Function.update_eq_self] using haQ⟩
    have hReady := (bench_residual_otherRow (a.x n)).and (hSRows a.x a.x_mem n)
    obtain ⟨v, hvQ, hvNe, hvS⟩ := (dense_of_mem_residual hReady).inter_open_nonempty _ hPre hPreN
    exact hQ v hvQ hvNe hvS
  let stage : ℕ → {a : FusionStage S G // a.g • f x₀ = f a.x} :=
    Nat.rec ⟨initial, one_smul G _⟩ (fun n a =>
      ⟨Classical.choose (step n a.val a.property),
        (Classical.choose_spec (step n a.val a.property)).2.2.2.2⟩)
  let z (n : ℕ) := (stage n).val.x
  let g (n : ℕ) := (stage n).val.g
  have hGood (n : ℕ) : good n (stage n).val (stage (n+1)).val :=
    Classical.choose_spec (step n (stage n).val (stage n).property)
  have hLater (i n : ℕ) (hin : i+1 ≤ n) : z n i = z (i+1) i := by
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hGood n).1 i (by omega)).trans ih
  have hEarlier (i n : ℕ) (hni : n ≤ i) : z n i = x₀ i := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((hGood n).1 i (by omega)).trans (ih (by omega))
  let y : BenchRowFusionRows := fun i => z (i+1) i
  have hy : Tendsto z atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i+1, fun n hn => (hLater i n hn).symm⟩)
  have huMono : Antitone (fun n => (stage n).val.U) := antitone_nat_of_succ_le
    (fun n => subset_closure.trans ((hGood n).2.2.1.trans inter_subset_left))
  have hyD' : y ∈ D' := by
    intro n
    apply inter_subset_right (((hGood n).2.2.1) ?_)
    exact isClosed_closure.mem_of_tendsto hy (eventually_atTop.mpr ⟨n+1, fun m hm =>
      subset_closure (huMono hm (stage m).val.x_mem_U)⟩)
  have hyD := hD'D hyD'
  have hCauchy : CauchySeq g :=
    cauchySeq_of_dist_le_of_summable _ (fun n => (hGood n).2.2.2.1) summable_geometric_two
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hfy : Tendsto (fun n => f (z n)) atTop (𝓝 (f y)) :=
    (hDf y hyD).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hy
      (Filter.Eventually.of_forall (fun n => hSD (stage n).val.x_mem)))
  have hqfy : q • f x₀ = f y := tendsto_nhds_unique
    ((hq.smul tendsto_const_nhds).congr' (Filter.Eventually.of_forall (fun n =>
      (stage n).property))) hfy
  obtain ⟨n, hn⟩ := hReflect _ _ ⟨q, hqfy⟩
  exact (hGood n).2.1 ((hn n le_rfl).symm.trans (hEarlier n n le_rfl).symm)

end Group

end HypersmoothCounterexamples.Comparisons
