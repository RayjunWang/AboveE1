import Definitions.Def_Hypersmooth20261125
import Definitions.Def_QuadrantBenchmarks20261127
import Definitions.Def_QuadrantResidual20261127
import Definitions.Def_QuadrantShifts20261125
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Profinite

-- BEGIN COMPLETE MODULE HypersmoothProof.Foundations
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem Smooth.equivalence {X : Type*} [MeasurableSpace X] {E : X → X → Prop}
    (hE : Smooth E) : Equivalence E := by
  obtain ⟨q, _, hq⟩ := hE
  exact ⟨fun x => (hq x x).mpr rfl, fun h => (hq _ _).mpr ((hq _ _).mp h).symm,
    fun h h' => (hq _ _).mpr (((hq _ _).mp h).trans ((hq _ _).mp h'))⟩

theorem Smooth.pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {D : Y → Y → Prop} (hD : Smooth D) :
    Smooth (fun x y => D (f x) (f y)) := by
  obtain ⟨q, hq, hclass⟩ := hD
  exact ⟨q ∘ f, hq.comp hf, fun x y => hclass (f x) (f y)⟩

theorem hypersmooth_of_borelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {D : Y → Y → Prop} (hED : BorelReducible E D)
    (hD : Hypersmooth D) : Hypersmooth E := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨F, hF, hmono, hunion⟩ := hD
  exact ⟨fun n x y => F n (f x) (f y), fun n => (hF n).pullback hf,
    fun n x y => hmono n (f x) (f y), fun x y => (hred x y).trans (hunion (f x) (f y))⟩

theorem BorelReducible.trans {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {D : Y → Y → Prop} {F : Z → Z → Prop}
    (hED : BorelReducible E D) (hDF : BorelReducible D F) : BorelReducible E F := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨g, hg, hred'⟩ := hDF
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hred x y).trans (hred' (f x) (f y))⟩

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.Foundations

-- BEGIN COMPLETE MODULE ComparisonProof.BenchFoundations
section
                                                 
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem bench_actionRel_equivalence {d : ℕ} {X : Type*}
    [AddAction (Quadrant d) X] : Equivalence (ActionRel (d := d) (X := X)) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, e, h'⟩
    refine ⟨c + a, b + e, ?_⟩
    rw [add_vadd, h, ← add_vadd, add_comm c b, add_vadd, h', ← add_vadd]

theorem bench_actionRel_translate {d : ℕ} {X : Type*} [AddAction (Quadrant d) X]
    (a : Quadrant d) (x : X) : ActionRel (d := d) x (a +ᵥ x) :=
  ⟨a, 0, (zero_vadd (Quadrant d) (a +ᵥ x)).symm⟩

theorem bench_actionRel_cantor {d : ℕ} {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X)) (ShiftRel d Cantor) := by
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  refine ⟨fun x a => code (a +ᵥ x), measurable_pi_lambda _ (fun a => hcode.comp (hT a)), ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, funext (fun v => ?_)⟩
    change code ((v + a) +ᵥ x) = code ((v + b) +ᵥ y)
    rw [add_vadd, add_vadd, h]
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, hinj ?_⟩
    simpa [forward] using congrFun h (0 : Quadrant d)

theorem bench_eventualEq_equivalence {A : Type*} : Equivalence (@EventualEq A) := by
  refine ⟨fun x => ⟨0, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro x y ⟨n, hn⟩
    exact ⟨n, fun k hk => (hn k hk).symm⟩
  · rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun k hk =>
      (hn k ((le_max_left n m).trans hk)).trans (hm k ((le_max_right n m).trans hk))⟩

theorem bench_measurableSet_eventualEq {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} := by
  classical
  have heq : {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} =
      ⋃ n : ℕ, ⋂ k : ℕ, ⋂ _ : n ≤ k, {p : (ℕ → A) × (ℕ → A) | p.1 k = p.2 k} := by
    ext p
    simp [EventualEq]
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)

theorem bench_hypersmooth_iff_borelReducible_E1 {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} : Hypersmooth E ↔ BorelReducible E E1 := by
  constructor
  · rintro ⟨F, hF, hMono, hUnion⟩
    choose q hq hClass using hF
    refine ⟨fun x n => q n x, measurable_pi_lambda _ hq, fun x y => ?_⟩
    change E x y ↔ EventualEq (fun n => q n x) (fun n => q n y)
    rw [hUnion]
    constructor
    · rintro ⟨n, hn⟩
      have hm : Monotone (fun k => F k x y) :=
        monotone_nat_of_le_succ (fun k => hMono k x y)
      exact ⟨n, fun k hk => (hClass k x y).mp (hm hk hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (hClass n x y).mpr (hn n le_rfl)⟩
  · intro h
    apply hypersmooth_of_borelReducible h
    obtain ⟨code, hcode, hinj⟩ :=
      MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ → Cantor)
    refine ⟨fun n x y => ∀ k, n ≤ k → x k = y k, ?_, ?_, fun _ _ => Iff.rfl⟩
    · intro n
      refine ⟨fun x => code (fun k => x (n + k)), ?_, ?_⟩
      · exact hcode.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k)))
      · intro x y
        constructor
        · intro hxy
          exact congrArg code (funext (fun k => hxy _ (Nat.le_add_right _ _)))
        · intro hxy k hk
          simpa [Nat.add_sub_of_le hk] using congrFun (hinj hxy) (k - n)
    · intro n x y h k hk
      exact h k ((Nat.le_succ n).trans hk)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchFoundations

-- BEGIN COMPLETE MODULE ComparisonProof.BenchJumpLower
section
                                       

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

end
-- END COMPLETE MODULE ComparisonProof.BenchJumpLower

-- BEGIN COMPLETE MODULE ComparisonProof.BenchE3
section
                                       
                                             
                                                

set_option autoImplicit false

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

/-! The product of countably many binary eventual-equality relations cannot be
covered by countably many closed relations after restriction to a dense Gdelta. -/

theorem bench_measurable_continuousOn_denseGdelta
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (f : X → Y) (hf : Measurable f) :
    ∃ D : Set X, IsGδ D ∧ Dense D ∧ ContinuousOn f D := by
  classical
  have hB (B : countableBasis Y) :
      BaireMeasurableSet (f ⁻¹' (B : Set Y)) :=
    (hf (isOpen_of_mem_countableBasis B.property).measurableSet).baireMeasurableSet
  choose U hU hEq using fun B : countableBasis Y => (hB B).residualEq_isOpen
  have hAll : ∀ᶠ x in residual X, ∀ B : countableBasis Y,
      f x ∈ (B : Set Y) ↔ x ∈ U B :=
    eventually_countable_forall.2 fun B => Filter.eventuallyEq_set.mp (hEq B)
  obtain ⟨D, hDG, hDd, hD⟩ := eventually_residual.mp hAll
  refine ⟨D, hDG, hDd, (isBasis_countableBasis Y).continuousOn_iff.mpr ?_⟩
  intro B hB
  refine ⟨U ⟨B, hB⟩, hU _, ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hxD⟩
    exact ⟨(hD x hxD ⟨B, hB⟩).mp hxB, hxD⟩
  · rintro ⟨hxU, hxD⟩
    exact ⟨(hD x hxD ⟨B, hB⟩).mpr hxU, hxD⟩

private abbrev BinaryRows := ℕ → Cantor

private def finiteFlip (n : ℕ) : Cantor :=
  fun j => decide (j ∈ (Encodable.decode (α := Finset ℕ) n).getD ∅)

private theorem denseRange_finiteFlip : DenseRange finiteFlip := by
  classical
  intro b
  rw [mem_closure_iff]
  intro U hU hb
  obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (hU.mem_nhds hb)
    (fun _ : ℕ => false)
  let S : Finset ℕ := I.filter (fun j => b j = true)
  have hh : finiteFlip (Encodable.encode S) = I.piecewise b (fun _ => false) := by
    funext j
    unfold finiteFlip
    rw [Encodable.encodek]
    by_cases hj : j ∈ I
    · simp [Finset.piecewise, hj, S]
    · simp [Finset.piecewise, hj, S]
  exact ⟨finiteFlip (Encodable.encode S), hh ▸ hI, ⟨_, rfl⟩⟩

private def finiteFlips (c : ℕ → ℕ) : BinaryRows := fun i => finiteFlip (c i)

private theorem continuous_finiteFlips : Continuous finiteFlips :=
  continuous_pi (fun i => (continuous_of_discreteTopology (f := finiteFlip)).comp
    (continuous_apply i))

private def flipRows (b x : BinaryRows) : BinaryRows :=
  fun i j => (b i j).xor (x i j)

private theorem continuous_flipRows : Continuous (fun p : BinaryRows × BinaryRows =>
    flipRows p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have ha : Continuous (fun p : BinaryRows × BinaryRows => p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hb : Continuous (fun p : BinaryRows × BinaryRows => p.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1.xor p.2)).comp
    (ha.prodMk hb)

private theorem flipRows_flipRows (b x : BinaryRows) : flipRows b (flipRows b x) = x := by
  funext i j
  change (b i j).xor ((b i j).xor (x i j)) = x i j
  cases b i j <;> cases x i j <;> rfl

private theorem flipRows_eq_iff (b x : BinaryRows) (i j : ℕ) :
    x i j = flipRows b x i j ↔ b i j = false := by
  unfold flipRows
  cases b i j <;> cases x i j <;> decide

private def flipPair (c x : BinaryRows) : BinaryRows × BinaryRows := (x, flipRows c x)

private theorem continuous_flipPair : Continuous (fun p : BinaryRows × BinaryRows =>
    flipPair p.1 p.2) :=
  continuous_snd.prodMk continuous_flipRows

private def flipPairHomeomorph {H : Type*} [TopologicalSpace H]
    (c : H → BinaryRows) (hc : Continuous c) : (H × BinaryRows) ≃ₜ (H × BinaryRows) where
  toFun p := (p.1, flipRows (c p.1) p.2)
  invFun p := (p.1, flipRows (c p.1) p.2)
  left_inv p := Prod.ext rfl (flipRows_flipRows (c p.1) p.2)
  right_inv p := Prod.ext rfl (flipRows_flipRows (c p.1) p.2)
  continuous_toFun := continuous_fst.prodMk
    (continuous_flipRows.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_flipRows.comp ((hc.comp continuous_fst).prodMk continuous_snd))

private def flipHomeomorph (b : BinaryRows) : BinaryRows ≃ₜ BinaryRows where
  toFun := flipRows b
  invFun := flipRows b
  left_inv := flipRows_flipRows b
  right_inv := flipRows_flipRows b
  continuous_toFun := continuous_flipRows.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_flipRows.comp (continuous_const.prodMk continuous_id)

private theorem e3_flipPair (c : ℕ → ℕ) (x : BinaryRows) :
    E3 x (flipRows (finiteFlips c) x) := by
  intro i
  let S := (Encodable.decode (α := Finset ℕ) (c i)).getD ∅
  refine ⟨S.sup id + 1, fun j hj => (flipRows_eq_iff _ _ _ _).mpr ?_⟩
  change decide (j ∈ S) = false
  have hn : j ∉ S := fun hmem => by
    have hj' : j ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  simp [hn]

private theorem finiteFlips_boundary {U : Set (ℕ → ℕ)} {c : ℕ → ℕ}
    (hU : U ∈ 𝓝 c) :
    ∃ b ∈ closure (finiteFlips '' U), ∀ x, ¬ E3 x (flipRows b x) := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, W, hW, hWU⟩ := hU
  let b : BinaryRows := I.piecewise (finiteFlips c) (fun _ _ => true)
  refine ⟨b, ?_, ?_⟩
  · rw [mem_closure_iff]
    intro V hVo hbV
    have hx := hVo.mem_nhds hbV
    rw [nhds_pi, Filter.mem_pi'] at hx
    obtain ⟨J, Z, hZ, hZV⟩ := hx
    have hrow (i : ℕ) : ∃ n : ℕ, i ∈ J → finiteFlip n ∈ Z i := by
      by_cases hi : i ∈ J
      · obtain ⟨V', hV'Z, hV'o, hV'b⟩ := mem_nhds_iff.mp (hZ i)
        obtain ⟨y, hy, ⟨n, hny⟩⟩ :=
          (show Dense (Set.range finiteFlip) from denseRange_finiteFlip).inter_open_nonempty
            V' hV'o ⟨b i, hV'b⟩
        exact ⟨n, fun _ => by simpa [hny] using hV'Z hy⟩
      · exact ⟨0, fun h => False.elim (hi h)⟩
    choose g hg using hrow
    let z := I.piecewise c g
    have hzU : z ∈ U := hWU (by
      intro i hi
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      simpa [z, Finset.piecewise, hi'] using mem_of_mem_nhds (hW i))
    have hzV : finiteFlips z ∈ V := hZV (by
      intro i hi
      by_cases hI : i ∈ I
      · simpa [b, z, finiteFlips, Finset.piecewise, hI] using mem_of_mem_nhds (hZ i)
      · simpa [z, finiteFlips, Finset.piecewise, hI] using hg i hi)
    exact ⟨_, hzV, ⟨z, hzU, rfl⟩⟩
  · intro x h
    let i := I.sup id + 1
    have hi : i ∉ I := fun hmem => by
      have hh : i ≤ I.sup id := Finset.le_sup (f := id) hmem
      omega
    obtain ⟨k, hk⟩ := h i
    have hh := (flipRows_eq_iff b x i k).mp (hk k le_rfl)
    simp [b, hi] at hh

theorem bench_e3_no_denseGdelta_closed_cover {D : Set BinaryRows}
    (hDG : IsGδ D) (hDd : Dense D) {ι : Type*} [Countable ι]
    (C : ι → Set (BinaryRows × BinaryRows)) (hC : ∀ i, IsClosed (C i))
    (hcover : ∀ x ∈ D, ∀ y ∈ D, E3 x y ↔ ∃ i, (x, y) ∈ C i) : False := by
  let A := ℕ → ℕ
  let e := flipPairHomeomorph finiteFlips continuous_finiteFlips
  let D' : Set (A × BinaryRows) := Prod.snd ⁻¹' D ∩ e ⁻¹' (Prod.snd ⁻¹' D)
  have hDG₀ : IsGδ ((Prod.snd : A × BinaryRows → BinaryRows) ⁻¹' D) :=
    isGδ_induced continuous_snd hDG
  have hDG' : IsGδ D' := hDG₀.inter (isGδ_induced e.continuous hDG₀)
  have hDd₀ : Dense ((Prod.snd : A × BinaryRows → BinaryRows) ⁻¹' D) :=
    hDd.preimage isOpenMap_snd
  have hDd' : Dense D' :=
    Dense.inter_of_Gδ hDG₀ (isGδ_induced e.continuous hDG₀)
      hDd₀ (hDd₀.preimage e.isOpenMap)
  let pullback : A × BinaryRows → BinaryRows × BinaryRows :=
    fun p => flipPair (finiteFlips p.1) p.2
  have hPullback : Continuous pullback := continuous_flipPair.comp
    ((continuous_finiteFlips.comp continuous_fst).prodMk continuous_snd)
  have hCover' : D' ⊆ ⋃ i, pullback ⁻¹' C i := by
    intro p hp
    obtain ⟨i, hi⟩ := (hcover p.2 hp.1 _ hp.2).mp (e3_flipPair p.1 p.2)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨p, hp⟩ := (hDG'.dense_iUnion_interior_of_closed hDd'
    (fun i => (hC i).preimage hPullback) hCover').nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨U, V, hUo, hpU, hVo, hpV, hUV⟩ :=
    mem_nhds_prod_iff'.mp (isOpen_interior.mem_nhds hi)
  obtain ⟨b, hb, hbBad⟩ := finiteFlips_boundary (hUo.mem_nhds hpU)
  have hxDense : Dense (D ∩ (flipHomeomorph b) ⁻¹' D) :=
    Dense.inter_of_Gδ hDG (isGδ_induced (flipHomeomorph b).continuous hDG) hDd
      (hDd.preimage (flipHomeomorph b).isOpenMap)
  obtain ⟨x, hxV, hx⟩ := hxDense.inter_open_nonempty V hVo ⟨p.2, hpV⟩
  have hClosed : IsClosed ((fun c => flipPair c x) ⁻¹' C i) :=
    (hC i).preimage (continuous_flipPair.comp (continuous_id.prodMk continuous_const))
  have hSub : finiteFlips '' U ⊆ (fun c => flipPair c x) ⁻¹' C i := by
    rintro _ ⟨c, hc, rfl⟩
    have hInside : (c, x) ∈ interior (pullback ⁻¹' C i) :=
      hUV (show (c, x) ∈ U ×ˢ V from ⟨hc, hxV⟩)
    exact (interior_subset hInside : (c, x) ∈ pullback ⁻¹' C i)
  have hMem : (x, flipRows b x) ∈ C i :=
    (closure_minimal hSub hClosed) hb
  exact hbBad x ((hcover x hx.1 _ hx.2).mpr ⟨i, hMem⟩)

/-- No commuting finite family of Borel maps can have a common-future relation
above the countable power of binary eventual equality. -/
theorem bench_e3_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible E3 (ShiftRel d Cantor) := by
  rintro ⟨f, hf, hred⟩
  obtain ⟨D, hDG, hDd, hDc⟩ := bench_measurable_continuousOn_denseGdelta f hf
  let fD : D → Quadrant d → Cantor := fun x => f x.val
  have hfD : Continuous fD := continuousOn_iff_continuous_restrict.mp hDc
  let W := Quadrant d × Quadrant d
  let κ : D × D → BinaryRows × BinaryRows := Prod.map Subtype.val Subtype.val
  have hκ : Topology.IsInducing κ :=
    IsInducing.prodMap IsInducing.subtypeVal IsInducing.subtypeVal
  have closedKernel (a b : Quadrant d) : IsClosed
      {p : D × D | forward a (fD p.1) = forward b (fD p.2)} := by
    have hc (v : Quadrant d) : Continuous (forward (A := Cantor) v) :=
      continuous_pi (fun i => continuous_apply (i + v))
    exact isClosed_eq ((hc a).comp (hfD.comp continuous_fst))
      ((hc b).comp (hfD.comp continuous_snd))
  choose C hC hCeq using fun w : W => hκ.isClosed_iff.mp (closedKernel w.1 w.2)
  apply bench_e3_no_denseGdelta_closed_cover hDG hDd C hC
  intro x hx y hy
  have hmem (a b : Quadrant d) :
      (x, y) ∈ C (a, b) ↔ forward a (f x) = forward b (f y) :=
    Set.ext_iff.mp (hCeq (a, b)) (⟨x, hx⟩, ⟨y, hy⟩)
  exact (hred x y).trans ⟨fun ⟨a, b, h⟩ => ⟨(a, b), (hmem a b).mpr h⟩,
    fun ⟨⟨a, b⟩, h⟩ => ⟨a, b, (hmem a b).mp h⟩⟩

theorem bench_e3_not_borelReducible_action {d : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    ¬ BorelReducible E3 (ActionRel (d := d) (X := X)) :=
  fun h => bench_e3_not_borelReducible_shift d (h.trans (bench_actionRel_cantor hT))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchE3

-- BEGIN COMPLETE MODULE ComparisonProof.FreshTable
section
                            
                                      
                                    
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private structure Prescription (K A : Type*) where
  used : Finset K
  value : K → A

private noncomputable def prescribe {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) : Prescription K A := by
  classical
  exact {
    used := old.used ∪ Finset.univ.image sites
    value := fun x => if h : ∃ i, sites i = x then labels (Classical.choose h) else old.value x
  }

private theorem prescribe_preserves {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hfresh : ∀ i, sites i ∉ old.used) :
    ∀ x ∈ old.used, x ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value x = old.value x := by
  classical
  intro x hx
  have h : ¬ ∃ i, sites i = x := by
    rintro ⟨i, rfl⟩
    exact hfresh i hx
  exact ⟨by simp [prescribe, hx], by simp [prescribe, h]⟩

private theorem prescribe_contains {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hinj : Function.Injective sites) (i : Fin r) :
    sites i ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value (sites i) = labels i := by
  classical
  have ex : ∃ j, sites j = sites i := ⟨i, rfl⟩
  have choose_eq : Classical.choose ex = i := hinj (Classical.choose_spec ex)
  exact ⟨by simp [prescribe], by simp [prescribe, ex, choose_eq]⟩

private theorem exists_fresh_index {K : Type*} {r : ℕ} (sites : ℕ → Fin r → K)
    (his : ∀ i, Function.Injective (fun n => sites n i))
    (used : Finset K) (bound : ℕ) :
    ∃ n ≥ bound, ∀ i, sites n i ∉ used := by
  classical
  let bad : Set ℕ := ⋃ i : Fin r, (fun n => sites n i) ⁻¹' (used : Set K)
  have hf : bad.Finite := by
    exact Set.finite_iUnion (fun i => used.finite_toSet.preimage (his i).injOn)
  let N := max bound (hf.toFinset.sup id + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro i hi
  have hN : N ∈ bad := Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsup : N ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hN)
  have hn : hf.toFinset.sup id + 1 ≤ N := le_max_right _ _
  omega

set_option maxHeartbeats 600000 in
/-- Realize countably many requirements arbitrarily far along their rays.
Each request prescribes finitely many labels at distinct sites, with every
one of those sites visiting each fixed location at most once along the ray. -/
theorem exists_table_of_fresh_requests {K D A : Type*} [Countable D] [Nonempty A]
    {r : ℕ} (sites : D → ℕ → Fin r → K) (labels : D → Fin r → A)
    (distinct : ∀ d n, Function.Injective (sites d n))
    (injRay : ∀ d i, Function.Injective (fun n => sites d n i)) :
    ∃ read : K → A, ∀ d b, ∃ n ≥ b, ∀ i, read (sites d n i) = labels d i := by
  classical
  letI : Encodable D := Encodable.ofCountable D
  let dflt : A := Classical.choice (inferInstance : Nonempty A)
  let request : ℕ → Option (D × ℕ) := Encodable.decode
  let pick (state : Prescription K A) (q : D × ℕ) :=
    Classical.choose (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  have pick_ok (state : Prescription K A) (q : D × ℕ) :
      q.2 ≤ pick state q ∧ ∀ i, sites q.1 (pick state q) i ∉ state.used :=
    Classical.choose_spec (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  let advance (k : ℕ) (state : Prescription K A) : Prescription K A :=
    match request k with
    | none => state
    | some q => prescribe state (sites q.1 (pick state q)) (labels q.1)
  let stage : ℕ → Prescription K A := Nat.rec ⟨∅, fun _ => dflt⟩ advance
  have extend (k : ℕ) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage (k + 1)).used ∧ (stage (k + 1)).value x = (stage k).value x := by
    change x ∈ (advance k (stage k)).used ∧
      (advance k (stage k)).value x = (stage k).value x
    cases h : request k with
    | none => simp [advance, h, hx]
    | some q =>
      simpa [advance, h] using
        prescribe_preserves (stage k) (sites q.1 (pick (stage k) q)) (labels q.1)
          (pick_ok (stage k) q).2 x hx
  have stable {k l : ℕ} (hkl : k ≤ l) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage l).used ∧ (stage l).value x = (stage k).value x := by
    induction hkl with
    | refl => exact ⟨hx, rfl⟩
    | @step n hkn ih =>
      obtain ⟨hn, eq⟩ := ih
      obtain ⟨hn', eq'⟩ := extend n hn
      exact ⟨hn', eq'.trans eq⟩
  let read (x : K) : A :=
    if h : ∃ k, x ∈ (stage k).used then (stage (Classical.choose h)).value x else dflt
  have read_eq {k : ℕ} {x : K} (hx : x ∈ (stage k).used) :
      read x = (stage k).value x := by
    have hsome : ∃ i, x ∈ (stage i).used := ⟨k, hx⟩
    change (if h : ∃ i, x ∈ (stage i).used then (stage (Classical.choose h)).value x
      else dflt) = (stage k).value x
    rw [dif_pos hsome]
    let i := Classical.choose hsome
    have hi : x ∈ (stage i).used := Classical.choose_spec hsome
    exact (le_total k i).elim (fun h => (stable h hx).2) (fun h => (stable h hi).2.symm)
  refine ⟨read, ?_⟩
  intro d b
  let q : D × ℕ := (d, b)
  let k := Encodable.encode q
  have hk : request k = some q := Encodable.encodek q
  refine ⟨pick (stage k) q, (pick_ok (stage k) q).1, ?_⟩
  intro i
  obtain ⟨hi, hs⟩ := prescribe_contains (stage k)
    (sites d (pick (stage k) q)) (labels d) (distinct d _) i
  have hstage : stage (k + 1) =
      prescribe (stage k) (sites d (pick (stage k) q)) (labels d) := by
    change advance k (stage k) = _
    simp only [advance, hk]
    rfl
  have hmem : sites d (pick (stage k) q) i ∈ (stage (k + 1)).used := by
    rw [hstage]
    exact hi
  exact (read_eq (k := k + 1) hmem).trans (by rw [hstage]; exact hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FreshTable

-- BEGIN COMPLETE MODULE ComparisonProof.Core
section
                                               
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem forward_add_eq {I A : Type*} [AddSemigroup I] (a b : I) (x : I → A) :
    forward a (forward b x) = forward (a + b) x := by
  funext v
  exact congrArg x (add_assoc v a b)

theorem commonFuture_refl {I A : Type*} [AddZeroClass I] (x : I → A) :
    CommonFuture x x :=
  ⟨0, 0, rfl⟩

theorem commonFuture_symm {I A : Type*} [Add I] {x y : I → A}
    (h : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

theorem commonFuture_trans {I A : Type*} [AddCommSemigroup I] {x y z : I → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  calc
    forward (c + a) x = forward c (forward a x) := (forward_add_eq c a x).symm
    _ = forward c (forward b y) := congrArg (forward c) hab
    _ = forward b (forward c y) := by rw [forward_add_eq, forward_add_eq, add_comm c b]
    _ = forward b (forward d z) := congrArg (forward b) hcd
    _ = forward (b + d) z := forward_add_eq b d z

theorem commonFuture_of_forward {I A : Type*} [AddMonoid I] (a : I) (x : I → A) :
    CommonFuture x (forward a x) := by
  refine ⟨a, 0, ?_⟩
  funext i
  simp [forward]

theorem commonFuture_pad {I A : Type*} [AddCommSemigroup I] {a b : I} {x y : I → A}
    (h : forward a x = forward b y) (v : I) :
    forward (a + v) x = forward (b + v) y := by
  rw [add_comm a v, add_comm b v, ← forward_add_eq, ← forward_add_eq, h]

theorem forward_continuous {I A : Type*} [Add I] [TopologicalSpace A] (a : I) :
    Continuous (forward (A := A) a) :=
  continuous_pi fun v => continuous_apply (v + a)

theorem forward_measurable {I A : Type*} [Add I] [MeasurableSpace A] (a : I) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem commonFuture_measurableSet {I A : Type*} [Add I] [Countable I]
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (I → A) × (I → A) | CommonFuture p.1 p.2} := by
  classical
  let sets (a b : I) : Set ((I → A) × (I → A)) :=
    ⋂ v : I, {p | p.1 (v + a) = p.2 (v + b)}
  have key : {p : (I → A) × (I → A) | CommonFuture p.1 p.2} = ⋃ a, ⋃ b, sets a b := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, sets, Set.mem_iInter]
    exact ⟨fun ⟨a, b, hab⟩ => ⟨a, b, congrFun hab⟩, fun ⟨a, b, hab⟩ => ⟨a, b, funext hab⟩⟩
  rw [key]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iInter fun v =>
      measurableSet_eq_fun ((measurable_pi_apply (v + a)).comp measurable_fst)
        ((measurable_pi_apply (v + b)).comp measurable_snd)

theorem shiftRel_letterMap_iff {d : ℕ} {A B : Type*} {code : A → B}
    (hinj : Function.Injective code) (x y : Quadrant d → A) :
    ShiftRel d B (code ∘ x) (code ∘ y) ↔ ShiftRel d A x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => hinj (congrFun h v)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => congrArg code (congrFun h v)⟩

theorem shiftRel_letterMap_reduces {d : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {code : A → B} (hinj : Function.Injective code) (hm : Measurable code) :
    BorelReducible (ShiftRel d A) (ShiftRel d B) :=
  ⟨fun x => code ∘ x, measurable_pi_lambda _ fun _ => hm.comp (measurable_pi_apply _),
    fun x y => (shiftRel_letterMap_iff hinj x y).symm⟩

theorem borelReducible_product_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {E : X → X → Prop} {F : Y → Y → Prop} (G : Z → Z → Prop)
    (h : BorelReducible E F) : BorelReducible (ProdRel E G) (ProdRel F G) := by
  obtain ⟨f, hmf, hred⟩ := h
  exact ⟨fun p => (f p.1, p.2), (hmf.comp measurable_fst).prodMk measurable_snd,
    fun x y => and_congr (hred x.1 y.1) Iff.rfl⟩

theorem borelReducible_to_product_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) (y : Y) (hy : F y y) :
    BorelReducible E (ProdRel E F) := by
  refine ⟨fun x => (x, y), measurable_id.prodMk measurable_const, ?_⟩
  intro a b
  exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩

theorem borelReducible_from_subtype {X : Type*} [MeasurableSpace X] (P : Set X)
    (E : X → X → Prop) :
    BorelReducible (fun x y : P => E x.val y.val) E :=
  ⟨Subtype.val, measurable_subtype_coe, fun _ _ => Iff.rfl⟩

theorem borelReducible_sum_map {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {E : X → X → Prop} {F : Y → Y → Prop} {E' : X' → X' → Prop} {F' : Y' → Y' → Prop}
    (hE : BorelReducible E E') (hF : BorelReducible F F') :
    BorelReducible (SumRel E F) (SumRel E' F') := by
  obtain ⟨f, hf, hrf⟩ := hE
  obtain ⟨g, hg, hrg⟩ := hF
  refine ⟨Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g),
    (measurable_inl.comp hf).sumElim (measurable_inr.comp hg), ?_⟩
  intro a b
  cases a <;> cases b
  · exact hrf _ _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact hrg _ _

theorem shiftRel_nat_to_cantor (d : ℕ) : BorelReducible (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  let code (n : ℕ) : Cantor := fun k => decide (k = n)
  have hInj : Function.Injective code := by
    intro n m h
    have h' := congrFun h n
    simp [code] at h'
    exact h'
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem shiftRel_bool_to_nat (d : ℕ) : BorelReducible (ShiftRel d Bool) (ShiftRel d ℕ) := by
  let code : Bool → ℕ := fun x => if x then 1 else 0
  have hInj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code]
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem strongResidual_disagreements_of_disagreements
    {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasStrongResidualDisagreements x) : HasResidualDisagreements x := by
  intro normal hn h hh _
  exact hx normal hn h hh

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.Core

-- BEGIN COMPLETE MODULE ComparisonProof.MarkerPack
section
                           
                             

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def markerHalf (m : ℕ) : ℕ := 2 * m + 1

def markerPeriod (m : ℕ) : ℕ := 2 * markerHalf m

def markerPayload {m : ℕ} (j : Fin m) : ℕ := markerHalf m + 1 + 2 * j.val

theorem markerPeriod_pos (m : ℕ) : 0 < markerPeriod m := by
  simp [markerPeriod, markerHalf]

theorem markerPayload_lt {m : ℕ} (j : Fin m) : markerPayload j < markerPeriod m := by
  have := j.isLt
  unfold markerPayload markerPeriod markerHalf
  omega

theorem markerPayload_injective (m : ℕ) : Function.Injective (@markerPayload m) := by
  intro i j h
  apply Fin.ext
  unfold markerPayload at h
  omega

/-- A run of ones, one mandatory zero, then isolated payload bits. -/
noncomputable def markerWord {m : ℕ} (word : Fin m → Bool) (r : ℕ) : Bool :=
  if r < markerHalf m then true
  else if h : ∃ j, r = markerPayload j then word (Classical.choose h)
  else false

theorem markerWord_ones {m : ℕ} (word : Fin m → Bool) {r : ℕ} (hr : r < markerHalf m) :
    markerWord word r = true := by
  simp [markerWord, hr]

theorem markerWord_separator {m : ℕ} (word : Fin m → Bool) :
    markerWord word (markerHalf m) = false := by
  have h : ¬ ∃ j : Fin m, markerHalf m = markerPayload j := by
    rintro ⟨j, hj⟩
    unfold markerPayload at hj
    omega
  simp [markerWord, h]

theorem markerWord_payload {m : ℕ} (word : Fin m → Bool) (j : Fin m) :
    markerWord word (markerPayload j) = word j := by
  have hnot : ¬ markerPayload j < markerHalf m := by
    unfold markerPayload
    omega
  have h : ∃ i : Fin m, markerPayload j = markerPayload i := ⟨j, rfl⟩
  rw [markerWord, if_neg hnot, dif_pos h]
  rw [← markerPayload_injective m (Classical.choose_spec h)]

theorem exists_phase_shift {P : ℕ} (hP : 0 < P) (a r : ℕ) (hr : r < P) :
    ∃ t : ℕ, t < P ∧ (t + a) % P = r := by
  let ar := a % P
  have ha : ar < P := Nat.mod_lt _ hP
  by_cases h : ar ≤ r
  · refine ⟨r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r - ar < P by omega)]
    change (r - ar + ar) % P = r
    rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
  · refine ⟨P + r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show P + r - ar < P by omega)]
    change (P + r - ar + ar) % P = r
    have he : P + r - ar + ar = P + r := by omega
    rw [he, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hr]

private theorem marker_phase_separation_ordered (m a b : ℕ)
    (hab : a % markerPeriod m < b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  let P := markerPeriod m
  let L := markerHalf m
  let δ := b % P - a % P
  have hP : 0 < P := markerPeriod_pos m
  have eP : P = 2 * L := rfl
  have ha := Nat.mod_lt a hP
  have hb := Nat.mod_lt b hP
  have hδ : 0 < δ := Nat.sub_pos_of_lt hab
  have hδP : δ < P := lt_of_le_of_lt (Nat.sub_le ..) hb
  have eδ : a % P + δ = b % P := by
    dsimp [δ]
    omega
  have mod_translate (t : ℕ) : (t + b) % P = ((t + a) % P + δ) % P := by
    calc
      (t + b) % P = (t + b % P) % P := (Nat.add_mod_mod t b P).symm
      _ = (t + (a % P + δ)) % P := by rw [eδ]
      _ = (t + a + δ) % P := by rw [← add_assoc, Nat.add_mod_eq_add_mod_right δ (Nat.add_mod_mod t a P)]
      _ = ((t + a) % P + δ) % P := (Nat.mod_add_mod (t + a) P δ).symm
  by_cases hle : δ ≤ L
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a (L - δ) (by omega)
    refine ⟨t, ht, Or.inl ⟨by change (t + a) % P < L; rw [hta]; omega, ?_⟩⟩
    change (t + b) % P = L
    rw [mod_translate, hta, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a L (by omega)
    refine ⟨t, ht, Or.inr ⟨hta, ?_⟩⟩
    change (t + b) % P < L
    rw [mod_translate, hta, Nat.add_mod_eq_ite]
    rw [Nat.mod_eq_of_lt (show L < P by omega), Nat.mod_eq_of_lt hδP]
    rw [if_pos (show P ≤ L + δ by omega)]
    omega

/-- Different phases force opposite bits at some common offset. -/
theorem marker_phase_separation (m a b : ℕ) (hab : a % markerPeriod m ≠ b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact marker_phase_separation_ordered m a b h
  · obtain ⟨t, ht, hh⟩ := marker_phase_separation_ordered m b a h
    exact ⟨t, ht, hh.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

def blockSite {d : ℕ} (axis : Fin d) (period : ℕ) (u : Quadrant d) (r : ℕ) : Quadrant d :=
  fun i => if i = axis then period * u i + r else u i

def blockBase {d : ℕ} (axis : Fin d) (period : ℕ) (a : Quadrant d) : Quadrant d :=
  fun i => if i = axis then a i / period else a i

theorem blockSite_axis {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r axis = P * u axis + r := by simp [blockSite]

theorem blockSite_other {d : ℕ} {axis i : Fin d} (hi : i ≠ axis) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r i = u i := by simp [blockSite, hi]

theorem blockSite_add {d : ℕ} (axis : Fin d) (P : ℕ) (u v : Quadrant d) (r s : ℕ) :
    blockSite axis P u r + blockSite axis P v s = blockSite axis P (u + v) (r + s) := by
  funext i
  change blockSite axis P u r i + blockSite axis P v s i = blockSite axis P (u + v) (r + s) i
  by_cases hi : i = axis
  · subst i
    simp only [blockSite_axis, Pi.add_apply, Nat.mul_add]
    omega
  · simp [blockSite, hi]

theorem blockBase_site {d : ℕ} (axis : Fin d) {P : ℕ} (hP : 0 < P)
    (u : Quadrant d) {r : ℕ} (hr : r < P) :
    blockBase axis P (blockSite axis P u r) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simp [blockBase, blockSite_axis, Nat.mul_add_div hP, Nat.div_eq_of_lt hr]
  · simp [blockBase, blockSite, hi]

theorem blockSite_decompose {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) :
    blockSite axis P (blockBase axis P u) (u axis % P) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simpa [blockSite_axis, blockBase, add_comm] using Nat.mod_add_div (u axis) P
  · simp [blockSite, blockBase, hi]

/-- Scale along one axis and pack a finite alphabet into binary markers. -/
noncomputable def markerPack {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d) : Bool :=
  markerWord (code (x (blockBase axis (markerPeriod m) u))) (u axis % markerPeriod m)

theorem markerPack_site {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d)
    {r : ℕ} (hr : r < markerPeriod m) :
    markerPack axis code x (blockSite axis (markerPeriod m) u r) = markerWord (code (x u)) r := by
  simp only [markerPack, blockSite_axis, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    blockBase_site axis (markerPeriod_pos m) u hr]

theorem markerPack_continuous {d m : ℕ} {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (axis : Fin d) (code : A → Fin m → Bool) : Continuous (markerPack axis code) :=
  continuous_pi fun u => (continuous_of_discreteTopology
    (f := fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (continuous_apply _)

theorem markerPack_measurable {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) (code : A → Fin m → Bool) :
    Measurable (markerPack axis code) :=
  measurable_pi_lambda _ fun u => (measurable_of_countable
    (fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (measurable_pi_apply _)

theorem markerPack_injective {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) :
    Function.Injective (markerPack axis code) := by
  intro x y h
  funext u
  apply hcode
  funext j
  have h' := congrFun h (blockSite axis (markerPeriod m) u (markerPayload j))
  simpa only [markerPack_site _ _ _ _ (markerPayload_lt j), markerWord_payload] using h'

theorem markerPack_forward {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    (x : Quadrant d → A) (a : Quadrant d) :
    forward (blockSite axis (markerPeriod m) a 0) (markerPack axis code x) =
      markerPack axis code (forward a x) := by
  funext u
  let P := markerPeriod m
  have hr := Nat.mod_lt (u axis) (markerPeriod_pos m)
  let b := blockBase axis P u
  let r := u axis % P
  have h : blockSite axis P b r = u := blockSite_decompose axis P u
  calc
    forward (blockSite axis P a 0) (markerPack axis code x) u =
      markerPack axis code x (blockSite axis P (b + a) r) := by
        change markerPack axis code x (u + blockSite axis P a 0) = _
        rw [← h, blockSite_add, add_zero]
    _ = markerWord (code (x (b + a))) r := markerPack_site axis code x (b + a) hr
    _ = markerPack axis code (forward a x) u := by
      exact (markerPack_site axis code (forward a x) b hr).symm.trans (congrArg _ h)

theorem markerPack_equal_phase {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    {x y : Quadrant d → A} {a b : Quadrant d}
    (h : forward a (markerPack axis code x) = forward b (markerPack axis code y)) :
    a axis % markerPeriod m = b axis % markerPeriod m := by
  classical
  by_contra hne
  obtain ⟨t, _, hphase⟩ := marker_phase_separation m (a axis) (b axis) hne
  let v : Quadrant d := fun i => if i = axis then t else 0
  have he := congrFun h v
  change markerPack axis code x (v + a) = markerPack axis code y (v + b) at he
  have ha : (v + a) axis = t + a axis := by simp [v]
  have hb : (v + b) axis = t + b axis := by simp [v]
  unfold markerPack at he
  rw [ha, hb] at he
  rcases hphase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [markerWord_ones _ h1, h2, markerWord_separator] at he
    contradiction
  · rw [h1, markerWord_separator, markerWord_ones _ h2] at he
    contradiction

theorem markerPack_commonFuture_iff {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) (x y : Quadrant d → A) :
    CommonFuture (markerPack axis code x) (markerPack axis code y) ↔ CommonFuture x y := by
  classical
  constructor
  · rintro ⟨a, b, h⟩
    have same := markerPack_equal_phase axis code h
    let P := markerPeriod m
    obtain ⟨t, _, ht⟩ := exists_phase_shift (markerPeriod_pos m) (a axis) 0 (markerPeriod_pos m)
    let v : Quadrant d := fun i => if i = axis then t else 0
    have av : (a + v) axis % P = 0 := by simpa [v, add_comm] using ht
    have bv : (b + v) axis % P = 0 := by
      exact (Nat.add_mod_eq_add_mod_right (v axis) same.symm).trans av
    have hp := commonFuture_pad h v
    have ea := blockSite_decompose axis P (a + v)
    have eb := blockSite_decompose axis P (b + v)
    rw [av] at ea
    rw [bv] at eb
    rw [← ea, ← eb, markerPack_forward, markerPack_forward] at hp
    exact ⟨blockBase axis P (a + v), blockBase axis P (b + v), markerPack_injective axis hcode hp⟩
  · rintro ⟨a, b, h⟩
    exact ⟨blockSite axis (markerPeriod m) a 0, blockSite axis (markerPeriod m) b 0,
      by rw [markerPack_forward, markerPack_forward, h]⟩

theorem markerPack_reduces {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) {code : A → Fin m → Bool}
    (hcode : Function.Injective code) :
    BorelReducible (ShiftRel d A) (ShiftRel d Bool) :=
  ⟨markerPack axis code, markerPack_measurable axis code,
    fun x y => (markerPack_commonFuture_iff axis hcode x y).symm⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.MarkerPack

-- BEGIN COMPLETE MODULE ComparisonProof.TwoTracks
section
                                 
                                 
                               
                              

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A binary word that separates any two shifted tracks arbitrarily far along every
positive arithmetic progression. -/
def SeparatingWord (word : ℕ → Bool) : Prop :=
  ∀ a b step : ℕ, a ≠ b → 0 < step → ∀ lower : ℕ,
    ∃ n ≥ lower, word (a + n * step) ≠ word (b + n * step)

private structure WordRequest where
  a : ℕ
  b : ℕ
  step : ℕ
  different : a ≠ b
  positive : 0 < step

private instance : Countable WordRequest := by
  let f (q : WordRequest) := (q.a, q.b, q.step)
  apply Function.Injective.countable (f := f)
  intro x y h
  cases x
  cases y
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  subst_vars
  rfl

theorem exists_separatingWord : ∃ word : ℕ → Bool, SeparatingWord word := by
  let indices (q : WordRequest) (n : ℕ) (i : Fin 2) :=
    (if i = 0 then q.a else q.b) + n * q.step
  let labels (_ : WordRequest) (i : Fin 2) : Bool := decide (i = 0)
  have hslots (q : WordRequest) (n : ℕ) : Function.Injective (indices q n) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [indices] at h
      exact (q.different h).elim
    · simp [indices] at h
      exact (q.different h.symm).elim
    · rfl
  have hray (q : WordRequest) (i : Fin 2) : Function.Injective (fun n => indices q n i) := by
    intro n m h
    change (if i = 0 then q.a else q.b) + n * q.step =
      (if i = 0 then q.a else q.b) + m * q.step at h
    exact (Nat.mul_right_cancel q.positive (Nat.add_left_cancel h))
  obtain ⟨word, hword⟩ := exists_table_of_fresh_requests indices labels hslots hray
  refine ⟨word, ?_⟩
  intro a b step hab hs lower
  let q : WordRequest := ⟨a, b, step, hab, hs⟩
  obtain ⟨n, hn, h⟩ := hword q lower
  refine ⟨n, hn, ?_⟩
  have ha : word (a + n * step) = true := by simpa [q, indices, labels] using h 0
  have hb : word (b + n * step) = false := by simpa [q, indices, labels] using h 1
  rw [ha, hb]
  decide

def frontSite {d : ℕ} (u : Quadrant (d + 1)) : Quadrant d :=
  fun i => u i.castSucc

def lastSite {d : ℕ} (u : Quadrant (d + 1)) : ℕ :=
  u (Fin.last d)

def joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) : Quadrant (d + 1) :=
  Fin.snoc u n

@[simp] theorem frontSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    frontSite (joinSite u n) = u := by
  funext i
  simp [frontSite, joinSite]

@[simp] theorem lastSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    lastSite (joinSite u n) = n := by
  simp [lastSite, joinSite]

@[simp] theorem frontSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    frontSite (u + v) = frontSite u + frontSite v := rfl

@[simp] theorem lastSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    lastSite (u + v) = lastSite u + lastSite v := rfl

def bitSchedule (t : ℕ) : ℕ := (Nat.unpair t).1

theorem bitSchedule_unbounded (j bound : ℕ) : ∃ t ≥ bound, bitSchedule t = j := by
  refine ⟨Nat.pair j bound, ?_, ?_⟩
  · simpa using Nat.unpair_right_le (Nat.pair j bound)
  · simp [bitSchedule, Nat.unpair_pair]

def cantorTwoTracks {d : ℕ} (word : ℕ → Bool) (x : Quadrant d → Cantor)
    (u : Quadrant (d + 1)) : Bool × Bool :=
  (x (frontSite u) (bitSchedule (lastSite u)), word (lastSite u))

theorem cantorTwoTracks_continuous {d : ℕ} (word : ℕ → Bool) :
    Continuous (cantorTwoTracks (d := d) word) :=
  continuous_pi fun u => ((continuous_apply (bitSchedule (lastSite u))).comp
    (continuous_apply (frontSite u))).prodMk continuous_const

theorem cantorTwoTracks_recovers_crops {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) {x y : Quadrant d → Cantor} {a b : Quadrant (d + 1)}
    (h : forward a (cantorTwoTracks word x) = forward b (cantorTwoTracks word y)) :
    lastSite a = lastSite b ∧ forward (frontSite a) x = forward (frontSite b) y := by
  have lastSame : lastSite a = lastSite b := by
    by_contra hn
    obtain ⟨n, _, nh⟩ := hw _ _ 1 hn (by simp) 0
    have e := congrArg Prod.snd (congrFun h (joinSite 0 n))
    apply nh
    simpa [forward, cantorTwoTracks, Nat.add_comm] using e
  refine ⟨lastSame, ?_⟩
  funext u j
  obtain ⟨t, ht, hj⟩ := bitSchedule_unbounded j (lastSite a)
  have ha : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
  have hb : t - lastSite a + lastSite b = t := by simpa [lastSame] using ha
  have e := congrArg Prod.fst (congrFun h (joinSite u (t - lastSite a)))
  simpa only [forward, cantorTwoTracks, frontSite_add, lastSite_add,
    frontSite_joinSite, lastSite_joinSite, ha, hb, hj] using e

theorem cantorTwoTracks_commonFuture_iff {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) (x y : Quadrant d → Cantor) :
    CommonFuture (cantorTwoTracks word x) (cantorTwoTracks word y) ↔ CommonFuture x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨frontSite a, frontSite b, (cantorTwoTracks_recovers_crops hw h).2⟩
  · rintro ⟨a, b, h⟩
    refine ⟨joinSite a 0, joinSite b 0, ?_⟩
    funext u
    change cantorTwoTracks word x (u + joinSite a 0) = cantorTwoTracks word y (u + joinSite b 0)
    simp only [cantorTwoTracks, frontSite_add, frontSite_joinSite, lastSite_add, lastSite_joinSite,
      Nat.add_zero, Prod.mk.injEq, and_true]
    exact congrFun (congrFun h (frontSite u)) (bitSchedule (lastSite u))

def twoBitCode (pair : Bool × Bool) (i : Fin 2) : Bool :=
  if i = 0 then pair.1 else pair.2

theorem twoBitCode_injective : Function.Injective twoBitCode := by
  intro x y h
  exact Prod.ext (by simpa [twoBitCode] using congrFun h (0 : Fin 2))
    (by simpa [twoBitCode] using congrFun h (1 : Fin 2))

theorem cantorShift_to_successorBinary (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) := by
  obtain ⟨word, hw⟩ := exists_separatingWord
  have track : BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) (Bool × Bool)) :=
    ⟨cantorTwoTracks word, (cantorTwoTracks_continuous word).measurable,
      fun x y => (cantorTwoTracks_commonFuture_iff hw x y).symm⟩
  exact track.trans (markerPack_reduces (Fin.last d) twoBitCode_injective)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.TwoTracks

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarGeometry
section
                                             

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem diagonalStart_ge (n : ℕ) : n ≤ diagonalStart n := by
  induction n with
  | zero => omega
  | succ n ih => rw [diagonalStart_succ]; omega

theorem increasing_equal_translation_of_tail {s t : Increasing} {n : ℕ}
    (h : ∀ k, n ≤ k → s.val k = t.val k) :
    ∀ v, planarLabel s (v + (n, 0)) = planarLabel t (v + (n, 0)) := by
  intro v
  apply h
  change n ≤ diagonalStart (v.1 + n + (v.2 + 0)) + (v.2 + 0)
  have h' := diagonalStart_ge (v.1 + n + (v.2 + 0))
  omega

theorem increasing_overlap_translation {s t : Increasing}
    (h : ∀ n j : ℕ, j < n →
      s.val (diagonalStart n + j + 1) = t.val (diagonalStart n + j)) :
    ∀ v, planarLabel s (v + (0, 1)) = planarLabel t (v + (1, 0)) := by
  intro v
  change s.val (diagonalStart ((v.1+0)+(v.2+1))+(v.2+1)) =
    t.val (diagonalStart ((v.1+1)+(v.2+0))+(v.2+0))
  rw [show (v.1+0)+(v.2+1) = v.1+v.2+1 by omega,
    show (v.1+1)+(v.2+0) = v.1+v.2+1 by omega, Nat.add_zero, ← Nat.add_assoc]
  exact h (v.1+v.2+1) v.2 (by omega)

def planarPoint (s : Increasing) : PlanarArrays := ⟨planarLabel s, ⟨s, rfl⟩⟩

@[simp] theorem planarPoint_val (s : Increasing) : (planarPoint s).val = planarLabel s := rfl

theorem continuous_planarLabel : Continuous planarLabel := by
  apply continuous_pi
  intro v
  exact (continuous_apply (siteIndex v)).comp continuous_subtype_val

theorem continuous_planarPoint : Continuous planarPoint :=
  continuous_planarLabel.subtype_mk _

noncomputable def planarRead (x : PlanarArrays) : Increasing :=
  ⟨fun n => x.val (siteEquiv.symm n), by
    obtain ⟨s, hs⟩ := x.property
    have heq : (fun n => x.val (siteEquiv.symm n)) = s.val := by
      rw [← hs]
      funext n
      change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
      rw [Equiv.apply_symm_apply]
    rw [heq]
    exact s.property⟩

theorem continuous_planarRead : Continuous planarRead := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (siteEquiv.symm n)).comp continuous_subtype_val

@[simp] theorem planarRead_planarPoint (s : Increasing) : planarRead (planarPoint s) = s := by
  apply Subtype.ext
  funext n
  change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
  rw [Equiv.apply_symm_apply]

@[simp] theorem planarPoint_planarRead (x : PlanarArrays) : planarPoint (planarRead x) = x := by
  apply Subtype.ext
  funext v
  change x.val (siteEquiv.symm (siteEquiv v)) = x.val v
  rw [Equiv.symm_apply_apply]

noncomputable def planarHomeomorph : Increasing ≃ₜ PlanarArrays where
  toEquiv := ⟨planarPoint, planarRead, planarRead_planarPoint, planarPoint_planarRead⟩
  continuous_toFun := continuous_planarPoint
  continuous_invFun := continuous_planarRead

theorem increasingRelation_iff_planarRelation (s t : Increasing) :
    IncreasingRelation s t ↔ PlanarRelation (planarPoint s) (planarPoint t) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,funext h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,congrFun h⟩

theorem planarLabel_free (s : Increasing) : HasFreeTranslates (planarLabel s) := by
  intro a b hab
  apply siteIndex_injective
  apply s.property.injective
  simpa [planarLabel, forward] using congrFun hab (0 : ℕ × ℕ)

theorem continuous_planarShift (a : ℕ × ℕ) : Continuous (planarShift a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun v => (continuous_apply (v+a)).comp continuous_subtype_val

theorem planarShift_commute (a b : ℕ × ℕ) : Function.Commute (planarShift a) (planarShift b) := by
  intro x
  apply Subtype.ext
  funext v
  change x.val ((v+a)+b) = x.val ((v+b)+a)
  rw [add_right_comm]

theorem commonFuture_equivalence {I A : Type*} [AddCommMonoid I] :
    Equivalence (CommonFuture : (I → A) → (I → A) → Prop) := by
  refine ⟨fun x => ⟨0,0,rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a,b,h⟩
    exact ⟨b,a,h.symm⟩
  · rintro x y z ⟨a,b,hab⟩ ⟨c,d,hcd⟩
    refine ⟨c+a,b+d,funext fun v => ?_⟩
    have h₁ := congrFun hab (v+c)
    have h₂ := congrFun hcd (v+b)
    change x (v+(c+a)) = z (v+(b+d))
    change x ((v+c)+a) = y ((v+c)+b) at h₁
    change y ((v+b)+c) = z ((v+b)+d) at h₂
    rw [← add_assoc, ← add_assoc]
    exact h₁.trans (by simpa only [add_right_comm v b c] using h₂)

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarGeometry

-- BEGIN COMPLETE MODULE HypersmoothProof.BinaryEncoding
section
                                      
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples

/-- One additional coordinate codes a natural label below the diagonal marker. -/
def binaryCode {Q : Type*} (x : ℕ × Q → ℕ) (v : ℕ × Q × ℕ) : Bool :=
  if v.2.2 = v.1 then true
  else if v.2.2 < v.1 then decide (x (v.2.2, v.2.1) = v.1-v.2.2-1) else false

theorem continuous_binaryCode {Q : Type*} :
    Continuous (binaryCode : (ℕ × Q → ℕ) → (ℕ × Q × ℕ → Bool)) := by
  apply continuous_pi
  rintro ⟨p, q, t⟩
  by_cases heq : t = p
  · simpa [binaryCode,heq] using
      (continuous_const : Continuous (fun _ : ℕ × Q → ℕ => true))
  · by_cases hlt : t < p
    · simpa [binaryCode,heq,hlt] using
        (continuous_of_discreteTopology (f := fun j : ℕ => decide (j = p-t-1))).comp
          (continuous_apply (t,q) : Continuous (fun x : ℕ × Q → ℕ => x (t,q)))
    · simpa [binaryCode,heq,hlt] using
        (continuous_const : Continuous (fun _ : ℕ × Q → ℕ => false))

@[simp] theorem binaryCode_diag {Q : Type*} (x : ℕ × Q → ℕ) (p : ℕ) (q : Q) :
    binaryCode x (p,q,p) = true := by simp [binaryCode]

theorem le_of_binaryCode_true {Q : Type*} {x : ℕ × Q → ℕ} {p t : ℕ} {q : Q}
    (h : binaryCode x (p,q,t) = true) : t ≤ p := by
  by_contra! hn
  simp [binaryCode,show t ≠ p by omega,show ¬ t < p by omega] at h

theorem binaryCode_at_label {Q : Type*} (x : ℕ × Q → ℕ) (t j : ℕ) (q : Q) :
    binaryCode x (t+j+1,q,t) = true ↔ x (t,q) = j := by
  simp [binaryCode,show t ≠ t+j+1 by omega,show t < t+j+1 by omega,
    show t+j+1-t-1 = j by omega]

theorem binaryCode_forward {Q : Type*} [Add Q] (x : ℕ × Q → ℕ) (a : ℕ × Q) :
    binaryCode (forward a x) = forward (a.1,a.2,a.1) (binaryCode x) := by
  funext v
  rcases v with ⟨p,q,t⟩
  change (if t = p then true else if t < p then
      decide (x (t+a.1,q+a.2) = p-t-1) else false) =
    (if t+a.1 = p+a.1 then true else if t+a.1 < p+a.1 then
      decide (x (t+a.1,q+a.2) = (p+a.1)-(t+a.1)-1) else false)
  simp only [show (t+a.1 = p+a.1) ↔ t = p by omega,
    show (t+a.1 < p+a.1) ↔ t < p by omega,
    show (p+a.1)-(t+a.1)-1 = p-t-1 by omega]

theorem binaryCode_marker_le {Q : Type*} [AddMonoid Q] {x y : ℕ × Q → ℕ}
    {a a' c c' : ℕ} {b b' : Q}
    (h : forward (a,b,c) (binaryCode x) = forward (a',b',c') (binaryCode y)) :
    a+c' ≤ a'+c := by
  let p := c+c'
  let t := p+a-c
  have htc : t+c = p+a := by dsimp [t,p]; omega
  have hpoint := congrFun h (p,0,t)
  change binaryCode x (p+a,0+b,t+c) = binaryCode y (p+a',0+b',t+c') at hpoint
  rw [htc,binaryCode_diag] at hpoint
  have hle := le_of_binaryCode_true hpoint.symm
  omega

theorem binaryCode_reflects_translation {Q : Type*} [AddMonoid Q] {x y : ℕ × Q → ℕ}
    {a a' c c' : ℕ} {b b' : Q}
    (h : forward (a,b,c) (binaryCode x) = forward (a',b',c') (binaryCode y)) :
    a+c' = a'+c ∧ forward (a+c,b) x = forward (a+c',b') y := by
  have hmarker : a+c' = a'+c := le_antisymm (binaryCode_marker_le h) (binaryCode_marker_le h.symm)
  refine ⟨hmarker, funext fun v => ?_⟩
  rcases v with ⟨n,q⟩
  let t := n+a
  let j := x (t+c,q+b)
  let p := t+c+j+1-a
  have hpa : p+a = t+c+j+1 := by dsimp [p,t]; omega
  have hpa' : p+a' = t+c'+j+1 := by omega
  have hpoint := congrFun h (p,q,t)
  change binaryCode x (p+a,q+b,t+c) = binaryCode y (p+a',q+b',t+c') at hpoint
  rw [hpa,hpa',show t+c+j+1 = (t+c)+j+1 by rfl,show t+c'+j+1 = (t+c')+j+1 by rfl] at hpoint
  have hx : binaryCode x ((t+c)+j+1,q+b,t+c) = true :=
    (binaryCode_at_label x (t+c) j (q+b)).mpr rfl
  have hy := (binaryCode_at_label y (t+c') j (q+b')).mp (hpoint.symm.trans hx)
  change x (n+(a+c),q+b) = y (n+(a+c'),q+b')
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact hy.symm

theorem binaryCode_commonFuture {Q : Type*} [AddMonoid Q] (x y : ℕ × Q → ℕ) :
    CommonFuture x y ↔ CommonFuture (binaryCode x) (binaryCode y) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨(a.1,a.2,a.1),(b.1,b.2,b.1),
      (binaryCode_forward x a).symm.trans ((congrArg binaryCode h).trans (binaryCode_forward y b))⟩
  · rintro ⟨⟨a,b,c⟩,⟨a',b',c'⟩,h⟩
    exact ⟨(a+c,b),(a+c',b'),(binaryCode_reflects_translation h).2⟩

theorem binaryCode_free {Q : Type*} [AddMonoid Q] {x : ℕ × Q → ℕ}
    (hx : HasFreeTranslates x) : HasFreeTranslates (binaryCode x) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  obtain ⟨hmarker, hxshift⟩ := binaryCode_reflects_translation h
  have hpair := hx hxshift
  have hc : c = c' := Nat.add_left_cancel (congrArg Prod.fst hpair)
  have hb : b = b' := congrArg Prod.snd hpair
  have ha : a = a' := by omega
  rw [ha,hb,hc]

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.BinaryEncoding

-- BEGIN COMPLETE MODULE HypersmoothProof.BinaryReduction
section
                                          
                                      

set_option autoImplicit false
noncomputable section

namespace HypersmoothCounterexamples

def tagCode (d : ℕ) : ℕ × Quadrant d → ℕ :=
  Classical.choose (exists_injective_nat (ℕ × Quadrant d))

theorem tagCode_injective (d : ℕ) : Function.Injective (tagCode d) :=
  Classical.choose_spec (exists_injective_nat (ℕ × Quadrant d))

def taggedArray (d : ℕ) (s : Increasing) (v : ℕ × (ℕ × Quadrant d)) : ℕ :=
  tagCode d (planarLabel s (v.1,v.2.1), v.2.2)

theorem continuous_taggedArray (d : ℕ) : Continuous (taggedArray d) := by
  apply continuous_pi
  intro v
  exact (continuous_of_discreteTopology (f := fun n : ℕ => tagCode d (n,v.2.2))).comp
    ((continuous_apply (v.1,v.2.1)).comp continuous_planarLabel)

theorem taggedArray_reflects_translation (d : ℕ) {s t : Increasing}
    {a b : ℕ × (ℕ × Quadrant d)}
    (h : forward a (taggedArray d s) = forward b (taggedArray d t)) :
    a.2.2 = b.2.2 ∧ forward (a.1,a.2.1) (planarLabel s) = forward (b.1,b.2.1) (planarLabel t) := by
  have heq (v : ℕ × ℕ) :
      (planarLabel s (v + (a.1,a.2.1)), (0 : Quadrant d) + a.2.2) =
        (planarLabel t (v + (b.1,b.2.1)), (0 : Quadrant d) + b.2.2) :=
    tagCode_injective d (congrFun h (v.1,v.2,0))
  exact ⟨by simpa using congrArg Prod.snd (heq 0), funext fun v => congrArg Prod.fst (heq v)⟩

theorem taggedArray_commonFuture (d : ℕ) (s t : Increasing) :
    IncreasingRelation s t ↔ CommonFuture (taggedArray d s) (taggedArray d t) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨(a.1,a.2,0),(b.1,b.2,0),funext fun v => ?_⟩
    change tagCode d (planarLabel s ((v.1,v.2.1)+a), v.2.2+0) =
      tagCode d (planarLabel t ((v.1,v.2.1)+b), v.2.2+0)
    rw [h]
  · rintro ⟨a,b,h⟩
    exact ⟨(a.1,a.2.1),(b.1,b.2.1),congrFun (taggedArray_reflects_translation d h).2⟩

theorem taggedArray_free (d : ℕ) (s : Increasing) : HasFreeTranslates (taggedArray d s) := by
  intro a b h
  obtain ⟨hw,hplane⟩ := taggedArray_reflects_translation d h
  have hp := planarLabel_free s hplane
  have hi : a.1 = b.1 := congrArg (fun v : ℕ × ℕ => v.1) hp
  have hj : a.2.1 = b.2.1 := congrArg (fun v : ℕ × ℕ => v.2) hp
  exact Prod.ext hi (Prod.ext hj hw)

/-- The first three coordinates are the two planar coordinates and the marker coordinate. -/
def binaryCoordinates (d : ℕ) : Quadrant (d+3) ≃+ ℕ × (ℕ × Quadrant d) × ℕ where
  toFun v := (v 0, (Fin.tail v 0, Fin.tail (Fin.tail (Fin.tail v))), Fin.tail (Fin.tail v) 0)
  invFun v := Fin.cons v.1 (Fin.cons v.2.1.1 (Fin.cons v.2.2 v.2.1.2))
  left_inv v := by simp only [Fin.cons_self_tail]
  right_inv v := by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
  map_add' a b := rfl

theorem forward_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) (x : I → A) (a : J) :
    forward a (x ∘ e) = forward (e a) x ∘ e := by
  funext v
  change x (e (v+a)) = x (e v + e a)
  rw [map_add]

theorem commonFuture_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) (x y : I → A) :
    CommonFuture x y ↔ CommonFuture (x ∘ e) (y ∘ e) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨e.symm a,e.symm b,?_⟩
    rw [forward_reindex,forward_reindex,e.apply_symm_apply,e.apply_symm_apply,h]
  · rintro ⟨a,b,h⟩
    rw [forward_reindex,forward_reindex] at h
    refine ⟨e a,e b,funext fun v => ?_⟩
    obtain ⟨w,rfl⟩ := e.surjective v
    exact congrFun h w

theorem free_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) {x : I → A} (hx : HasFreeTranslates x) : HasFreeTranslates (x ∘ e) := by
  intro a b h
  change forward a (x ∘ e) = forward b (x ∘ e) at h
  rw [forward_reindex,forward_reindex] at h
  apply e.injective
  apply hx
  funext v
  obtain ⟨w,rfl⟩ := e.surjective v
  exact congrFun h w

def binaryReduction (d : ℕ) (s : Increasing) : BinaryFreeSpace (d+3) :=
  ⟨binaryCode (taggedArray d s) ∘ binaryCoordinates d,
    free_reindex _ (binaryCode_free (taggedArray_free d s))⟩

theorem continuous_binaryReduction (d : ℕ) : Continuous (binaryReduction d) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (continuous_apply (binaryCoordinates d v)).comp
    (continuous_binaryCode.comp (continuous_taggedArray d))

theorem binaryReduction_iff (d : ℕ) (s t : Increasing) :
    IncreasingRelation s t ↔ BinaryFreeRelation (d+3) (binaryReduction d s) (binaryReduction d t) :=
  (taggedArray_commonFuture d s t).trans ((binaryCode_commonFuture _ _).trans
    (commonFuture_reindex (binaryCoordinates d) _ _))

theorem increasing_borelReducible_binaryFree (d : ℕ) :
    BorelReducible IncreasingRelation (BinaryFreeRelation (d+3)) :=
  ⟨binaryReduction d, (continuous_binaryReduction d).measurable, binaryReduction_iff d⟩

end HypersmoothCounterexamples

end
end
-- END COMPLETE MODULE HypersmoothProof.BinaryReduction

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarFibers
section
                                      

set_option autoImplicit false

namespace HypersmoothCounterexamples

open scoped Cardinal

def planarAxis (first : Bool) : ℕ × ℕ := if first then (1,0) else (0,1)

def discardedSite (first : Bool) (n : ℕ) : ℕ × ℕ := if first then (0,n) else (n,0)

def perturbation (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) : ℕ :=
  if first then (if v.1 = 0 then (bits v.2).toNat else 0)
  else (if v.2 = 0 then (bits v.1).toNat else 0)

theorem perturbation_le_one (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) :
    perturbation first bits v ≤ 1 := by
  have h (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  cases first <;> simp [perturbation, apply_ite (· ≤ 1), h]

theorem perturbation_discardedSite (first : Bool) (bits : ℕ → Bool) (n : ℕ) :
    perturbation first bits (discardedSite first n) = (bits n).toNat := by
  cases first <;> simp [perturbation, discardedSite]

theorem perturbation_shift_zero (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) :
    perturbation first bits (v + planarAxis first) = 0 := by
  cases first <;> simp [perturbation, planarAxis, Prod.fst_add, Prod.snd_add]

def spacedEnumeration : Increasing := ⟨fun n => 4*(n+1), fun a b h => by
  change 4*(a+1) < 4*(b+1)
  omega⟩

noncomputable def perturbedEnumeration (first : Bool) (bits : ℕ → Bool) : Increasing :=
  ⟨fun n => 4*(n+1) + perturbation first bits (siteEquiv.symm n), by
    intro n m h
    change 4*(n+1) + perturbation first bits (siteEquiv.symm n) <
      4*(m+1) + perturbation first bits (siteEquiv.symm m)
    have hn := perturbation_le_one first bits (siteEquiv.symm n)
    omega⟩

theorem planarLabel_perturbedEnumeration (first : Bool) (bits : ℕ → Bool) (v : ℕ × ℕ) :
    planarLabel (perturbedEnumeration first bits) v =
      4*(siteIndex v+1) + perturbation first bits v := by
  change 4*(siteIndex v+1) + perturbation first bits (siteEquiv.symm (siteEquiv v)) = _
  rw [Equiv.symm_apply_apply]

noncomputable def perturbedFiber (first : Bool) (bits : ℕ → Bool) :
    {x : PlanarArrays // planarShift (planarAxis first) x =
      planarShift (planarAxis first) (planarPoint spacedEnumeration)} := by
  refine ⟨planarPoint (perturbedEnumeration first bits), ?_⟩
  apply Subtype.ext
  funext v
  change planarLabel (perturbedEnumeration first bits) (v + planarAxis first) =
    4*(siteIndex (v + planarAxis first) + 1)
  rw [planarLabel_perturbedEnumeration, perturbation_shift_zero, Nat.add_zero]

theorem perturbedFiber_injective (first : Bool) : Function.Injective (perturbedFiber first) := by
  intro a b hab
  funext n
  have h := congrArg (fun x => x.val.val (discardedSite first n)) hab
  change planarLabel (perturbedEnumeration first a) (discardedSite first n) =
    planarLabel (perturbedEnumeration first b) (discardedSite first n) at h
  simp only [planarLabel_perturbedEnumeration, perturbation_discardedSite] at h
  have heq := Nat.add_left_cancel h
  cases ha : a n <;> cases hb : b n <;> simp_all

theorem planarAxis_continuum_fiber (first : Bool) : ∃ y : PlanarArrays,
    Cardinal.mk {x : PlanarArrays // planarShift (planarAxis first) x = y} = Cardinal.continuum := by
  refine ⟨planarShift (planarAxis first) (planarPoint spacedEnumeration), le_antisymm ?_ ?_⟩
  · have h := Cardinal.mk_le_of_injective
      (f := fun x : {x : PlanarArrays // planarShift (planarAxis first) x =
        planarShift (planarAxis first) (planarPoint spacedEnumeration)} => (planarRead x.val).val)
      (fun x y h => Subtype.ext (planarHomeomorph.symm.injective (Subtype.ext h)))
    simpa only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat,
      Cardinal.aleph0_power_aleph0] using h
  · have h := Cardinal.mk_le_of_injective (perturbedFiber_injective first)
    simpa only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.continuum] using h

theorem horizontal_continuum_fiber : ∃ y : PlanarArrays,
    Cardinal.mk {x : PlanarArrays // planarShift (1,0) x = y} = Cardinal.continuum :=
  planarAxis_continuum_fiber true

theorem vertical_continuum_fiber : ∃ y : PlanarArrays,
    Cardinal.mk {x : PlanarArrays // planarShift (0,1) x = y} = Cardinal.continuum :=
  planarAxis_continuum_fiber false

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarFibers

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarAssembly
section
                                       
                                   
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem increasing_borelReducible_planar : BorelReducible IncreasingRelation PlanarRelation :=
  ⟨planarPoint, continuous_planarPoint.measurable, increasingRelation_iff_planarRelation⟩

theorem planar_counterexample_of_increasing (h : ¬ Hypersmooth IncreasingRelation) :
    Continuous (planarShift (1,0)) ∧ Continuous (planarShift (0,1)) ∧
    Function.Commute (planarShift (1,0)) (planarShift (0,1)) ∧
    ¬ Hypersmooth PlanarRelation ∧
    (∃ y : PlanarArrays,
      Cardinal.mk {x : PlanarArrays // planarShift (1,0) x = y} = Cardinal.continuum) ∧
    (∃ y : PlanarArrays,
      Cardinal.mk {x : PlanarArrays // planarShift (0,1) x = y} = Cardinal.continuum) :=
  ⟨continuous_planarShift _, continuous_planarShift _, planarShift_commute _ _,
    fun hP => h (hypersmooth_of_borelReducible increasing_borelReducible_planar hP),
    horizontal_continuum_fiber, vertical_continuum_fiber⟩

theorem binary_counterexample_of_increasing (h : ¬ Hypersmooth IncreasingRelation) :
    ∀ ℓ : ℕ, 3 ≤ ℓ → ¬ Hypersmooth (BinaryFreeRelation ℓ) := by
  intro ℓ hℓ
  obtain ⟨d,rfl⟩ : ∃ d, ℓ = d+3 := ⟨ℓ-3,(Nat.sub_add_cancel hℓ).symm⟩
  exact fun hb => h (hypersmooth_of_borelReducible (increasing_borelReducible_binaryFree d) hb)

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarAssembly

-- BEGIN COMPLETE MODULE HypersmoothProof.RamseyBasics
section
                                             
                           
                                         
                                   

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

/-- The infinite extensions of a finite stem, with all remaining entries in a reservoir. -/
def ramseyNeighborhood (a : Finset ℕ) (L : Set ℕ) : Set Increasing :=
  {x | (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L}

def Above (a : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ i ∈ a, ∀ j ∈ L, i < j

theorem Above.mono {a : Finset ℕ} {L M : Set ℕ} (ha : Above a L) (h : M ⊆ L) :
    Above a M :=
  fun i hi j hj => ha i hi j (h hj)

theorem ramseyNeighborhood_mono (a : Finset ℕ) {L M : Set ℕ} (h : M ⊆ L) :
    ramseyNeighborhood a M ⊆ ramseyNeighborhood a L :=
  fun _ hx => ⟨hx.1, hx.2.trans (union_subset_union_right _ h)⟩

noncomputable def enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) : Increasing :=
  ⟨Nat.nth (· ∈ L), Nat.nth_strictMono hL⟩

@[simp] theorem range_enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) :
    range (enumerateIncreasing L hL).val = L := Nat.range_nth_of_infinite hL

theorem infinite_range_increasing (x : Increasing) : (range x.val).Infinite :=
  infinite_range_of_injective x.property.injective

theorem ramseyNeighborhood_nonempty (a : Finset ℕ) {L : Set ℕ} (hL : L.Infinite) :
    (ramseyNeighborhood a L).Nonempty := by
  let x := enumerateIncreasing ((a : Set ℕ) ∪ L) (hL.mono subset_union_right)
  refine ⟨x, ?_⟩
  change (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L
  simp [x, subset_union_left]

theorem tail_infinite {L : Set ℕ} (hL : L.Infinite) (n : ℕ) :
    (L ∩ Ioi n).Infinite := by
  have h := hL.diff (finite_Iic (a := n))
  convert h using 1
  ext k
  simp [not_le]

/-- Finite simultaneous thinning for properties stable under shrinking the reservoir. -/
theorem thin_finset {α : Type*} (A : Finset α) (P : α → Set ℕ → Prop)
    (hmono : ∀ a L M, M ⊆ L → P a L → P a M)
    (L : Set ℕ) (hL : L.Infinite)
    (hthin : ∀ a ∈ A, ∀ R ⊆ L, R.Infinite →
      ∃ M ⊆ R, M.Infinite ∧ P a M) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ a ∈ A, P a M := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨L, subset_rfl, hL, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨R, hRL, hR, hP⟩ := ih (fun b hb => hthin b (Finset.mem_insert_of_mem hb))
    obtain ⟨M, hMR, hM, hPa⟩ := hthin a (Finset.mem_insert_self a A) R hRL hR
    refine ⟨M, hMR.trans hRL, hM, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hPa
    · exact hmono b R M hMR (hP b hb)

structure RamseyStage (L : Set ℕ) where
  stem : Finset ℕ
  pool : Set ℕ
  subset_base : pool ⊆ L
  infinite_pool : pool.Infinite
  stem_below : Above stem pool

/-- Fusion with finitely many selected points and an infinite tail. -/
theorem ramsey_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → P n a R → P n a T)
    (hthin : ∀ n (s : RamseyStage L), ∃ R ⊆ s.pool, R.Infinite ∧ P n s.stem R) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P n ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let r (n : ℕ) (s : RamseyStage L) := (hthin n s).choose
  have hr (n : ℕ) (s : RamseyStage L) :
      r n s ⊆ s.pool ∧ (r n s).Infinite ∧ P n s.stem (r n s) :=
    (hthin n s).choose_spec
  let p (n : ℕ) (s : RamseyStage L) := (hr n s).2.1.nonempty.choose
  have hp (n : ℕ) (s : RamseyStage L) : p n s ∈ r n s :=
    (hr n s).2.1.nonempty.choose_spec
  let next (n : ℕ) (s : RamseyStage L) : RamseyStage L :=
    { stem := insert (p n s) s.stem
      pool := r n s ∩ Ioi (p n s)
      subset_base := fun _ hj => s.subset_base ((hr n s).1 hj.1)
      infinite_pool := tail_infinite (hr n s).2.1 _
      stem_below := fun i hi _ hj => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj.2
        · exact s.stem_below i hi _ ((hr n s).1 hj.1) }
  let S : ℕ → RamseyStage L := fun n => Nat.rec
    { stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
      stem_below := by simp [Above] } next n
  let m (n : ℕ) := p n (S n)
  have hpool (n : ℕ) : (S (n + 1)).pool = r n (S n) ∩ Ioi (m n) := rfl
  have hsub (n : ℕ) : (S (n + 1)).pool ⊆ (S n).pool :=
    fun _ hj => (hr n (S n)).1 hj.1
  have hanti : Antitone (fun n => (S n).pool) :=
    antitone_nat_of_succ_le hsub
  have hm (n : ℕ) : m n ∈ (S n).pool := (hr n (S n)).1 (hp n (S n))
  have hstem (n : ℕ) : (S n).stem = (Finset.range n).image m := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      change insert (m n) (S n).stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain h | h : j = n ∨ j < n := by omega
        · exact Or.inl (congrArg m h)
        · exact Or.inr ⟨j, h, rfl⟩
  refine ⟨m, ?_, ?_, fun n => ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have hh := hm (n + 1)
    rw [hpool] at hh
    exact hh.2
  · rintro _ ⟨n, rfl⟩
    exact (S n).subset_base (hm n)
  · rw [← hstem]
    apply hmono _ _ _ _ _ (hr n (S n)).2.2
    rintro _ ⟨j, hj, rfl⟩
    by_cases h : j = n
    · subst j
      exact hp n (S n)
    · have hj' : n + 1 ≤ j := by
        change n ≤ j at hj
        omega
      have hh := hanti hj' (hm j)
      change m j ∈ (S (n + 1)).pool at hh
      rw [hpool] at hh
      exact hh.1

/-- Settle a finite range of tests before each successive fusion point is chosen. -/
theorem ramsey_fusion_all_stems (L : Set ℕ) (hL : L.Infinite) (s : Finset ℕ)
    (Q : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → Q n a R → Q n a T)
    (hthin : ∀ n a R, R ⊆ L → R.Infinite → Above a R →
      ∃ T ⊆ R, T.Infinite ∧ Q n a T)
    (hs : Above s L) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n (a : Finset ℕ), a ⊆ (Finset.range n).image m → Q n (s ∪ a) (m '' Ici n) := by
  classical
  let P (n : ℕ) (a : Finset ℕ) (R : Set ℕ) := ∀ b ⊆ a, Q n (s ∪ b) R
  apply ramsey_fusion L hL P
  · intro n a R T hRT hR b hb
    exact hmono _ _ _ _ hRT (hR b hb)
  · intro n t
    obtain ⟨T, hTR, hT, hQ⟩ := thin_finset t.stem.powerset (fun b R => Q n (s ∪ b) R)
      (fun b R T h => hmono n (s ∪ b) R T h) t.pool t.infinite_pool (by
        intro b hb R hR hRi
        apply hthin n (s ∪ b) R (hR.trans t.subset_base) hRi
        intro i hi j hj
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hs i hi j (t.subset_base (hR hj))
        · exact t.stem_below i ((Finset.mem_powerset.mp hb) hi) j (hR hj))
    exact ⟨T, hTR, hT, fun b hb => hQ b (Finset.mem_powerset.mpr hb)⟩

theorem image_Ici_infinite {m : ℕ → ℕ} (hm : StrictMono m) (n : ℕ) :
    (m '' Ici n).Infinite := by
  apply (infinite_range_of_injective (hm.comp
    (show StrictMono (fun k : ℕ => n + k) from fun _ _ h => Nat.add_lt_add_left h _)).injective).mono
  rintro _ ⟨i, rfl⟩
  exact ⟨n + i, by simp, rfl⟩

theorem ramsey_invariant_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : Finset ℕ → Set ℕ → Prop) (hinit : P ∅ L)
    (hmono : ∀ a R T, T ⊆ R → P a R → P a T)
    (hstep : ∀ a R, R ⊆ L → R.Infinite → Above a R → P a R →
      ∃ i ∈ R, ∃ T ⊆ R ∩ Ioi i, T.Infinite ∧ P (insert i a) T) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let State := {s : RamseyStage L // P s.stem s.pool}
  let s0 : State := ⟨{ stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
                        stem_below := by simp [Above] }, hinit⟩
  have advance (s : State) := hstep _ _ s.val.subset_base s.val.infinite_pool s.val.stem_below s.prop
  let p (s : State) := (advance s).choose
  have hp (s : State) : p s ∈ s.val.pool :=
    (advance s).choose_spec.1
  let r (s : State) := (advance s).choose_spec.2.choose
  have hr (s : State) : r s ⊆ s.val.pool ∩ Ioi (p s) ∧ (r s).Infinite ∧
      P (insert (p s) s.val.stem) (r s) :=
    (advance s).choose_spec.2.choose_spec
  let next (s : State) : State :=
    ⟨{ stem := insert (p s) s.val.stem
       pool := r s
       subset_base := fun _ hj => s.val.subset_base ((hr s).1 hj).1
       infinite_pool := (hr s).2.1
       stem_below := fun i hi _ hj => by
         rcases Finset.mem_insert.mp hi with rfl | hi
         · exact ((hr s).1 hj).2
         · exact s.val.stem_below i hi _ ((hr s).1 hj).1 }, (hr s).2.2⟩
  let S (n : ℕ) := next^[n] s0
  let m (n : ℕ) := p (S n)
  have hnext (n : ℕ) : S (n + 1) = next (S n) := Function.iterate_succ_apply' _ _ _
  have hpool (n : ℕ) : (S (n + 1)).val.pool = r (S n) := by rw [hnext]
  have hsub (n : ℕ) : (S (n + 1)).val.pool ⊆ (S n).val.pool := by
    rw [hpool]
    exact fun _ hj => ((hr (S n)).1 hj).1
  have hanti : Antitone (fun n => (S n).val.pool) := antitone_nat_of_succ_le hsub
  have hstem (n : ℕ) : (S n).val.stem = (Finset.range n).image m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hnext]
      change insert (m n) (S n).val.stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases heq : j = n
        · exact Or.inl (congrArg m heq)
        · exact Or.inr ⟨j, by omega, rfl⟩
  refine ⟨m, strictMono_nat_of_lt_succ (fun n => ?_), ?_, fun n => ?_⟩
  · have hh := hp (S (n + 1))
    rw [hpool] at hh
    exact ((hr (S n)).1 hh).2
  · rintro _ ⟨n, rfl⟩
    exact (S n).val.subset_base (hp _)
  · rw [← hstem]
    apply hmono _ _ _ _ (S n).prop
    rintro _ ⟨j, hj, rfl⟩
    exact hanti hj (hp (S j))

theorem strictMono_agree_of_range_below {x y : Increasing} {B : ℕ}
    (h : ∀ i < B, i ∈ range x.val ↔ i ∈ range y.val) :
    ∀ k, x.val k < B → y.val k = x.val k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := (h (y.val k) (hlt.trans hk)).mpr (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := x.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (y.property.injective (hey.trans hj))
    · have hm := (h (x.val k) hk).mp (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := y.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (x.property.injective (hey.symm.trans hj))

/-- A finite cut of a fused reservoir fixes every selected label below that cut. -/
theorem ramsey_neighborhood_cut {s : Finset ℕ} {m : ℕ → ℕ} (hm : StrictMono m)
    {x : Increasing} (hx : x ∈ ramseyNeighborhood s (range m)) (n : ℕ) :
    ∃ a ⊆ (Finset.range n).image m,
      x ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n) ∧
      ∀ y ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n),
        ∀ k, x.val k < m n → y.val k = x.val k := by
  classical
  let a := ((Finset.range n).image m).filter (· ∈ range x.val)
  refine ⟨a, Finset.filter_subset _ _, ?_, ?_⟩
  · constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hx.1 hi
      · exact (Finset.mem_filter.mp hi).2
    · intro i hi
      rcases hx.2 hi with hi | ⟨j, rfl⟩
      · exact Or.inl (Finset.mem_union_left _ hi)
      · by_cases hj : j < n
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hi⟩))
        · exact Or.inr ⟨j, Nat.le_of_not_lt hj, rfl⟩
  · intro y hy
    apply strictMono_agree_of_range_below
    intro i hi
    constructor
    · intro hxi
      apply hy.1
      rcases hx.2 hxi with hsi | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ hsi
      · have hj := hm.lt_iff_lt.mp hi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hxi⟩)
    · intro hyi
      rcases hy.2 hyi with hui | ⟨j, hj, rfl⟩
      · rcases Finset.mem_union.mp hui with hsi | hai
        · exact hx.1 hsi
        · exact (Finset.mem_filter.mp hai).2
      · exact ((not_lt_of_ge (hm.monotone hj)) hi).elim

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.RamseyBasics

-- BEGIN COMPLETE MODULE HypersmoothProof.GalvinPrikry
section
                                    

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

def CompletelyRamsey (C : Set Increasing) : Prop :=
  ∀ (s : Finset ℕ) (L : Set ℕ), L.Infinite → Above s L →
    ∃ M ⊆ L, M.Infinite ∧
      (ramseyNeighborhood s M ⊆ C ∨ ramseyNeighborhood s M ⊆ Cᶜ)

def Rejects (C : Set Increasing) (s : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ M ⊆ L, M.Infinite → ¬ ramseyNeighborhood s M ⊆ C

theorem Rejects.mono {C : Set Increasing} {s : Finset ℕ} {L M : Set ℕ}
    (hr : Rejects C s L) (hML : M ⊆ L) : Rejects C s M :=
  fun T hTM => hr T (hTM.trans hML)

theorem resolve_accept_or_reject (C : Set Increasing) (s : Finset ℕ) (L : Set ℕ)
    (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧ (ramseyNeighborhood s M ⊆ C ∨ Rejects C s M) := by
  classical
  by_cases hr : Rejects C s L
  · exact ⟨L, subset_rfl, hL, Or.inr hr⟩
  · simp only [Rejects, not_forall, not_not, exists_prop] at hr
    obtain ⟨M, hML, hM, ha⟩ := hr
    exact ⟨M, hML, hM, Or.inl ha⟩

/-- Rejection propagates to each one-point extension on a common thinned tail. -/
theorem reject_successors {C : Set Increasing} {s : Finset ℕ} {L : Set ℕ}
    (hL : L.Infinite) (hr : Rejects C s L) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ i ∈ M, Rejects C (insert i s) (M ∩ Ioi i) := by
  classical
  let P (n : ℕ) (a : Finset ℕ) (R : Set ℕ) :=
    ∀ i ∈ a, ramseyNeighborhood (insert i s) R ⊆ C ∨ Rejects C (insert i s) R
  obtain ⟨m, hm, hmL, hp⟩ := ramsey_fusion L hL P
    (fun n a R T h hR i hi => (hR i hi).imp
      (fun ha => (ramseyNeighborhood_mono _ h).trans ha) (fun hr => hr.mono h)) (by
    intro n t
    exact thin_finset t.stem
      (fun i R => ramseyNeighborhood (insert i s) R ⊆ C ∨ Rejects C (insert i s) R)
      (fun i R T h hh => hh.imp
        (fun ha => (ramseyNeighborhood_mono _ h).trans ha) (fun hr => hr.mono h))
      t.pool t.infinite_pool (fun i _ R _ hR => resolve_accept_or_reject C (insert i s) R hR))
  have hdecision (j : ℕ) :
      ramseyNeighborhood (insert (m j) s) (m '' Ici (j + 1)) ⊆ C ∨
      Rejects C (insert (m j) s) (m '' Ici (j + 1)) :=
    hp (j + 1) (m j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
  let A := {j | ramseyNeighborhood (insert (m j) s) (m '' Ici (j + 1)) ⊆ C}
  have hA : A.Finite := by
    by_contra hA
    have hAi : A.Infinite := hA
    apply hr (m '' A) (image_subset_range _ _ |>.trans hmL) (hAi.image hm.injective.injOn)
    intro x hx
    have hex : ∃ i, i ∈ range x.val ∧ i ∉ s := by
      by_contra hh
      apply infinite_range_increasing x
      apply (s.finite_toSet).subset
      intro z hz
      by_contra hs
      exact hh ⟨z, hz, hs⟩
    let i := Nat.find hex
    have hi : i ∈ range x.val ∧ i ∉ s := Nat.find_spec hex
    obtain ⟨j, hj, hij⟩ : i ∈ m '' A := (hx.2 hi.1).resolve_left hi.2
    apply hj
    constructor
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact hij ▸ hi.1
      · exact hx.1 hvs
    · intro v hv
      by_cases hs : v ∈ s
      · exact Or.inl (Finset.mem_insert_of_mem hs)
      · obtain ⟨k, hk, rfl⟩ : v ∈ m '' A := (hx.2 hv).resolve_left hs
        have hle : i ≤ m k := Nat.find_min' hex ⟨hv, hs⟩
        rw [← hij] at hle
        by_cases hjk : j = k
        · subst k
          exact Or.inl (Finset.mem_insert_self _ _)
        · have hlt : j < k := by
            have hjle := hm.le_iff_le.mp hle
            omega
          exact Or.inr ⟨k, hlt, rfl⟩
  have hAc : Aᶜ.Infinite := by
    have he : univ \ A = Aᶜ := by ext i; simp
    rw [← he]
    exact infinite_univ.diff hA
  refine ⟨m '' Aᶜ, (image_subset_range _ _).trans hmL,
    hAc.image hm.injective.injOn, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hjr := (hdecision j).resolve_left hj
  apply hjr.mono
  rintro k ⟨⟨l, _, rfl⟩, hlt⟩
  exact ⟨l, hm.lt_iff_lt.mp hlt, rfl⟩

theorem increasing_open_prefix {C : Set Increasing} (hC : IsOpen C) {x : Increasing}
    (hx : x ∈ C) :
    ∃ n : ℕ, ∀ y : Increasing, (∀ k < n, y.val k = x.val k) → y ∈ C := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hC
  obtain ⟨W, ⟨z, n, rfl⟩, hxW, hWU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hx hU
  exact ⟨n, fun y hy => hWU (PiNat.mem_cylinder_iff.mpr (fun k hk =>
    (hy k hk).trans (PiNat.mem_cylinder_iff.mp hxW k hk)))⟩

theorem completelyRamsey_of_isOpen {C : Set Increasing} (hC : IsOpen C) :
    CompletelyRamsey C := by
  classical
  intro s L hL hsL
  obtain ⟨R, hRL, hR, hRdec⟩ := resolve_accept_or_reject C s L hL
  rcases hRdec with hacc | hrej
  · exact ⟨R, hRL, hR, Or.inl hacc⟩
  let P (a : Finset ℕ) (M : Set ℕ) := ∀ b ⊆ a, Rejects C (s ∪ b) M
  obtain ⟨m, hm, hmR, hp⟩ := ramsey_invariant_fusion R hR P
    (by simpa [P] using hrej)
    (fun a M T hM hP b hb => (hP b hb).mono hM) (by
    intro a M hMR hM _ hP
    let Q (b : Finset ℕ) (T : Set ℕ) :=
      ∀ i ∈ T, Rejects C (insert i (s ∪ b)) (T ∩ Ioi i)
    obtain ⟨T, hTM, hT, hQ⟩ := thin_finset a.powerset Q
      (fun b R T h hh i hi => (hh i (h hi)).mono (inter_subset_inter_left _ h))
      M hM (by
        intro b hb T hTM hT
        exact reject_successors hT ((hP b (Finset.mem_powerset.mp hb)).mono hTM))
    obtain ⟨i, hi⟩ := hT.nonempty
    refine ⟨i, hTM hi, T ∩ Ioi i, inter_subset_inter_left _ hTM,
      tail_infinite hT i, fun b hb => ?_⟩
    by_cases hib : i ∈ b
    · have herase : b.erase i ⊆ a := by
        intro j hj
        have hh := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (hb hh.2)).resolve_left hh.1
      have hq := hQ (b.erase i) (Finset.mem_powerset.mpr herase) i hi
      have he : insert i (s ∪ b.erase i) = s ∪ b := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        by_cases hj : j = i
        · subst j; simp [hib]
        · simp [hj]
      exact he ▸ hq
    · have hba : b ⊆ a := fun j hj =>
        (Finset.mem_insert.mp (hb hj)).resolve_left (fun he => hib (he ▸ hj))
      exact (hP b hba).mono (inter_subset_left.trans hTM))
  refine ⟨range m, hmR.trans hRL, infinite_range_of_injective hm.injective, Or.inr ?_⟩
  intro x hx hxC
  obtain ⟨n, hn⟩ := increasing_open_prefix hC hxC
  have hex : ∃ j, x.val n < m j := by
    have hge : ∀ i, i ≤ m i := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        have hlt : m i < m (i + 1) := hm (Nat.lt_succ_self i)
        change i + 1 ≤ m (i + 1)
        omega
    exact ⟨x.val n + 1, by have := hge (x.val n + 1); omega⟩
  obtain ⟨j, hj⟩ := hex
  obtain ⟨a, ha, hxa, hh⟩ := ramsey_neighborhood_cut hm hx j
  apply hp j a ha (m '' Ici j) subset_rfl (image_Ici_infinite hm j)
  intro y hy
  exact hn y (fun k hk => hh y hy k ((x.property hk).trans hj))

theorem CompletelyRamsey.compl {C : Set Increasing} (hC : CompletelyRamsey C) :
    CompletelyRamsey Cᶜ := by
  intro s L hL hsL
  obtain ⟨M, hML, hM, h⟩ := hC s L hL hsL
  exact ⟨M, hML, hM, by simpa only [compl_compl] using h.symm⟩

theorem increasing_index_le (x : Increasing) (k : ℕ) : k ≤ x.val k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : x.val k < x.val (k + 1) := x.property (Nat.lt_succ_self k)
    change k + 1 ≤ x.val (k + 1)
    omega

theorem range_below_of_prefix {x y : Increasing} {B i : ℕ}
    (h : ∀ k < B, y.val k = x.val k) (hi : i < B) :
    i ∈ range y.val ↔ i ∈ range x.val := by
  constructor
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le y k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).symm.trans hk⟩
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le x k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).trans hk⟩

theorem ramsey_cut_transfer {s a : Finset ℕ} {m : ℕ → ℕ} {n : ℕ}
    (hm : StrictMono m) (ha : a ⊆ (Finset.range n).image m)
    {x y : Increasing} (hx : x ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n))
    (hy : y ∈ ramseyNeighborhood s (range m))
    (h : ∀ k < m n, y.val k = x.val k) :
    y ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n) := by
  constructor
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hy.1 hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (ha hi)
      apply (range_below_of_prefix h (hm (Finset.mem_range.mp hj))).mpr
      exact hx.1 (Finset.mem_union_right _ hi)
  · intro i hi
    rcases hy.2 hi with hsi | ⟨j, rfl⟩
    · exact Or.inl (Finset.mem_union_left _ hsi)
    · by_cases hj : j < n
      · rcases hx.2 ((range_below_of_prefix h (hm hj)).mp hi) with hs | ⟨k, hk, he⟩
        · exact Or.inl hs
        · have hh : k = j := hm.injective he
          subst k
          exact (not_lt_of_ge hk hj).elim
      · exact Or.inr ⟨j, Nat.le_of_not_lt hj, rfl⟩

/-- One fusion makes each of countably many completely Ramsey sets depend on a finite cut. -/
theorem ramsey_read_sets (C : ℕ → Set Increasing) (hC : ∀ n, CompletelyRamsey (C n))
    (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hs : Above s L) :
    ∃ M ⊆ L, M.Infinite ∧
      ∀ n, ∃ len : ℕ, ∀ x ∈ ramseyNeighborhood s M, ∀ y ∈ ramseyNeighborhood s M,
        (∀ k < len, y.val k = x.val k) → (x ∈ C n ↔ y ∈ C n) := by
  let Q (n : ℕ) (a : Finset ℕ) (R : Set ℕ) :=
    ramseyNeighborhood a R ⊆ C n ∨ ramseyNeighborhood a R ⊆ (C n)ᶜ
  obtain ⟨m, hm, hmL, hp⟩ := ramsey_fusion_all_stems L hL s Q
    (fun n a R T h hh => hh.imp (fun hc => (ramseyNeighborhood_mono _ h).trans hc)
      (fun hc => (ramseyNeighborhood_mono _ h).trans hc))
    (fun n a R _ hR ha => hC n a R hR ha) hs
  refine ⟨range m, hmL, infinite_range_of_injective hm.injective, fun n => ⟨m n, ?_⟩⟩
  intro x hx y hy h
  obtain ⟨a, ha, hxa, _⟩ := ramsey_neighborhood_cut hm hx n
  have hya := ramsey_cut_transfer hm ha hxa hy h
  rcases hp n a ha with hpos | hneg
  · exact iff_of_true (hpos hxa) (hpos hya)
  · exact iff_of_false (hneg hxa) (hneg hya)

theorem subtype_isOpen_of_prefix {N : Set Increasing} {A : Set N}
    (h : ∀ x ∈ A, ∃ n : ℕ, ∀ y : N, (∀ k < n, y.val.val k = x.val.val k) → y ∈ A) :
    IsOpen A := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  let base : N → (ℕ → ℕ) := fun y => y.val.val
  have hb : Continuous base := continuous_subtype_val.comp continuous_subtype_val
  have ho : IsOpen (base ⁻¹' PiNat.cylinder x.val.val n) :=
    (PiNat.isOpen_cylinder (fun _ => ℕ) _ _).preimage hb
  apply Filter.mem_of_superset (ho.mem_nhds (PiNat.self_mem_cylinder _ _))
  intro y hy
  exact hn y (PiNat.mem_cylinder_iff.mp hy)

theorem completelyRamsey_iUnion (C : ℕ → Set Increasing)
    (hC : ∀ n, CompletelyRamsey (C n)) : CompletelyRamsey (⋃ n, C n) := by
  intro s L hL hs
  obtain ⟨M, hML, hM, hm⟩ := ramsey_read_sets C hC s L hL hs
  let N := ramseyNeighborhood s M
  let A : Set N := {x | x.val ∈ ⋃ n, C n}
  have hAo : IsOpen A := by
    apply subtype_isOpen_of_prefix
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := hm i
    exact ⟨n, fun y hy => Set.mem_iUnion.mpr ⟨i, (hn x x.prop y y.prop hy).mp hi⟩⟩
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp hAo
  obtain ⟨M', hM'M, hM', hdec⟩ := completelyRamsey_of_isOpen hU s M hM (hs.mono hML)
  refine ⟨M', hM'M.trans hML, hM', hdec.imp ?_ ?_⟩
  · intro hh x hx
    let y : N := ⟨x, ramseyNeighborhood_mono s hM'M hx⟩
    have hy : y ∈ Subtype.val ⁻¹' U := hh hx
    simpa only [he] using hy
  · intro hh x hx hxC
    let y : N := ⟨x, ramseyNeighborhood_mono s hM'M hx⟩
    have hy : y ∈ A := hxC
    rw [← he] at hy
    exact hh hx hy

/-- The Galvin–Prikry theorem for the space of increasing natural sequences. -/
theorem galvinPrikry {C : Set Increasing} (hC : MeasurableSet C) :
    CompletelyRamsey C := by
  rw [BorelSpace.measurable_eq (α := Increasing)] at hC
  exact MeasurableSpace.generateFrom_induction {U : Set Increasing | IsOpen U}
    (fun S _ => CompletelyRamsey S)
    (fun _ hU _ => completelyRamsey_of_isOpen hU)
    (completelyRamsey_of_isOpen isOpen_empty)
    (fun _ _ h => h.compl)
    (fun S _ h => completelyRamsey_iUnion S h) C hC

def RamseyCone (L : Set ℕ) : Set Increasing := {x | range x.val ⊆ L}

theorem isClosed_ramseyCone (L : Set ℕ) : IsClosed (RamseyCone L) := by
  have he : RamseyCone L = ⋂ k : ℕ, (fun x : Increasing => x.val k) ⁻¹' L := by
    ext x
    simp [RamseyCone, range_subset_iff]
  rw [he]
  exact isClosed_iInter fun k =>
    (isClosed_discrete _).preimage ((continuous_apply k).comp continuous_subtype_val)

theorem ramseyNeighborhood_empty (L : Set ℕ) :
    ramseyNeighborhood ∅ L = RamseyCone L := by
  ext x
  simp [RamseyCone, ramseyNeighborhood]

theorem ramsey_read_borel_sets {J : Type*} [Countable J] (C : J → Set Increasing)
    (hC : ∀ i, MeasurableSet (C i)) (L : Set ℕ) (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧
      ∀ i, ∃ len : ℕ, ∀ x ∈ RamseyCone M, ∀ y ∈ RamseyCone M,
        (∀ k < len, y.val k = x.val k) → (x ∈ C i ↔ y ∈ C i) := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨L, subset_rfl, hL, fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat J
    obtain ⟨M, hML, hM, he⟩ := ramsey_read_sets (C ∘ f)
      (fun i => galvinPrikry (hC (f i))) ∅ L hL (by simp [Above])
    rw [ramseyNeighborhood_empty] at he
    exact ⟨M, hML, hM, fun i => by obtain ⟨j, rfl⟩ := hf i; exact he j⟩

theorem continuous_of_prefix_locally {Y : Type*} [TopologicalSpace Y] {N : Set Increasing}
    (f : N → Y)
    (hf : ∀ x, ∃ n : ℕ, ∀ y : N, (∀ k < n, y.val.val k = x.val.val k) → f y = f x) :
    Continuous f := by
  apply continuous_def.mpr
  intro A _
  apply subtype_isOpen_of_prefix
  intro x hx
  obtain ⟨n, hn⟩ := hf x
  exact ⟨n, fun y hy => show f y ∈ A from hn y hy ▸ hx⟩

/-- Borel Cantor-valued maps are simultaneously continuous on a closed Ramsey cone. -/
theorem exists_continuousOn_ramseyCone (q : ℕ → Increasing → ℕ → Bool)
    (hq : ∀ n, Measurable (q n)) (L : Set ℕ) (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ n, Continuous (fun x : RamseyCone M => q n x.val) := by
  let C : ℕ × ℕ → Set Increasing := fun ik => {x | q ik.1 x ik.2 = true}
  have hc (ik : ℕ × ℕ) : MeasurableSet (C ik) :=
    ((measurable_pi_apply ik.2).comp (hq ik.1)) (measurableSet_singleton true)
  obtain ⟨M, hML, hM, hcut⟩ := ramsey_read_borel_sets C hc L hL
  refine ⟨M, hML, hM, fun n => continuous_pi fun k => ?_⟩
  apply continuous_of_prefix_locally
  intro x
  obtain ⟨len, hlen⟩ := hcut (n, k)
  refine ⟨len, fun y hy => ?_⟩
  have he : q n x.val k = true ↔ q n y.val k = true := hlen x x.prop y y.prop hy
  cases hx : q n x.val k <;> cases hy : q n y.val k <;> simp_all

theorem ramsey_read_relative_sets {J : Type*} [Countable J] (R : Set ℕ) (hR : R.Infinite)
    (C : J → Set (RamseyCone R)) (hC : ∀ i, MeasurableSet (C i)) :
    ∃ M ⊆ R, M.Infinite ∧
      ∀ i, ∃ len : ℕ, ∀ x y : RamseyCone R, x.val ∈ RamseyCone M →
        y.val ∈ RamseyCone M → (∀ k < len, y.val.val k = x.val.val k) →
        (x ∈ C i ↔ y ∈ C i) := by
  let D (i : J) : Set Increasing := Subtype.val '' C i
  have hd (i : J) : MeasurableSet (D i) :=
    (MeasurableEmbedding.subtype_coe (isClosed_ramseyCone R).measurableSet).measurableSet_image.mpr
      (hC i)
  obtain ⟨M, hMR, hM, h⟩ := ramsey_read_borel_sets D hd R hR
  refine ⟨M, hMR, hM, fun i => ?_⟩
  obtain ⟨len, hlen⟩ := h i
  refine ⟨len, fun x y hx hy hpre => ?_⟩
  have htest := hlen x hx y hy hpre
  simpa only [D, Subtype.coe_injective.mem_set_image] using htest

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.GalvinPrikry

-- BEGIN COMPLETE MODULE HypersmoothProof.Overlap
section
                              
                                
                              
                             
                                                    
                                     
                                          
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples

abbrev IncreasingWord (I : Finset ℕ) (r : ℕ) :=
  {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i ∈ I}

def Overlap {I : Finset ℕ} {r : ℕ} (u v : IncreasingWord I r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

namespace OverlapProof

def oriented {V : Type*} (R : V → V → Prop) (b : Bool) (x y : V) : Prop :=
  if b then R x y else R y x

inductive Walk {V : Type*} (R : V → V → Prop) : List Bool → V → V → Prop
  | nil (x : V) : Walk R [] x x
  | cons {b : Bool} {s : List Bool} {x y z : V} :
      oriented R b x y → Walk R s y z → Walk R (b :: s) x z

variable {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}

theorem Walk.append {s t : List Bool} {x y z : V} (h : Walk R s x y)
    (k : Walk R t y z) : Walk R (s ++ t) x z := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

def inverse (s : List Bool) : List Bool := s.reverse.map (! ·)

theorem Walk.reverse {s : List Bool} {x y : V} (h : Walk R s x y) :
    Walk R (inverse s) y x := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    simp only [inverse, List.reverse_cons, List.map_append, List.map_singleton]
    apply ih.append
    exact .cons (by cases b <;> simpa [oriented] using he) (.nil x)

theorem Walk.map {s : List Bool} {x y : V} (h : Walk R s x y) (f : V → W)
    (hf : ∀ a b, R a b → S (f a) (f b)) : Walk S s (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    apply Walk.cons _ ih
    cases b <;> exact hf _ _ he

theorem Walk.finiteSupport {s : List Bool} {x y : V} (h : Walk R s x y) :
    ∃ (P : Finset V) (hx : x ∈ P) (hy : y ∈ P),
      Walk (fun a b : P => R a.val b.val) s ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  induction h with
  | nil x =>
    exact ⟨{x},by simp,by simp,.nil _⟩
  | @cons b s x y z he h ih =>
    obtain ⟨P,hy,hz,hP⟩ := ih
    let Q := insert x P
    have incl : P ⊆ Q := Finset.subset_insert x P
    let f : P → Q := fun u => ⟨u.val,incl u.property⟩
    have hx : x ∈ Q := Finset.mem_insert_self x P
    have he' : oriented (fun a b : Q => R a.val b.val) b ⟨x,hx⟩ (f ⟨y,hy⟩) := by
      cases b <;> exact he
    exact ⟨Q,hx,incl hz,.cons he' (hP.map f (fun _ _ h => h))⟩

theorem Walk.eq_of_nil {x y : V} (h : Walk R [] x y) : x = y := by
  cases h
  rfl

theorem Walk.exists_middle {b : Bool} {s : List Bool} {x y : V}
    (h : Walk R (b :: s) x y) : ∃ z, oriented R b x z ∧ Walk R s z y := by
  cases h with
  | cons he hw => exact ⟨_,he,hw⟩

def copies (s : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => s ++ copies s n

theorem Walk.repeat {s : List Bool} {x : V} (h : Walk R s x x) (n : ℕ) :
    Walk R (copies s n) x x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact h.append ih

def step (b : Bool) : ℤ := if b then 1 else -1
def total (s : List Bool) : ℤ := (s.map step).sum

theorem total_append (s t : List Bool) : total (s ++ t) = total s + total t := by
  simp [total, List.sum_append]

theorem total_inverse (s : List Bool) : total (inverse s) = -total s := by
  induction s with
  | nil => simp [total, inverse]
  | cons b s ih =>
    have he : inverse (b :: s) = inverse s ++ [!b] := by simp [inverse]
    rw [he, total_append, ih]
    cases b <;> simp [total,step]

theorem total_copies (s : List Bool) (n : ℕ) : total (copies s n) = n * total s := by
  induction n with
  | zero => simp [copies,total]
  | succ n ih => simp [copies,total_append,ih,Int.natCast_succ,Int.add_mul,Int.add_comm]

theorem total_mod_two (s : List Bool) : total s % 2 = (s.length : ℤ) % 2 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (step b + total s) % 2 = ((s.length : ℤ) + 1) % 2
    cases b <;> simp [step] <;> omega

def extendSigns (s : List Bool) (r : ℕ) : List Bool :=
  copies s (r+1) ++ copies (inverse s) r

theorem total_extendSigns (s : List Bool) (r : ℕ) (hs : total s = 1) :
    total (extendSigns s r) = 1 := by
  simp [extendSigns,total_append,total_copies,total_inverse,hs]

def schedule (r : ℕ → ℕ) : ℕ → List Bool
  | 0 => [true]
  | n+1 => extendSigns (schedule r n) (r n)

theorem total_schedule (r : ℕ → ℕ) (n : ℕ) : total (schedule r n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact total_extendSigns _ _ ih

theorem Walk.extend {s : List Bool} {x : V} (h : Walk R s x x) (r : ℕ) :
    Walk R (extendSigns s r) x x :=
  (h.repeat (r+1)).append (h.reverse.repeat r)

theorem Walk.later (r : ℕ → ℕ) {j m : ℕ} (hjm : j ≤ m) {x : V}
    (h : Walk R (schedule r j) x x) : Walk R (schedule r m) x x := by
  induction hjm with
  | refl => exact h
  | @step n _ ih => exact ih.extend (r n)

abbrev IntWord (r : ℕ) := {u : Fin r → ℤ // StrictMono u}

def intOverlap {r : ℕ} (u v : IntWord r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

def window {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) : IntWord r :=
  ⟨fun i => L (p + i.val), fun i j hij => hL (by
    have hi : i.val < j.val := hij
    omega)⟩

theorem window_succ {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) :
    intOverlap (window (r := r) L hL p) (window L hL (p+1)) := by
  constructor
  · intro i j hij
    change L (p + j.val) = L (p + 1 + i.val)
    congr 1
    omega
  · intro i _
    apply hL
    change p + (i.val : ℤ) < p + 1 + i.val
    omega

theorem window_walk {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (s : List Bool) (p : ℤ) :
    Walk (intOverlap (r := r)) s (window L hL p) (window L hL (p + total s)) := by
  induction s generalizing p with
  | nil => simpa [total] using Walk.nil (R := intOverlap) (window (r := r) L hL p)
  | cons b s ih =>
    have he : oriented (intOverlap (r := r)) b (window L hL p) (window L hL (p+step b)) := by
      cases b
      · simpa [oriented,step] using (window_succ (r := r) L hL (p-1))
      · simpa [oriented,step] using (window_succ (r := r) L hL p)
    have hsum : p + step b + total s = p + total (b :: s) := by simp [total]; omega
    rw [← hsum]
    exact Walk.cons he (ih (p+step b))

def shiftedLetters (r : ℕ) (z : ℤ) : ℤ := if z < (r : ℤ)+1 then z-1 else z

theorem strictMono_shiftedLetters (r : ℕ) : StrictMono (shiftedLetters r) := by
  intro x y hxy
  unfold shiftedLetters
  split <;> split <;> omega

theorem new_int_walk (s : List Bool) (r : ℕ) (hs : total s = 1) :
    ∃ x : IntWord r, Walk intOverlap (extendSigns s r) x x := by
  let start : IntWord r := window id strictMono_id 0
  let L := shiftedLetters r
  let hL := strictMono_shiftedLetters r
  have hp : (0 : ℤ) + total (copies s (r+1)) = (r : ℤ)+1 := by simp [total_copies,hs]
  have hq : (r : ℤ)+1 + total (copies (inverse s) r) = 1 := by
    simp [total_copies,total_inverse,hs]
  have switch : window (r := r) id strictMono_id ((r:ℤ)+1) = window L hL ((r:ℤ)+1) := by
    apply Subtype.ext
    funext i
    change (r : ℤ)+1 + i.val = shiftedLetters r ((r : ℤ)+1+i.val)
    unfold shiftedLetters
    rw [if_neg (by omega)]
  have finish : window (r := r) L hL 1 = start := by
    apply Subtype.ext
    funext i
    change shiftedLetters r (1+i.val) = (0:ℤ)+i.val
    unfold shiftedLetters
    rw [if_pos (by have := i.isLt; omega)]
    omega
  have h₁ := window_walk (r := r) id strictMono_id (copies s (r+1)) 0
  have h₂ := window_walk (r := r) L hL (copies (inverse s) r) ((r:ℤ)+1)
  rw [hp,switch] at h₁
  rw [hq,finish] at h₂
  exact ⟨start,h₁.append h₂⟩

theorem increasing_in_reservoir (L : Set ℕ) (hL : L.Infinite) (bound : ℕ) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ n, e n ∈ L ∧ bound < e n := by
  classical
  choose next hn hlt using hL.exists_gt
  let e : ℕ → ℕ := fun n => (next^[n+1]) bound
  have estep (n : ℕ) : e (n+1) = next (e n) := by simp [e, Function.iterate_succ_apply']
  have hmono : StrictMono e := strictMono_nat_of_lt_succ (fun n => by rw [estep]; exact hlt _)
  refine ⟨e,hmono,fun n => ⟨?_,(hlt bound).trans_le (hmono.monotone (Nat.zero_le n))⟩⟩
  simpa [e, Function.iterate_succ_apply'] using hn ((next^[n]) bound)

theorem new_finite_walk (s : List Bool) (r bound : ℕ) (hs : total s = 1) (hr : 0 < r)
    (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : Finset ℕ, (∀ i ∈ I, i ∈ L ∧ bound < i) ∧
      ∃ x : IncreasingWord I r, Walk Overlap (extendSigns s r) x x := by
  classical
  obtain ⟨start,h⟩ := new_int_walk s r hs
  obtain ⟨P,hx,_,hw⟩ := h.finiteSupport
  let letters : Finset ℤ := P.biUnion (fun a => Finset.univ.image a.val)
  have in_letters (a : P) (i : Fin r) : a.val.val i ∈ letters :=
    Finset.mem_biUnion.mpr ⟨a.val,a.property,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hletters : letters.Nonempty := ⟨start.val ⟨0,hr⟩,in_letters ⟨start,hx⟩ ⟨0,hr⟩⟩
  let lo := letters.min' hletters
  obtain ⟨e,he,hE⟩ := increasing_in_reservoir L hL bound
  let φ (z : ℤ) := e (z-lo).toNat
  let I := letters.image φ
  have hφ {z w : ℤ} (hz : z ∈ letters) (hlt : z < w) : φ z < φ w := by
    have hlo : lo ≤ z := letters.min'_le z hz
    apply he
    omega
  let f (a : P) : IncreasingWord I r :=
    ⟨fun i => φ (a.val.val i),fun i j hij => hφ (in_letters a i) (a.val.property hij),
      fun i => Finset.mem_image_of_mem _ (in_letters a i)⟩
  refine ⟨I, ?_,f ⟨start,hx⟩,hw.map f ?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact hE _
  · intro a b hab
    exact ⟨fun i j hij => congrArg φ (hab.1 i j hij),
      fun i hi => hφ (in_letters a i) (hab.2 i hi)⟩

theorem exists_factor_walks (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      ∀ j, ∃ x : IncreasingWord (I j) (r j), Walk Overlap (schedule r (j+1)) x x := by
  classical
  have choices (j b : ℕ) := new_finite_walk (schedule r j) (r j) b (total_schedule r j) (hr j) L hL
  choose A hA roots walks using choices
  have ane (j b : ℕ) : (A j b).Nonempty :=
    ⟨(roots j b).val ⟨0,hr j⟩,(roots j b).property.2 ⟨0,hr j⟩⟩
  let bound : ℕ → ℕ := Nat.rec 0 (fun j b => (A j b).max' (ane j b))
  let I j := A j (bound j)
  have hupper {j i : ℕ} (h : i ∈ I j) : i ≤ bound (j+1) := (I j).le_max' i h
  have hbound (j : ℕ) : bound j < bound (j+1) :=
    (hA j (bound j) _ ((I j).max'_mem (ane j (bound j)))).2
  refine ⟨I,fun j _ hi => (hA j (bound j) _ hi).1, ?_,fun j => ⟨roots j (bound j),walks j (bound j)⟩⟩
  intro j k hjk i hi i' hi'
  exact ((hupper hi).trans ((strictMono_nat_of_lt_succ hbound).monotone hjk)).trans_lt
    (hA k (bound k) _ hi').2

theorem Walk.pi {J : Type*} {X : J → Type*} {R : ∀ j, X j → X j → Prop}
    {s : List Bool} {x y : ∀ j, X j} (h : ∀ j, Walk (R j) s (x j) (y j)) :
    Walk (fun a b => ∀ j, R j (a j) (b j)) s x y := by
  classical
  induction s generalizing x y with
  | nil =>
    have hxy : x = y := funext (fun j => (h j).eq_of_nil)
    subst y
    exact .nil _
  | cons b s ih =>
    have h' (j : J) : ∃ z : X j, oriented (R j) b (x j) z ∧ Walk (R j) s z (y j) :=
      (h j).exists_middle
    choose z he hw using h'
    apply Walk.cons ?_ (ih hw)
    cases b <;> exact he

theorem Walk.color_mod {s : List Bool} {x y : V} (walk : Walk R s x y)
    (c : V → Bool) (h : ∀ a b, R a b → c a ≠ c b) :
    ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 =
      (if c y then (1 : ℤ) else 0) % 2 := by
  induction walk with
  | nil => simp
  | @cons b s x y z he hw ih =>
    have hd : c x ≠ c y := by
      cases b
      · exact (h _ _ he).symm
      · exact h _ _ he
    change ((if c x then (1 : ℤ) else 0) + ((s.length : ℤ)+1)) % 2 = _
    change ((if c y then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at ih
    cases hx : c x <;> cases hy : c y <;> simp [hx,hy] at hd ih ⊢ <;> omega

theorem Walk.monochromatic {s : List Bool} {x : V} (walk : Walk R s x x)
    (hs : total s = 1) (c : V → Bool) : ∃ a b, R a b ∧ c a = c b := by
  classical
  by_contra! h
  have hpar := total_mod_two s
  rw [hs] at hpar
  have hh := walk.color_mod c h
  change ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at hh
  cases hx : c x <;> simp [hx] at hh <;> omega

end OverlapProof

open OverlapProof in
/-- Ordered finite alphabets with monochromatic synchronized overlap edges. -/
theorem exists_overlap_alphabets (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ)
    (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      (∀ j, Nonempty (IncreasingWord (I j) (r j))) ∧
      ∀ m : ℕ, 0 < m → ∀ c : (∀ j : Fin m, IncreasingWord (I j.val) (r j.val)) → Bool,
        ∃ u v, (∀ j, Overlap (u j) (v j)) ∧ c u = c v := by
  classical
  obtain ⟨I,hL,horder,hwalks⟩ := exists_factor_walks r hr L hL
  choose x hx using hwalks
  refine ⟨I,hL,horder,fun j => ⟨x j⟩,fun m _ c => ?_⟩
  have h (j : Fin m) := (hx j.val).later r (Nat.succ_le_of_lt j.isLt)
  exact (Walk.pi h).monochromatic (total_schedule r m) c

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.Overlap

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarBlocks
section
                                    
                               
                                      
                                           

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

theorem siteIndex_lt_diagonalStart_iff (v : ℕ × ℕ) (n : ℕ) :
    siteIndex v < diagonalStart n ↔ v.1 + v.2 < n := by
  rw [← show siteIndex (n,0) = diagonalStart n by simp [siteIndex], siteIndex_lt_iff]
  simp

theorem siteIndex_siteEquiv_symm (k : ℕ) : siteIndex (siteEquiv.symm k) = k :=
  siteEquiv.apply_symm_apply k

def dropIncreasing (n : ℕ) (x : Increasing) : Increasing :=
  ⟨fun k => x.val (n+k), fun _ _ h => x.property (Nat.add_lt_add_left h _)⟩

def prependIncreasing (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, ∀ j, x.val i < y.val j) : Increasing :=
  ⟨fun k => if k < n then x.val k else y.val (k-n), by
    intro i j hij
    by_cases hj : j < n
    · simp [if_pos (hij.trans hj), if_pos hj, x.property hij]
    · by_cases hi : i < n
      · simpa [hi, hj] using h i hi (j-n)
      · simp only [if_neg hi, if_neg hj]
        exact y.property (show i-n < j-n by omega)⟩

theorem prependIncreasing_prefix (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) (hk : k < n) : (prependIncreasing n x y h).val k = x.val k := by
  simp [prependIncreasing, hk]

theorem prependIncreasing_tail (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) : (prependIncreasing n x y h).val (n+k) = y.val k := by
  simp [prependIncreasing]

theorem prependIncreasing_continuous (n : ℕ) (x : Increasing) {L : Set ℕ}
    (h : ∀ i < n, ∀ j ∈ L, x.val i < j) :
    Continuous (fun y : RamseyCone L => prependIncreasing n x y.val
      (fun i hi j => h i hi _ (y.property (mem_range_self j)))) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  by_cases hk : k < n
  · simpa [prependIncreasing, hk] using (continuous_const : Continuous (fun _ : RamseyCone L => x.val k))
  · simpa [prependIncreasing, hk] using
      ((continuous_apply (k-n)).comp (continuous_subtype_val.comp continuous_subtype_val) :
        Continuous (fun y : RamseyCone L => y.val.val (k-n)))

theorem prependIncreasing_cone {L R : Set ℕ} (n : ℕ) (x : RamseyCone L)
    (hRL : R ⊆ L) (h : ∀ i < n, ∀ j ∈ R, x.val.val i < j) :
    ∃ f : RamseyCone R → RamseyCone L, Continuous f ∧
      ∀ y, (f y).val = prependIncreasing n x.val y.val
        (fun i hi j => h i hi _ (y.property (mem_range_self j))) := by
  let g (y : RamseyCone R) :=
    prependIncreasing n x.val y.val (fun i hi j => h i hi _ (y.property (mem_range_self j)))
  have hg (y : RamseyCone R) : g y ∈ RamseyCone L := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < n
    · simpa [g, prependIncreasing, hk] using x.property (mem_range_self k)
    · simpa [g, prependIncreasing, hk] using hRL (y.property (mem_range_self (k-n)))
  exact ⟨fun y => ⟨g y, hg y⟩, (prependIncreasing_continuous n x.val h).subtype_mk _,
    fun _ => rfl⟩

theorem prepend_drop_of_prefix (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, x.val i = y.val i) :
    prependIncreasing n x (dropIncreasing n y)
      (fun i hi j => (h i hi) ▸ y.property (show i < n+j by omega)) = y := by
  apply Subtype.ext
  funext k
  by_cases hk : k < n
  · exact (prependIncreasing_prefix _ _ _ _ _ hk).trans (h k hk)
  · have he : n + (k-n) = k := by omega
    simp [prependIncreasing, dropIncreasing, hk, he]

section BlockProduct

variable (n : ℕ) (I : ℕ → Finset ℕ)

/-- The increasing word of the jth shell after the stem. -/
abbrev BlockWord (j : ℕ) := IncreasingWord (I j) (n+j+1)

abbrev BlockProduct := ∀ j : ℕ, BlockWord n I j

instance (j : ℕ) : Finite (BlockWord n I j) := by
  let f (u : BlockWord n I j) (k : Fin (n+j+1)) : ↥(I j) :=
    ⟨u.val k, u.property.2 k⟩
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  funext k
  exact congrArg Subtype.val (congrFun huv k)

noncomputable def blockSite (k : ℕ) : ℕ × ℕ :=
  siteEquiv.symm (diagonalStart n + k)

theorem blockSite_sum_ge (k : ℕ) : n ≤ (blockSite n k).1 + (blockSite n k).2 := by
  by_contra! h
  have hh := (siteIndex_lt_diagonalStart_iff (blockSite n k) n).mpr h
  rw [blockSite, siteIndex_siteEquiv_symm] at hh
  omega

noncomputable def blockNumber (k : ℕ) : ℕ :=
  (blockSite n k).1 + (blockSite n k).2 - n

noncomputable def blockColumn (k : ℕ) : Fin (n + blockNumber n k + 1) :=
  ⟨(blockSite n k).2, by
    have h := blockSite_sum_ge n k
    unfold blockNumber
    omega⟩

noncomputable def blocksVal (w : BlockProduct n I) (k : ℕ) : ℕ :=
  (w (blockNumber n k)).val (blockColumn n k)

theorem blocksVal_mem (w : BlockProduct n I) (k : ℕ) :
    blocksVal n I w k ∈ I (blockNumber n k) :=
  (w (blockNumber n k)).property.2 _

theorem blockNumber_lt_iff (k m : ℕ) :
    blockNumber n k < m ↔ diagonalStart n + k < diagonalStart (n+m) := by
  rw [← siteIndex_siteEquiv_symm (diagonalStart n+k), siteIndex_lt_diagonalStart_iff]
  have h := blockSite_sum_ge n k
  change blockNumber n k < m ↔ (blockSite n k).1 + (blockSite n k).2 < n+m
  unfold blockNumber
  omega

theorem block_eval_eq (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val = b.val) :
    (w j).val a = (w k).val b := by
  subst k
  exact congrArg _ (Fin.ext hab)

theorem block_eval_lt (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val < b.val) :
    (w j).val a < (w k).val b := by
  subst k
  exact (w j).property.1 hab

theorem blocksVal_on_shell (w : BlockProduct n I) (j i : ℕ) (hi : i < n+j+1) :
    blocksVal n I w (diagonalStart (n+j) + i - diagonalStart n) = (w j).val ⟨i, hi⟩ := by
  let v : ℕ×ℕ := (n+j-i,i)
  have hv0 : v.1 + v.2 = n+j := by dsimp [v]; omega
  have hstart : diagonalStart n ≤ diagonalStart (n+j) + i :=
    le_trans (diagonalStart_strictMono.monotone (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hv : siteIndex v = diagonalStart (n+j)+i := by unfold siteIndex; rw [hv0]
  let k := diagonalStart (n+j) + i - diagonalStart n
  have hs : blockSite n k = v := by
    apply siteIndex_injective
    rw [blockSite, siteIndex_siteEquiv_symm, hv]
    dsimp [k]
    omega
  have hj : blockNumber n k = j := by unfold blockNumber; rw [hs, hv0]; omega
  change (w (blockNumber n k)).val (blockColumn n k) = (w j).val ⟨i, hi⟩
  exact block_eval_eq n I w hj (congrArg Prod.snd hs)

theorem blocksVal_strictMono
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    StrictMono (blocksVal n I w) := by
  intro k l hkl
  have hsite : siteIndex (blockSite n k) < siteIndex (blockSite n l) := by
    simp only [blockSite, siteIndex_siteEquiv_symm]
    omega
  rcases siteIndex_lt_iff.mp hsite with hs | ⟨hs, hcol⟩
  · have h1 := blockSite_sum_ge n k
    have h2 := blockSite_sum_ge n l
    have hl : blockNumber n k < blockNumber n l := by unfold blockNumber; omega
    exact hI _ _ hl _ (blocksVal_mem _ _ _ _) _ (blocksVal_mem _ _ _ _)
  · have he : blockNumber n k = blockNumber n l := by unfold blockNumber; rw [hs]
    exact block_eval_lt n I w he hcol

noncomputable def blockTail
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    Increasing := ⟨blocksVal n I w, blocksVal_strictMono n I hI w⟩

theorem blockTail_continuous
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) :
    Continuous (blockTail n I hI) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact ((continuous_apply (blockColumn n k)).comp continuous_subtype_val).comp (continuous_apply _)

end BlockProduct

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarBlocks

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarFusionStep
section
                                    

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

abbrev BitFamily (L : Set ℕ) := RamseyCone L → ℕ → Bool

def EvenTailAgreement {L : Set ℕ} (h : BitFamily L) : Prop :=
  ∀ x y : RamseyCone L, (∃ n, ∀ k ≥ n, x.val.val k = y.val.val k) →
    ∃ n, ∀ k ≥ n, h x k = h y k

/-- A pair of finite prefixes ending at a shell boundary, with a common reservoir. -/
structure PlanarFusionPair (L : Set ℕ) where
  depth : ℕ
  seeds : Bool → RamseyCone L
  overlap : ∀ n < depth, ∀ j < n,
    (seeds false).val.val (diagonalStart n+j+1) = (seeds true).val.val (diagonalStart n+j)
  pool : Set ℕ
  pool_subset : pool ⊆ L
  pool_infinite : pool.Infinite
  pool_above : ∀ b i, i < diagonalStart depth → ∀ j ∈ pool, (seeds b).val.val i < j

def PlanarFusionPair.Extends {L : Set ℕ} (p : PlanarFusionPair L)
    (x : Bool → RamseyCone L) : Prop :=
  (∀ b k, k < diagonalStart p.depth → (x b).val.val k = (p.seeds b).val.val k) ∧
  (∀ b k, diagonalStart p.depth ≤ k → (x b).val.val k ∈ p.pool)

namespace PlanarFusionPair

variable {L : Set ℕ}

set_option maxHeartbeats 1000000 in
theorem exists_fusion_step (p : PlanarFusionPair L) (h : BitFamily L) (hh : Measurable h)
    (hEven : EvenTailAgreement h) (bound : ℕ) :
    ∃ (q : PlanarFusionPair L) (k : ℕ), p.depth < q.depth ∧ bound < k ∧
      p.Extends q.seeds ∧ q.pool ⊆ p.pool ∧
      ∀ x, q.Extends x → p.Extends x ∧ h (x false) k = h (x true) k := by
  classical
  let cut := diagonalStart p.depth
  have pre' (b : Bool) := prependIncreasing_cone cut (p.seeds b) p.pool_subset (p.pool_above b)
  choose pre hpre hpre_eq using pre'
  let A (n : ℕ) : Set (RamseyCone p.pool) :=
    {x | ∀ k ≥ n, h (pre false x) k = h (pre true x) k}
  let B (b : Bool) (k : ℕ) : Set (RamseyCone p.pool) := {x | h (pre b x) k = true}
  have hbit (b : Bool) (k : ℕ) : Measurable (fun x => h (pre b x) k) :=
    (measurable_pi_apply k).comp (hh.comp (hpre b).measurable)
  have hA (n : ℕ) : MeasurableSet (A n) := by
    let E (k : ℕ) : Set (RamseyCone p.pool) :=
      if n ≤ k then {x | h (pre false x) k = h (pre true x) k} else univ
    have hE : A n = ⋂ k : ℕ, E k := by ext x; simp [A, E]
    rw [hE]
    apply MeasurableSet.iInter
    intro k
    by_cases hk : n ≤ k
    · simpa only [E, if_pos hk] using measurableSet_eq_fun (hbit false k) (hbit true k)
    · simp [E, hk]
  have hB (b : Bool) (k : ℕ) : MeasurableSet (B b k) :=
    hbit b k (measurableSet_singleton true)
  let Tests : ℕ ⊕ (Bool × ℕ) → Set (RamseyCone p.pool) :=
    Sum.elim A (fun bk => B bk.1 bk.2)
  obtain ⟨M, hMp, hM, htests⟩ := ramsey_read_relative_sets p.pool p.pool_infinite Tests
    (fun i => Sum.rec hA (fun bk => hB bk.1 bk.2) i)
  let r (j : ℕ) := p.depth + j + 1
  obtain ⟨I, hIM, horder, hex, hcolor⟩ :=
    exists_overlap_alphabets r (fun j => Nat.succ_pos _) M hM
  let f (w : BlockProduct p.depth I) : RamseyCone M :=
    ⟨blockTail p.depth I horder w, by
      rintro _ ⟨i, rfl⟩
      exact hIM _ (blocksVal_mem p.depth I w i)⟩
  have hf : Continuous f := (blockTail_continuous p.depth I horder).subtype_mk _
  let lift (x : RamseyCone M) : RamseyCone p.pool := ⟨x.val, x.prop.trans hMp⟩
  let V (n : ℕ) : Set (RamseyCone M) := {x | lift x ∈ A n}
  have hVo (n : ℕ) : IsOpen (V n) := by
    apply subtype_isOpen_of_prefix
    intro x hx
    obtain ⟨len, he⟩ := htests (.inl n)
    exact ⟨len, fun y hy => (he (lift x) (lift y) x.prop y.prop hy).mp hx⟩
  have hCover : (univ : Set (BlockProduct p.depth I)) ⊆ ⋃ n : ℕ, f ⁻¹' V n := by
    intro w _
    have he : ∃ n, ∀ k ≥ n, (pre false (lift (f w))).val.val k =
        (pre true (lift (f w))).val.val k := by
      refine ⟨cut, fun k hk => ?_⟩
      have hkk : cut + (k-cut) = k := by omega
      rw [← hkk, hpre_eq, hpre_eq, prependIncreasing_tail, prependIncreasing_tail]
    obtain ⟨n, hn⟩ := hEven _ _ he
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun n => f ⁻¹' V n)
    (fun n => (hVo n).preimage hf) hCover
  let k := max bound (J.sup id) + 1
  have hFresh : bound < k := by dsimp [k]; omega
  have hAgree (w : BlockProduct p.depth I) : h (pre false (lift (f w))) k =
      h (pre true (lift (f w))) k := by
    have hw := hJ (show w ∈ (univ : Set (BlockProduct p.depth I)) from mem_univ _)
    rw [mem_iUnion] at hw
    obtain ⟨j, hj⟩ := hw
    rw [mem_iUnion] at hj
    obtain ⟨hjJ, hj⟩ := hj
    have hle : j ≤ J.sup id := Finset.le_sup (f := id) hjJ
    exact hj k (by dsimp [k]; omega)
  choose len hlen using fun b : Bool => htests (.inr (b,k))
  let m := max (len false) (len true)+1
  have hm : 0 < m := Nat.succ_pos _
  have hLen (b : Bool) : len b ≤ m := by cases b <;> simp [m] <;> omega
  have hCut (i : ℕ) (hi : i < m) : cut+i < diagonalStart (p.depth+m) := by
    have hgap (n a : ℕ) : diagonalStart n + a ≤ diagonalStart (n+a) := by
      induction a with
      | zero => simp
      | succ a ih =>
        change diagonalStart n + (a+1) ≤ diagonalStart (n+(a+1))
        rw [show n+(a+1) = (n+a)+1 by omega, diagonalStart_succ]
        omega
    exact (Nat.add_lt_add_left hi _).trans_le (hgap p.depth m)
  let complete (u : ∀ j : Fin m, BlockWord p.depth I j.val) : BlockProduct p.depth I :=
    fun j => if hj : j < m then u ⟨j,hj⟩ else (hex j).some
  have hcomplete (u : ∀ j : Fin m, BlockWord p.depth I j.val) (j : Fin m) :
      complete u j.val = u j := by simp [complete, j.isLt]
  let c (u : ∀ j : Fin m, BlockWord p.depth I j.val) :=
    h (pre false (lift (f (complete u)))) k
  obtain ⟨u, v, hoverlap, hSame⟩ := hcolor m hm c
  let side (b : Bool) : ∀ j : Fin m, BlockWord p.depth I j.val := if b then v else u
  let U (b : Bool) := complete (side b)
  let nextSeed (b : Bool) := pre b (lift (f (U b)))
  have hnextSeed (b : Bool) :
      (nextSeed b).val = prependIncreasing cut (p.seeds b).val (blockTail p.depth I horder (U b))
        (fun i hi j => p.pool_above b i hi _
          (hMp (hIM (blockNumber p.depth j) (blocksVal_mem p.depth I (U b) j)))) :=
    hpre_eq b _
  have hseedPrefix (b : Bool) (i : ℕ) (hi : i < cut) :
      (nextSeed b).val.val i = (p.seeds b).val.val i := by
    rw [hnextSeed, prependIncreasing_prefix _ _ _ _ _ hi]
  have hseedTail (b : Bool) (i : ℕ) :
      (nextSeed b).val.val (cut+i) = blocksVal p.depth I (U b) i := by
    rw [hnextSeed, prependIncreasing_tail]
    rfl
  have hbase (b : Bool) (i : ℕ) (hi : cut ≤ i) : (nextSeed b).val.val i ∈ M := by
    rw [← show cut + (i-cut) = i by omega, hseedTail]
    exact hIM _ (blocksVal_mem _ _ _ _)
  have hblock (b : Bool) (j : Fin m) (i : ℕ) (hi : i < p.depth+j.val+1) :
      (nextSeed b).val.val (diagonalStart (p.depth+j.val)+i) = (side b j).val ⟨i,hi⟩ := by
    have hle : cut ≤ diagonalStart (p.depth+j.val)+i :=
      le_trans (diagonalStart_strictMono.monotone (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    rw [← show cut+(diagonalStart (p.depth+j.val)+i-cut) = diagonalStart (p.depth+j.val)+i by omega,
      hseedTail, blocksVal_on_shell]
    exact congrArg (fun z : BlockWord p.depth I j.val => z.val ⟨i,hi⟩) (hcomplete (side b) j)
  have hIne : (I (m-1)).Nonempty := by
    obtain ⟨z⟩ := hex (m-1)
    exact ⟨z.val ⟨0,Nat.succ_pos _⟩, z.property.2 _⟩
  let top := (I (m-1)).max' hIne
  have htop (j a : ℕ) (hj : j < m) (ha : a ∈ I j) : a ≤ top := by
    by_cases he : j = m-1
    · subst j
      exact Finset.le_max' _ _ ha
    · exact (horder j (m-1) (by omega) a ha _ (Finset.max'_mem _ hIne)).le
  let q : PlanarFusionPair L :=
    { depth := p.depth + m
      seeds := nextSeed
      overlap := by
        intro n hn j hj
        by_cases hold : n < p.depth
        · have hidx : diagonalStart n+j+1 < cut := by
            have hb := diagonalStart_strictMono.monotone (show n+1 ≤ p.depth by omega)
            rw [diagonalStart_succ] at hb
            omega
          rw [hseedPrefix false _ hidx, hseedPrefix true _ (by omega)]
          exact p.overlap n hold j hj
        · let t : Fin m := ⟨n-p.depth, by omega⟩
          have ht : p.depth+t.val = n := by dsimp [t]; omega
          have hi₁ : j+1 < p.depth+t.val+1 := by omega
          have hi₂ : j < p.depth+t.val+1 := by omega
          have h₁ := hblock false t (j+1) hi₁
          have h₂ := hblock true t j hi₂
          have he₁ : diagonalStart (p.depth+t.val)+(j+1) = diagonalStart n+j+1 := by
            rw [ht]; omega
          have he₂ : diagonalStart (p.depth+t.val)+j = diagonalStart n+j := by rw [ht]
          rw [← he₁, ← he₂, h₁, h₂]
          exact (hoverlap t).1 ⟨j,hi₂⟩ ⟨j+1,hi₁⟩ rfl
      pool := M ∩ Ioi top
      pool_subset := inter_subset_left.trans (hMp.trans p.pool_subset)
      pool_infinite := tail_infinite hM top
      pool_above := by
        intro b i hi a ha
        by_cases hprei : i < cut
        · rw [hseedPrefix b i hprei]
          exact p.pool_above b i hprei a (hMp ha.1)
        · have he : cut+(i-cut)=i := by omega
          have hj : blockNumber p.depth (i-cut) < m :=
            (blockNumber_lt_iff p.depth (i-cut) m).mpr (by
              change cut+(i-cut) < diagonalStart (p.depth+m)
              rw [he]
              exact hi)
          rw [← he, hseedTail]
          exact (htop _ _ hj (blocksVal_mem _ _ _ _)).trans_lt ha.2 }
  have hdepth : p.depth < q.depth := by dsimp [q]; omega
  have hCutMono : cut ≤ diagonalStart q.depth := diagonalStart_strictMono.monotone hdepth.le
  have hpq : p.Extends q.seeds := ⟨hseedPrefix, fun b i hi => hMp (hbase b i hi)⟩
  have hsubset : q.pool ⊆ p.pool := inter_subset_left.trans hMp
  refine ⟨q,k,hdepth,hFresh,hpq,hsubset, fun x hx => ⟨?_,?_⟩⟩
  · refine ⟨fun b i hi => (hx.1 b i (hi.trans_le hCutMono)).trans (hseedPrefix b i hi), ?_⟩
    intro b i hi
    by_cases hqi : i < diagonalStart q.depth
    · rw [hx.1 b i hqi]
      exact hMp (hbase b i hi)
    · exact hsubset (hx.2 b i (Nat.le_of_not_lt hqi))
  · have recover (b : Bool) : h (x b) k = h (nextSeed b) k := by
      have hDrop (i : ℕ) : (dropIncreasing cut (x b).val).val i ∈ M := by
        change (x b).val.val (cut+i) ∈ M
        by_cases hi : cut+i < diagonalStart q.depth
        · rw [hx.1 b _ hi]
          exact hbase b _ (Nat.le_add_right _ _)
        · exact (hx.2 b _ (Nat.le_of_not_lt hi)).1
      let y : RamseyCone M := ⟨dropIncreasing cut (x b).val, by
        rintro _ ⟨i,rfl⟩; exact hDrop i⟩
      have hyPrefix : ∀ i < len b, (lift y).val.val i = (lift (f (U b))).val.val i := by
        intro i hi
        have hxpre := hx.1 b (cut+i) (hCut i (hi.trans_le (hLen b)))
        rw [hseedTail] at hxpre
        exact hxpre
      have he : pre b (lift y) = x b := by
        apply Subtype.ext
        rw [hpre_eq]
        exact prepend_drop_of_prefix cut _ _
          (fun i hi => ((hx.1 b i (hi.trans_le hCutMono)).trans (hseedPrefix b i hi)).symm)
      have htest := hlen b (lift (f (U b))) (lift y) (f (U b)).prop y.prop hyPrefix
      change (h (nextSeed b) k = true) ↔ (h (pre b (lift y)) k = true) at htest
      rw [he] at htest
      cases h₁ : h (x b) k <;> cases h₂ : h (nextSeed b) k <;> simp [h₁,h₂] at htest ⊢
    rw [recover false, recover true]
    exact hSame.trans (hAgree (complete v))

end PlanarFusionPair

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarFusionStep

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarFusion
section
                                        

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples

/-- The chosen shell words have both global overlap and arbitrarily late agreeing bits. -/
theorem planar_fusion {L : Set ℕ} (hL : L.Infinite) (h : BitFamily L)
    (hh : Measurable h) (hEven : EvenTailAgreement h) :
    ∃ x y : RamseyCone L,
      (∀ n j, j < n → x.val.val (diagonalStart n+j+1) = y.val.val (diagonalStart n+j)) ∧
      ∀ a, ∃ k ≥ a, h x k = h y k := by
  classical
  let z : RamseyCone L := ⟨enumerateIncreasing L hL, by simp [RamseyCone]⟩
  let first : PlanarFusionPair L :=
    { depth := 0
      seeds := fun _ => z
      overlap := by simp
      pool := L
      pool_subset := subset_rfl
      pool_infinite := hL
      pool_above := by simp [diagonalStart] }
  have step (s : PlanarFusionPair L × ℕ) :=
    s.1.exists_fusion_step h hh hEven s.2
  let next (s : PlanarFusionPair L × ℕ) : PlanarFusionPair L × ℕ :=
    ⟨(step s).choose, (step s).choose_spec.choose⟩
  let S (n : ℕ) := next^[n] (first, 0)
  let P (n : ℕ) := (S n).1
  let k (n : ℕ) := (S n).2
  have hnext (n : ℕ) : S (n+1) = next (S n) := Function.iterate_succ_apply' _ _ _
  have hstep (n : ℕ) :
      (P n).depth < (P (n+1)).depth ∧ k n < k (n+1) ∧
      (P n).Extends (P (n+1)).seeds ∧ (P (n+1)).pool ⊆ (P n).pool ∧
      ∀ x, (P (n+1)).Extends x →
        (P n).Extends x ∧ h (x false) (k (n+1)) = h (x true) (k (n+1)) := by
    dsimp only [P, k]
    rw [hnext]
    exact (step (S n)).choose_spec.choose_spec
  have hDepth := strictMono_nat_of_lt_succ (fun n => (hstep n).1)
  have hKmono := strictMono_nat_of_lt_succ (fun n => (hstep n).2.1)
  have hDepthGe (n : ℕ) : n ≤ (P n).depth :=
    increasing_index_le ⟨fun j => (P j).depth, hDepth⟩ n
  have hKge (n : ℕ) : n ≤ k n := increasing_index_le ⟨k, hKmono⟩ n
  have hCut (i : ℕ) : i < diagonalStart (P (i+1)).depth :=
    (Nat.lt_succ_self i).trans_le ((hDepthGe (i+1)).trans (diagonalStart_ge _))
  have hSeed (n m : ℕ) (hnm : n ≤ m) (b : Bool) (i : ℕ)
      (hi : i < diagonalStart (P n).depth) :
      ((P m).seeds b).val.val i = ((P n).seeds b).val.val i := by
    refine Nat.le_induction rfl (fun j hj hprev => ?_) m hnm
    have hjcut := diagonalStart_strictMono.monotone (hDepth.monotone hj)
    exact (((hstep j).2.2.1).1 b i (hi.trans_le hjcut)).trans hprev
  let u (b : Bool) (i : ℕ) := ((P (i+1)).seeds b).val.val i
  have hSeedEq (n : ℕ) (b : Bool) (i : ℕ) (hi : i < diagonalStart (P n).depth) :
      u b i = ((P n).seeds b).val.val i := by
    let m := max (i+1) n
    exact (hSeed (i+1) m (le_max_left _ _) b i (hCut i)).symm.trans
      (hSeed n m (le_max_right _ _) b i hi)
  have hu (b : Bool) : StrictMono (u b) := by
    intro i j hij
    rw [hSeedEq _ _ i (hij.trans (hCut j)), hSeedEq _ _ j (hCut j)]
    exact ((P (j+1)).seeds b).val.property hij
  let x (b : Bool) : RamseyCone L := ⟨⟨u b,hu b⟩, by
    rintro _ ⟨i,rfl⟩
    exact ((P (i+1)).seeds b).prop (mem_range_self i)⟩
  have hRestricts (n m : ℕ) (hnm : n ≤ m) (y : Bool → RamseyCone L) :
      (P m).Extends y → (P n).Extends y := by
    refine Nat.le_induction id (fun j hj hprev hcur => ?_) m hnm
    exact hprev ((hstep j).2.2.2.2 y hcur).1
  have hX (n : ℕ) : (P n).Extends x := by
    refine ⟨hSeedEq n, ?_⟩
    intro b i hi
    let m := max n (i+1)
    have him : i < diagonalStart (P (m+1)).depth :=
      (hCut i).trans_le (diagonalStart_strictMono.monotone
        (hDepth.monotone ((le_max_right _ _).trans (Nat.le_succ m))))
    change u b i ∈ (P n).pool
    rw [hSeedEq _ _ _ him]
    exact (hRestricts n m (le_max_left _ _) _ ((hstep m).2.2.1)).2 b i hi
  refine ⟨x false,x true, ?_, ?_⟩
  · intro n j hj
    have hn : n < (P (n+1)).depth := (Nat.lt_succ_self n).trans_le (hDepthGe _)
    have hidx : diagonalStart n + j + 1 < diagonalStart (P (n+1)).depth := by
      have hh := diagonalStart_strictMono.monotone (Nat.succ_le_of_lt hn)
      rw [diagonalStart_succ] at hh
      omega
    change u false _ = u true _
    rw [hSeedEq (n+1) false _ hidx, hSeedEq (n+1) true _ (by omega)]
    exact (P (n+1)).overlap n hn j hj
  · intro a
    exact ⟨k (a+1), (Nat.le_succ a).trans (hKge (a+1)),
      ((hstep a).2.2.2.2 x (hX (a+1))).2⟩

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarFusion

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarProper
section
                                      
                                                      
                                     

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

theorem isClosed_increasing : IsClosed {s : ℕ → ℕ | StrictMono s} := by
  have heq : {s : ℕ → ℕ | StrictMono s} = ⋂ n : ℕ, {s | s n < s (n+1)} := by
    ext s
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h n => h (Nat.lt_succ_self n), strictMono_nat_of_lt_succ⟩
  rw [heq]
  apply isClosed_iInter
  intro n
  let f : (ℕ → ℕ) → ℕ × ℕ := fun s => (s n,s (n+1))
  have hf : Continuous f := (continuous_apply n).prodMk (continuous_apply (n+1))
  change IsClosed (f ⁻¹' {p : ℕ × ℕ | p.1 < p.2})
  exact (isClosed_discrete _).preimage hf

theorem continuous_increasingShift (a : ℕ × ℕ) : Continuous (increasingShift a) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (continuous_apply (siteIndex (siteEquiv.symm n + a))).comp continuous_subtype_val

theorem isProperMap_increasingShift (a : ℕ × ℕ) : IsProperMap (increasingShift a) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_increasingShift a, ?_⟩
  intro K hK
  have hb (n : ℕ) : BddAbove ((fun x : Increasing => x.val (siteIndex (n,0))) '' K) :=
    hK.bddAbove_image ((continuous_apply (siteIndex (n,0))).comp continuous_subtype_val).continuousOn
  choose M hM using hb
  let B : Set (ℕ → ℕ) := {s | ∀ n, s n ≤ M n}
  have hB : IsCompact B :=
    isCompact_pi_infinite (s := fun n => Iic (M n)) fun n => (Set.finite_Iic (M n)).isCompact
  have hsub : IsProperMap (Subtype.val : Increasing → ℕ → ℕ) :=
    (IsClosedEmbedding.subtypeVal isClosed_increasing).isProperMap
  apply (hsub.isCompact_preimage hB).of_isClosed_subset
    (hK.isClosed.preimage (continuous_increasingShift a))
  intro x hx n
  have hbound : (increasingShift a x).val (siteIndex (n,0)) ≤ M n :=
    hM n (mem_image_of_mem _ hx)
  change planarLabel (increasingShift a x) (n,0) ≤ M n at hbound
  rw [planarLabel_increasingShift] at hbound
  apply le_trans (x.property.monotone ?_) hbound
  change n ≤ diagonalStart ((n + a.1)+(0 + a.2)) + (0+a.2)
  have hbnd := diagonalStart_ge ((n + a.1)+(0 + a.2))
  omega

theorem isClosed_shiftChart_projection {C : Set Increasing} (hC : IsClosed C)
    (a b : ℕ × ℕ) {P : Set (C × C)} (hP : IsClosed P) :
    IsClosed {x : C | ∃ y : C, (x,y) ∈ P ∧ increasingShift a x.val = increasingShift b y.val} := by
  let f : C × C → C × Increasing := Prod.map id (increasingShift b ∘ Subtype.val)
  let g : C → C × Increasing := fun x => (x, increasingShift a x.val)
  have hf : IsProperMap f := isProperMap_id.prodMap
    ((isProperMap_increasingShift b).comp (IsClosedEmbedding.subtypeVal hC).isProperMap)
  have hg : Continuous g := continuous_id.prodMk ((continuous_increasingShift a).comp continuous_subtype_val)
  have heq : {x : C | ∃ y : C, (x,y) ∈ P ∧ increasingShift a x.val = increasingShift b y.val} =
      g ⁻¹' (f '' P) := by
    ext x
    constructor
    · rintro ⟨y, hy, hEq⟩
      exact ⟨(x,y), hy, Prod.ext rfl hEq.symm⟩
    · rintro ⟨⟨w,y⟩, hw, he⟩
      have hwx : w = x := congrArg Prod.fst he
      subst w
      exact ⟨y, hw, (congrArg Prod.snd he).symm⟩
  rw [heq]
  exact (hf.isClosedMap P hP).preimage hg

theorem increasingShift_eq_iff (a b : ℕ × ℕ) (s t : Increasing) :
    increasingShift a s = increasingShift b t ↔
      ∀ v, planarLabel s (v+a) = planarLabel t (v+b) := by
  constructor
  · intro h v
    simpa only [planarLabel_increasingShift] using congrArg (fun r => planarLabel r v) h
  · intro h
    apply planarLabel_injective
    funext v
    simpa only [planarLabel_increasingShift] using h v

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarProper

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarSelector
section
                                    
                                   
                            

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace HypersmoothCounterexamples

variable {C : Set Increasing}

/-- A prefix is viable when it extends to a member of the same classifier fiber. -/
def PrefixViable (q : C → ℕ → Bool) {n : ℕ} (p : Fin n → ℕ) (x : C) : Prop :=
  ∃ y : C, q y = q x ∧ ∀ i : Fin n, y.val.val i = p i

theorem measurableSet_prefixViable (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val) {n : ℕ} (p : Fin n → ℕ) :
    MeasurableSet {x : C | PrefixViable q p x} := by
  let P : Set (C × C) := {z | q z.2 = q z.1 ∧ ∀ i : Fin n, z.2.val.val i = p i}
  have hP : IsClosed P := by
    let hp (i : Fin n) : (C × C) → ℕ := fun z => z.2.val.val i
    have hc (i : Fin n) : Continuous (hp i) := (continuous_apply (i : ℕ)).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have heq : P = {z : C × C | q z.2 = q z.1} ∩ ⋂ i : Fin n, {z | hp i z = p i} := by
      ext z
      simp [P,hp]
    rw [heq]
    exact (isClosed_eq (hq.comp continuous_snd) (hq.comp continuous_fst)).inter
      (isClosed_iInter fun i => isClosed_eq (hc i) continuous_const)
  let D (a b : ℕ×ℕ) : Set C :=
    {x | ∃ y : C, (x,y) ∈ P ∧ increasingShift a x.val = increasingShift b y.val}
  have hD (a b : ℕ×ℕ) : IsClosed (D a b) := isClosed_shiftChart_projection hC a b hP
  have heq : {x : C | PrefixViable q p x} = ⋃ a : ℕ×ℕ, ⋃ b : ℕ×ℕ, D a b := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨y,hy,hpref⟩
      obtain ⟨a,b,hab⟩ := hsub x y hy.symm
      exact ⟨a,b,y,⟨hy,hpref⟩,(increasingShift_eq_iff a b x.val y.val).mpr hab⟩
    · rintro ⟨a,b,y,⟨hy,hpref⟩,_⟩
      exact ⟨y,hy,hpref⟩
  rw [heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => (hD a b).measurableSet

theorem prefixViable_extend {q : C → ℕ → Bool} {x : C} {n : ℕ} {p : Fin n → ℕ}
    (hp : PrefixViable q p x) : ∃ d : ℕ, PrefixViable q (Fin.snoc p d) x := by
  obtain ⟨y,hy,hpref⟩ := hp
  refine ⟨y.val.val n,y,hy,fun i => ?_⟩
  refine Fin.lastCases (motive := fun i =>
    y.val.val ↑i = (Fin.snoc p (y.val.val n) : Fin (n+1) → ℕ) i) ?_ ?_ i
  · simp
  · intro j
    simpa using hpref j

def viableNext {q : C → ℕ → Bool} {x : C} {n : ℕ} {p : Fin n → ℕ}
    (hp : PrefixViable q p x) : ℕ := by
  classical
  exact Nat.find (prefixViable_extend hp)

/-- Beginning with the empty viable prefix, keep the least viable next digit. -/
def canonicalPrefixes (q : C → ℕ → Bool) (x : C) :
    (n : ℕ) → {p : Fin n → ℕ // PrefixViable q p x}
  | 0 => ⟨fun _ => 0, x, rfl, fun i => Fin.elim0 i⟩
  | n+1 => by
    classical
    let p := canonicalPrefixes q x n
    refine ⟨Fin.snoc p.val (viableNext p.property), ?_⟩
    exact Nat.find_spec (prefixViable_extend p.property)

theorem canonicalPrefixes_succ (q : C → ℕ → Bool) (x : C) (n : ℕ) :
    (canonicalPrefixes q x (n+1)).val =
      Fin.snoc (canonicalPrefixes q x n).val
        (viableNext (canonicalPrefixes q x n).property) := by
  rfl

@[simp] theorem canonicalPrefixes_castSucc (q : C → ℕ → Bool) (x : C) (n : ℕ) (i : Fin n) :
    (canonicalPrefixes q x (n+1)).val i.castSucc = (canonicalPrefixes q x n).val i := by
  rw [canonicalPrefixes_succ, Fin.snoc_castSucc]

def canonicalSeq (q : C → ℕ → Bool) (x : C) (n : ℕ) : ℕ :=
  (canonicalPrefixes q x (n+1)).val (Fin.last n)

theorem canonicalPrefixes_eval (q : C → ℕ → Bool) (x : C) (n : ℕ) (i : Fin n) :
    (canonicalPrefixes q x n).val i = canonicalSeq q x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases (motive := fun i =>
      (canonicalPrefixes q x (n+1)).val i = canonicalSeq q x i) ?_ ?_ i
    · rfl
    · intro j
      rw [canonicalPrefixes_castSucc]
      exact ih j

theorem canonicalSeq_strictMono (q : C → ℕ → Bool) (x : C) : StrictMono (canonicalSeq q x) := by
  intro i j hij
  obtain ⟨y,_,hy⟩ := (canonicalPrefixes q x (j+1)).property
  have hi : y.val.val i = canonicalSeq q x i := (hy (⟨i, by omega⟩ : Fin (j+1))).trans
    (canonicalPrefixes_eval q x (j+1) ⟨i,by omega⟩)
  have hj : y.val.val j = canonicalSeq q x j :=
    (hy (Fin.last j)).trans (canonicalPrefixes_eval q x (j+1) (Fin.last j))
  rw [← hi,← hj]
  exact y.val.property hij

def canonicalEnumeration (q : C → ℕ → Bool) (x : C) : Increasing :=
  ⟨canonicalSeq q x, canonicalSeq_strictMono q x⟩

def prefixWitness (q : C → ℕ → Bool) (x : C) (n : ℕ) : C :=
  (canonicalPrefixes q x n).property.choose

theorem prefixWitness_q (q : C → ℕ → Bool) (x : C) (n : ℕ) :
    q (prefixWitness q x n) = q x := (canonicalPrefixes q x n).property.choose_spec.1

theorem prefixWitness_eval (q : C → ℕ → Bool) (x : C) (n : ℕ) (i : Fin n) :
    (prefixWitness q x n).val.val i = canonicalSeq q x i :=
  ((canonicalPrefixes q x n).property.choose_spec.2 i).trans (canonicalPrefixes_eval q x n i)

theorem tendsto_prefixWitness (q : C → ℕ → Bool) (x : C) :
    Tendsto (fun n => (prefixWitness q x n).val) atTop (𝓝 (canonicalEnumeration q x)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (prefixWitness_eval q x n ⟨i,hn⟩).symm

theorem canonicalEnumeration_mem (hC : IsClosed C) (q : C → ℕ → Bool) (x : C) :
    canonicalEnumeration q x ∈ C :=
  hC.mem_of_tendsto (tendsto_prefixWitness q x) (Eventually.of_forall fun n => (prefixWitness q x n).property)

def canonicalSelector (hC : IsClosed C) (q : C → ℕ → Bool) (x : C) : C :=
  ⟨canonicalEnumeration q x, canonicalEnumeration_mem hC q x⟩

theorem canonicalSelector_q (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q) (x : C) :
    q (canonicalSelector hC q x) = q x := by
  have hlim : Tendsto (prefixWitness q x) atTop (𝓝 (canonicalSelector hC q x)) :=
    tendsto_subtype_rng.mpr (tendsto_prefixWitness q x)
  exact (isClosed_eq hq continuous_const).mem_of_tendsto hlim
    (Eventually.of_forall fun n => prefixWitness_q q x n)

theorem canonicalPrefixes_eq (q : C → ℕ → Bool) {x y : C} (hxy : q x = q y) (n : ℕ) :
    (canonicalPrefixes q x n).val = (canonicalPrefixes q y n).val := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [canonicalPrefixes_succ, canonicalPrefixes_succ]
    have hfind : viableNext (canonicalPrefixes q x n).property =
        viableNext (canonicalPrefixes q y n).property := by
      unfold viableNext
      apply Nat.find_congr'
      intro m
      simp only [PrefixViable, hxy, ih]
    rw [hfind, ih]

theorem canonicalSelector_eq (hC : IsClosed C) (q : C → ℕ → Bool) {x y : C} (hxy : q x = q y) :
    canonicalSelector hC q x = canonicalSelector hC q y := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  exact congrFun (canonicalPrefixes_eq q hxy (n+1)) (Fin.last n)

theorem measurableSet_prefixViable_snoc (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val)
    {n : ℕ} {P : C → (Fin n → ℕ)} (hP : Measurable P) (d : ℕ) :
    MeasurableSet {x : C | PrefixViable q (Fin.snoc (P x) d) x} := by
  have heq : {x : C | PrefixViable q (Fin.snoc (P x) d) x} =
      ⋃ p : Fin n → ℕ, {x : C | P x = p} ∩ {x : C | PrefixViable q (Fin.snoc p d) x} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨P x,rfl,h⟩, by rintro ⟨p,hp,h⟩; simpa only [hp] using h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun p => (hP (measurableSet_singleton p)).inter
    (measurableSet_prefixViable hC hq hsub (Fin.snoc p d))

theorem measurable_canonicalPrefixes (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val) (n : ℕ) :
    Measurable (fun x : C => (canonicalPrefixes q x n).val) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let g (x : C) := viableNext (canonicalPrefixes q x n).property
    have hg : Measurable g := by
      apply measurable_to_countable'
      intro d
      have heq : g ⁻¹' {d} =
          {x : C | PrefixViable q (Fin.snoc (canonicalPrefixes q x n).val d) x} ∩
          ⋂ k : ℕ, ⋂ _ : k < d,
            {x : C | PrefixViable q (Fin.snoc (canonicalPrefixes q x n).val k) x}ᶜ := by
        ext x
        simp only [g,viableNext,mem_preimage,mem_singleton_iff,Nat.find_eq_iff,mem_inter_iff,
          mem_iInter,mem_compl_iff,mem_setOf_eq]
      rw [heq]
      exact (measurableSet_prefixViable_snoc hC hq hsub ih d).inter
        (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ : k < d =>
          (measurableSet_prefixViable_snoc hC hq hsub ih k).compl)
    apply measurable_pi_lambda
    intro i
    refine Fin.lastCases (motive := fun i => Measurable
      (fun x : C => (canonicalPrefixes q x (n+1)).val i)) ?_ ?_ i
    · simpa only [canonicalPrefixes_succ, Fin.snoc_last] using hg
    · intro j
      simpa only [canonicalPrefixes_castSucc] using (measurable_pi_apply j).comp ih

theorem measurable_canonicalSelector (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val) :
    Measurable (canonicalSelector hC q) := by
  apply Measurable.subtype_mk
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply (Fin.last i)).comp (measurable_canonicalPrefixes hC hq hsub (i+1))

end HypersmoothCounterexamples

end
end
-- END COMPLETE MODULE HypersmoothProof.PlanarSelector

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarParity
section
                                      

set_option autoImplicit false
noncomputable section

open Set

namespace HypersmoothCounterexamples

theorem planar_witness_balance {s t : Increasing} {a b a' b' : ℕ × ℕ}
    (h : ∀ v, planarLabel s (v+a) = planarLabel t (v+b))
    (h' : ∀ v, planarLabel s (v+a') = planarLabel t (v+b')) :
    a+b' = a'+b := by
  apply planarLabel_free s
  funext v
  change planarLabel s (v+(a+b')) = planarLabel s (v+(a'+b))
  calc
    planarLabel s (v+(a+b')) = planarLabel s ((v+b')+a) := by rw [add_comm a b', add_assoc]
    _ = planarLabel t ((v+b')+b) := h (v+b')
    _ = planarLabel t ((v+b)+b') := by rw [add_right_comm]
    _ = planarLabel s ((v+b)+a') := (h' (v+b)).symm
    _ = planarLabel s (v+(a'+b)) := by rw [add_assoc,add_comm b a']

theorem planar_witness_compose {s t u : Increasing} {a b c d : ℕ × ℕ}
    (h : ∀ v, planarLabel s (v+a) = planarLabel t (v+b))
    (h' : ∀ v, planarLabel t (v+c) = planarLabel u (v+d)) :
    ∀ v, planarLabel s (v+(c+a)) = planarLabel u (v+(b+d)) := by
  intro v
  rw [← add_assoc,← add_assoc]
  refine (h (v+c)).trans ?_
  rw [add_right_comm v c b]
  exact h' (v+b)

/-- Odd parity of the second coordinate of the shift displacement. -/
def displacementBit (s t : Increasing) : Bool := by
  classical
  exact decide (∃ a b : ℕ × ℕ, a.2 % 2 ≠ b.2 % 2 ∧
    ∀ v, planarLabel s (v+a) = planarLabel t (v+b))

theorem displacementBit_true_iff (s t : Increasing) :
    displacementBit s t = true ↔ ∃ a b : ℕ × ℕ, a.2 % 2 ≠ b.2 % 2 ∧
      ∀ v, planarLabel s (v+a) = planarLabel t (v+b) := by
  classical
  simp [displacementBit]

theorem displacementBit_eq_of_witness {s t : Increasing} {a b : ℕ × ℕ}
    (h : ∀ v, planarLabel s (v+a) = planarLabel t (v+b)) :
    displacementBit s t = decide (a.2 % 2 ≠ b.2 % 2) := by
  rw [Bool.eq_iff_iff,displacementBit_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨a',b',hodd,hagree⟩
    have hs : a.2 + b'.2 = a'.2 + b.2 := congrArg Prod.snd (planar_witness_balance h hagree)
    omega
  · exact fun hodd => ⟨a,b,hodd,h⟩

theorem measurable_displacementBit : Measurable (fun p : Increasing×Increasing => displacementBit p.1 p.2) := by
  let O (a b : ℕ×ℕ) : Set (Increasing×Increasing) := {p |
    a.2 % 2 ≠ b.2 % 2 ∧ increasingShift a p.1 = increasingShift b p.2}
  have hO (a b : ℕ×ℕ) : MeasurableSet (O a b) := by
    by_cases h : a.2 % 2 ≠ b.2 % 2
    · have heq : O a b = ⋂ n : ℕ, {p : Increasing×Increasing |
          (increasingShift a p.1).val n = (increasingShift b p.2).val n} := by
        ext p
        simp only [O,mem_setOf_eq,mem_iInter]
        exact ⟨fun he n => congrArg (fun x : Increasing => x.val n) he.2,
          fun he => ⟨h,Subtype.ext (funext he)⟩⟩
      rw [heq]
      apply MeasurableSet.iInter
      intro n
      have hf : Measurable (fun p : Increasing×Increasing => increasingShift a p.1) :=
        (continuous_increasingShift a).measurable.comp measurable_fst
      have hg : Measurable (fun p : Increasing×Increasing => increasingShift b p.2) :=
        (continuous_increasingShift b).measurable.comp measurable_snd
      exact measurableSet_eq_fun ((measurable_pi_apply n).comp (measurable_subtype_coe.comp hf))
        ((measurable_pi_apply n).comp (measurable_subtype_coe.comp hg))
    · simp [O,h]
  have heq : {p : Increasing×Increasing | displacementBit p.1 p.2 = true} =
      ⋃ a : ℕ×ℕ, ⋃ b : ℕ×ℕ, O a b := by
    ext p
    simp only [O,mem_setOf_eq,mem_iUnion,increasingShift_eq_iff,displacementBit_true_iff]
  have hm : MeasurableSet {p : Increasing×Increasing | displacementBit p.1 p.2 = true} := by
    rw [heq]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => hO a b
  apply measurable_to_countable'
  intro bit
  cases bit with
  | false =>
    have hfalse : (fun p : Increasing×Increasing => displacementBit p.1 p.2) ⁻¹' {false} =
        {p : Increasing×Increasing | displacementBit p.1 p.2 = true}ᶜ := by
      ext p
      change displacementBit p.1 p.2 = false ↔ ¬ displacementBit p.1 p.2 = true
      cases displacementBit p.1 p.2 <;> decide
    rw [hfalse]
    exact hm.compl
  | true => exact hm

theorem displacementBits_equivalence {s t z : Increasing} {a b : ℕ×ℕ}
    (hst : ∀ v, planarLabel s (v+a) = planarLabel t (v+b)) (htz : IncreasingRelation t z) :
    displacementBit s z = displacementBit t z ↔ a.2 % 2 = b.2 % 2 := by
  obtain ⟨c,d,htz⟩ := htz
  rw [displacementBit_eq_of_witness (planar_witness_compose hst htz),
    displacementBit_eq_of_witness htz, decide_eq_decide]
  change (((c.2+a.2)%2 ≠ (b.2+d.2)%2) ↔ (c.2%2 ≠ d.2%2)) ↔ _
  omega

/-- On a closed subspace where the smooth level classifiers are continuous,
the displacement parity eventually equals the difference between Borel bits. -/
theorem exists_eventual_displacement_bits {C : Set Increasing} (hC : IsClosed C)
    (q : ℕ → C → ℕ → Bool) (hqc : ∀ n, Continuous (q n))
    (hsub : ∀ n x y, q n x = q n y → IncreasingRelation x.val y.val)
    (hexh : ∀ x y, IncreasingRelation x.val y.val → ∃ N, ∀ k ≥ N, q k x = q k y) :
    ∃ h : C → ℕ → Bool, Measurable h ∧ ∀ x y (a b : ℕ×ℕ),
      (∀ v, planarLabel x.val (v+a) = planarLabel y.val (v+b)) →
        ∃ N, ∀ k ≥ N, (h x k = h y k ↔ a.2 % 2 = b.2 % 2) := by
  let h (x : C) (n : ℕ) := displacementBit x.val (canonicalSelector hC (q n) x).val
  refine ⟨h, measurable_pi_lambda _ (fun n => ?_), ?_⟩
  · exact measurable_displacementBit.comp (measurable_subtype_coe.prodMk
      (measurable_subtype_coe.comp (measurable_canonicalSelector hC (hqc n) (hsub n))))
  · intro x y a b hab
    obtain ⟨N,hN⟩ := hexh x y ⟨a,b,hab⟩
    refine ⟨N,fun k hk => ?_⟩
    have he := canonicalSelector_eq hC (q k) (hN k hk)
    have hr : IncreasingRelation y.val (canonicalSelector hC (q k) y).val :=
      hsub k y _ (canonicalSelector_q hC (hqc k) y).symm
    change displacementBit x.val (canonicalSelector hC (q k) x).val =
      displacementBit y.val (canonicalSelector hC (q k) y).val ↔ _
    rw [he]
    exact displacementBits_equivalence hab hr

end HypersmoothCounterexamples

end
end
-- END COMPLETE MODULE HypersmoothProof.PlanarParity

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarObstruction
section
                                   
                                    
                                    

set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples

/-- The common-future relation on increasing antidiagonal arrays is not hypersmooth. -/
theorem not_hypersmooth_increasingRelation : ¬ Hypersmooth IncreasingRelation := by
  classical
  rintro ⟨F, hF, hmono, hunion⟩
  choose q hq hclass using hF
  obtain ⟨M, _, hM, hqc⟩ :=
    exists_continuousOn_ramseyCone q hq univ infinite_univ
  have hsub (n : ℕ) (x y : RamseyCone M) (h : q n x.val = q n y.val) :
      IncreasingRelation x.val y.val := (hunion x.val y.val).mpr
    ⟨n, (hclass n x.val y.val).mpr h⟩
  have hExhaust (x y : RamseyCone M) (h : IncreasingRelation x.val y.val) :
      ∃ N, ∀ k ≥ N, q k x.val = q k y.val := by
    obtain ⟨N,hN⟩ := (hunion x.val y.val).mp h
    refine ⟨N, fun k hk => (hclass k x.val y.val).mp ?_⟩
    have hinc : Monotone (fun n => F n x.val y.val) :=
      monotone_nat_of_le_succ (fun n => hmono n x.val y.val)
    exact hinc hk hN
  obtain ⟨h, hh, hparity⟩ := exists_eventual_displacement_bits
    (isClosed_ramseyCone M) (fun n x => q n x.val) hqc hsub hExhaust
  have hEven : EvenTailAgreement h := by
    intro x y hh
    obtain ⟨n,hn⟩ := hh
    obtain ⟨N,hN⟩ := hparity x y (n,0) (n,0) (increasing_equal_translation_of_tail hn)
    exact ⟨N, fun k hk => (hN k hk).mpr rfl⟩
  obtain ⟨x,y,hOverlap,hAgree⟩ := planar_fusion hM h hh hEven
  obtain ⟨N,hN⟩ := hparity x y (0,1) (1,0) (increasing_overlap_translation hOverlap)
  obtain ⟨k,hk,heq⟩ := hAgree N
  have hcontr := (hN k hk).mp heq
  simp at hcontr

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarObstruction

-- BEGIN COMPLETE MODULE ComparisonProof.BenchShiftFamilies
section
                                     
                              
                                
                                      
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def planarTaggedCoordinates (d : ℕ) : Quadrant (d + 2) ≃+ ℕ × (ℕ × Quadrant d) where
  toFun v := (v 0, Fin.tail v 0, Fin.tail (Fin.tail v))
  invFun v := Fin.cons v.1 (Fin.cons v.2.1 v.2.2)
  left_inv v := by simp only [Fin.cons_self_tail]
  right_inv v := by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
  map_add' _ _ := rfl

theorem increasing_to_freeNatural (d : ℕ) :
    BorelReducible IncreasingRelation (FreeShiftRel (d + 2) ℕ) := by
  let e := planarTaggedCoordinates d
  let f (x : Increasing) : FreeArray (d + 2) ℕ :=
    ⟨taggedArray d x ∘ e, free_reindex e (taggedArray_free d x)⟩
  have cont : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_pi fun a => (continuous_apply (e a)).comp (continuous_taggedArray d)
  exact ⟨f, cont.measurable, fun x y =>
    (taggedArray_commonFuture d x y).trans (commonFuture_reindex e _ _)⟩

theorem freeNatural_to_freeCantor (d : ℕ) :
    BorelReducible (FreeShiftRel d ℕ) (FreeShiftRel d Cantor) := by
  let g (n : ℕ) : Cantor := fun j => decide (n = j)
  have inj : Function.Injective g := by
    intro n m h
    simpa [g, eq_comm] using congrFun h n
  let f (x : FreeArray d ℕ) : FreeArray d Cantor := ⟨g ∘ x.val, fun _ _ eq => x.property
    (funext fun u => inj (congrFun eq u))⟩
  refine ⟨f, (measurable_pi_lambda _ (fun a => (measurable_of_countable g).comp
    ((measurable_pi_apply a).comp measurable_subtype_coe))).subtype_mk, fun x y => ?_⟩
  constructor
  · rintro ⟨a, b, eq⟩
    exact ⟨a, b, funext fun u => congrArg g (congrFun eq u)⟩
  · rintro ⟨a, b, eq⟩
    exact ⟨a, b, funext fun u => inj (congrFun eq u)⟩

/-- The label records the site and reads a bit of the row indexed by its second coordinate. -/
noncomputable def planarE1Point (x : ℕ → Cantor) : Increasing :=
  ⟨fun n => 2 * n + (if x (siteEquiv.symm n).2 (bitSchedule (siteEquiv.symm n).1) then 1 else 0), by
    intro i j hij
    dsimp only
    split <;> split <;> omega⟩

theorem planarE1Point_label (x : ℕ → Cantor) (v : ℕ × ℕ) :
    planarLabel (planarE1Point x) v = 2 * siteIndex v + (if x v.2 (bitSchedule v.1) then 1 else 0) := by
  change 2 * siteEquiv v + (if x (siteEquiv.symm (siteEquiv v)).2 (bitSchedule (siteEquiv.symm (siteEquiv v)).1) then 1 else 0) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem E1_to_increasing : BorelReducible E1 IncreasingRelation := by
  have cont : Continuous planarE1Point := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology : Continuous (fun b : Bool => 2 * n + (if b then 1 else 0))).comp
      ((continuous_apply (bitSchedule (siteEquiv.symm n).1)).comp (continuous_apply (siteEquiv.symm n).2))
  refine ⟨planarE1Point, cont.measurable, fun x y => ?_⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(0,n), (0,n), fun v => ?_⟩
    rw [planarE1Point_label, planarE1Point_label]
    have he := hn (v.2 + n) (Nat.le_add_left n v.2)
    change x (v + (0, n)).2 = y (v + (0, n)).2 at he
    rw [he]
  · rintro ⟨a, b, h⟩
    have same : a = b := by
      have e := h 0
      simp only [zero_add, planarE1Point_label] at e
      apply siteIndex_injective
      split at e <;> split at e <;> omega
    subst b
    refine ⟨a.2, fun row hr => ?_⟩
    funext j
    obtain ⟨n, hn, hs⟩ := bitSchedule_unbounded j a.1
    have eq := h (n - a.1, row - a.2)
    have v : (n - a.1, row - a.2) + a = (n,row) := Prod.ext
      (Nat.sub_add_cancel hn) (Nat.sub_add_cancel hr)
    rw [v, planarE1Point_label, planarE1Point_label, hs] at eq
    cases ex : x row j <;> cases ey : y row j <;> simp_all

theorem increasing_to_benchmarked (R : BenchmarkedShift) : BorelReducible IncreasingRelation R.rel := by
  cases R with
  | triangular => exact increasing_borelReducible_planar
  | natural d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact (increasing_to_freeNatural r).trans (borelReducible_from_subtype _ _)
  | cantor d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact ((increasing_to_freeNatural r).trans (freeNatural_to_freeCantor _)).trans
      (borelReducible_from_subtype _ _)
  | binary d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
    exact (increasing_borelReducible_binaryFree r).trans (borelReducible_from_subtype _ _)
  | naturalFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact increasing_to_freeNatural r
  | cantorFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact (increasing_to_freeNatural r).trans (freeNatural_to_freeCantor _)
  | binaryFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
    exact increasing_borelReducible_binaryFree r

theorem E1_strict_benchmarked (R : BenchmarkedShift) : BorelStrict E1 R.rel :=
  ⟨E1_to_increasing.trans (increasing_to_benchmarked R), fun h =>
    not_hypersmooth_increasingRelation (bench_hypersmooth_iff_borelReducible_E1.mpr
      ((increasing_to_benchmarked R).trans h))⟩

theorem benchmarked_to_cantor (R : BenchmarkedShift) : ∃ d, BorelReducible R.rel (ShiftRel d Cantor) := by
  cases R with
  | triangular =>
    have back : BorelReducible PlanarRelation IncreasingRelation := by
      refine ⟨planarRead, continuous_planarRead.measurable, fun x y => ?_⟩
      have e := increasingRelation_iff_planarRelation (planarRead x) (planarRead y)
      simpa only [planarPoint_planarRead] using e.symm
    exact ⟨2, (back.trans ((increasing_to_freeNatural 0).trans (borelReducible_from_subtype _ _))).trans
      (shiftRel_nat_to_cantor 2)⟩
  | natural d _ => exact ⟨d, shiftRel_nat_to_cantor d⟩
  | cantor d _ => exact ⟨d, ⟨id, measurable_id, fun _ _ => Iff.rfl⟩⟩
  | binary d _ => exact ⟨d, (shiftRel_bool_to_nat d).trans (shiftRel_nat_to_cantor d)⟩
  | naturalFree d _ => exact ⟨d, (borelReducible_from_subtype _ _).trans (shiftRel_nat_to_cantor d)⟩
  | cantorFree d _ => exact ⟨d, borelReducible_from_subtype
      {x : Quadrant d → Cantor | HasFreeTranslates x} (ShiftRel d Cantor)⟩
  | binaryFree d _ => exact ⟨d, (borelReducible_from_subtype _ _).trans
      ((shiftRel_bool_to_nat d).trans (shiftRel_nat_to_cantor d))⟩

theorem E3_not_borelReducible_benchmarked (R : BenchmarkedShift) : ¬ BorelReducible E3 R.rel := by
  obtain ⟨d, h⟩ := benchmarked_to_cantor R
  exact fun g => bench_e3_not_borelReducible_shift d (g.trans h)

theorem E3_to_E1Power : BorelReducible E3 (PowerRel (ι := ℕ) E1) := by
  let f (x : ℕ → Cantor) (i j : ℕ) : Cantor := fun _ => x i j
  refine ⟨f, measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    measurable_pi_lambda _ (fun _ => (measurable_pi_apply j).comp (measurable_pi_apply i)))), ?_⟩
  intro x y
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, fun j hj => funext fun _ => hn j hj⟩
  · intro h i
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, fun j hj => congrFun (hn j hj) 0⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchShiftFamilies

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCategory
section
                              

set_option autoImplicit false

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

theorem bench_open_cylinder {α : ℕ → Type*} [∀ i, TopologicalSpace (α i)]
    {U : Set (∀ i, α i)} {x : ∀ i, α i} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (I : Finset ℕ) (W : ∀ i, Set (α i)),
      (∀ i, IsOpen (W i)) ∧ (∀ i, x i ∈ W i) ∧ Set.pi (↑I) W ⊆ U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I, V, hv, hVU⟩ := h
  choose W hWV hWo hWx using fun i => mem_nhds_iff.mp (hv i)
  exact ⟨I, W, hWo, hWx, fun y hy => hVU (fun i hi => hWV i (hy i hi))⟩

private theorem open_exists_mem_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (hU : IsOpen U) {V : Set Y} (hV : IsOpen V) :
    IsOpen {x | ∃ y ∈ V, (x, y) ∈ U} := by
  have heq : {x | ∃ y ∈ V, (x, y) ∈ U} = Prod.fst '' (U ∩ Prod.snd ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(x, y), ⟨hxy, hy⟩, rfl⟩
    · rintro ⟨⟨z, y⟩, ⟨hzy, hy⟩, rfl⟩
      exact ⟨y, hy, hzy⟩
  rw [heq]
  exact isOpenMap_fst _ (hU.inter (hV.preimage continuous_snd))

private theorem dense_exists_mem_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (hU : Dense U) {V : Set Y} (hVo : IsOpen V) (hV : V.Nonempty) :
    Dense {x | ∃ y ∈ V, (x, y) ∈ U} := by
  refine dense_iff_inter_open.mpr ?_
  intro W hWo hW
  obtain ⟨x, hx⟩ := hW
  obtain ⟨y, hy⟩ := hV
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ :=
    hU.inter_open_nonempty (W ×ˢ V) (hWo.prod hVo) ⟨(x, y), hx, hy⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Kuratowski–Ulam in the direction used for sections of a residual set. -/
theorem bench_residual_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {P : X × Y → Prop} (hP : ∀ᶠ p in residual (X × Y), P p) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P (x, y) := by
  classical
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp hP
  letI : Countable S := hSc.to_subtype
  have hAll : ∀ᶠ x in residual X, ∀ U : S, ∀ B : countableBasis Y,
      ∃ y ∈ (B : Set Y), (x, y) ∈ (U : Set (X × Y)) := by
    apply eventually_countable_forall.mpr
    intro U
    apply eventually_countable_forall.mpr
    intro B
    exact residual_of_dense_open
      (open_exists_mem_pair (hSo U U.property)
        (isOpen_of_mem_countableBasis B.property))
      (dense_exists_mem_pair (hSd U U.property)
        (isOpen_of_mem_countableBasis B.property)
        (nonempty_of_mem_countableBasis B.property))
  filter_upwards [hAll] with x hx
  have hFiber (U : S) : {y : Y | (x, y) ∈ (U : Set (X × Y))} ∈ residual Y := by
    apply residual_of_dense_open
    · exact (hSo U U.property).preimage (continuous_const.prodMk continuous_id)
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hyV⟩ := hVn
      obtain ⟨B, hB, _hyB, hBV⟩ :=
        (isBasis_countableBasis Y).exists_subset_of_mem_open hyV hVo
      obtain ⟨z, hzB, hzx⟩ := hx U ⟨B, hB⟩
      exact ⟨z, hBV hzB, hzx⟩
  have hAllFiber : ∀ᶠ y in residual Y, ∀ U : S, (x, y) ∈ (U : Set (X × Y)) :=
    eventually_countable_forall.mpr hFiber
  filter_upwards [hAllFiber] with y hy
  exact hS (by intro U hU; exact hy ⟨U, hU⟩)

theorem bench_preimage_residual {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hOpen : IsOpenMap f)
    {P : Y → Prop} (hP : ∀ᶠ y in residual Y, P y) :
    ∀ᶠ x in residual X, P (f x) := by
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp hP
  letI : Countable S := hSc.to_subtype
  have hAll : ∀ᶠ x in residual X, ∀ U : S, f x ∈ (U : Set Y) :=
    eventually_countable_forall.mpr fun U =>
      residual_of_dense_open ((hSo U U.property).preimage hf)
        ((hSd U U.property).preimage hOpen)
  exact hAll.mono fun x hx => hS (by intro U hU; exact hx ⟨U, hU⟩)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCategory

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRowFusion
section
                                    
                                            
                                         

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

end
-- END COMPLETE MODULE ComparisonProof.BenchRowFusion

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCountableSets
section
                                     
                           
                               

set_option autoImplicit false

open Set Function Topology TopologicalSpace

namespace HypersmoothCounterexamples.Comparisons

private abbrev Perm := Equiv.Perm ℕ
private abbrev BenchCountableSetsRows := ℕ → Cantor

private theorem continuous_lookup {A : Type*} [TopologicalSpace A] :
    Continuous (fun p : (ℕ → A) × ℕ => p.1 p.2) := by
  apply continuous_def.mpr
  intro U hU
  have heq : (fun p : (ℕ → A) × ℕ => p.1 p.2) ⁻¹' U =
      ⋃ n : ℕ, ((fun z : ℕ → A => z n) ⁻¹' U) ×ˢ ({n} : Set ℕ) := by
    ext x
    simp [Set.mem_prod, and_comm]
  rw [heq]
  exact isOpen_iUnion fun n => (hU.preimage (continuous_apply n)).prod (isOpen_discrete _)

private def permCode (p : Perm) : (ℕ → ℕ) × (ℕ → ℕ) := (p, p.symm)

local instance : TopologicalSpace Perm := TopologicalSpace.induced permCode inferInstance

private theorem permCode_inducing : IsInducing permCode := ⟨rfl⟩

private theorem permCode_inj : Injective permCode := by
  intro p q h
  ext n
  exact congrFun (congrArg Prod.fst h) n

private theorem permCode_closed : IsClosedEmbedding permCode := by
  refine ⟨⟨permCode_inducing, permCode_inj⟩, ?_⟩
  have heq : range permCode = ⋂ i : ℕ,
      {p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 (p.1 i) = i ∧ p.1 (p.2 i) = i} := by
    ext p
    simp only [mem_range, mem_iInter, mem_setOf_eq]
    constructor
    · rintro ⟨e, rfl⟩
      exact fun i => ⟨e.symm_apply_apply i, e.apply_symm_apply i⟩
    · intro hp
      exact ⟨⟨p.1, p.2, fun i => (hp i).1, fun i => (hp i).2⟩, Prod.ext rfl rfl⟩
  rw [heq]
  exact isClosed_iInter fun i => (isClosed_eq
    (continuous_lookup.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)))
    continuous_const).inter (isClosed_eq
    (continuous_lookup.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
    continuous_const)

local instance : SecondCountableTopology Perm := permCode_inducing.secondCountableTopology
local instance : IsCompletelyMetrizableSpace Perm := permCode_closed.IsCompletelyMetrizableSpace
local instance : PolishSpace Perm := ⟨⟩
local instance : MeasurableSpace Perm := borel Perm
local instance : BorelSpace Perm := ⟨rfl⟩

local instance : IsTopologicalGroup Perm where
  continuous_mul := permCode_inducing.continuous_iff.mpr (by
    have C : Continuous permCode := permCode_inducing.continuous
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i
    · exact continuous_lookup.comp (((continuous_fst.comp C).comp continuous_fst).prodMk
        ((continuous_apply i).comp ((continuous_fst.comp C).comp continuous_snd)))
    · exact continuous_lookup.comp (((continuous_snd.comp C).comp continuous_snd).prodMk
        ((continuous_apply i).comp ((continuous_snd.comp C).comp continuous_fst))))
  continuous_inv := permCode_inducing.continuous_iff.mpr
    ((continuous_snd.prodMk continuous_fst).comp permCode_inducing.continuous)

local instance : MulAction Perm BenchCountableSetsRows where
  smul p x := x ∘ p.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousSMul Perm BenchCountableSetsRows where
  continuous_smul := continuous_pi fun i =>
    continuous_lookup.comp (continuous_snd.prodMk ((continuous_apply i).comp
      (continuous_snd.comp (permCode_inducing.continuous.comp continuous_fst))))

private def repeatRows (x : BenchCountableSetsRows) (i : ℕ) : Cantor := x (Nat.unpair i).1

private theorem repeatRange (x : BenchCountableSetsRows) : range (repeatRows x) = range x := by
  ext r
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(Nat.unpair i).1, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.pair i 0, by simp [repeatRows, Nat.unpair_pair]⟩

private theorem repeat_infinite {x : BenchCountableSetsRows} {r : Cantor} (hr : r ∈ range (repeatRows x)) :
    {j : ℕ | repeatRows x j = r}.Infinite := by
  rw [repeatRange] at hr
  obtain ⟨i, hi⟩ := hr
  refine (infinite_range_of_injective (f := fun t => Nat.pair i t) (by
    intro a b h
    simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) h)).mono ?_
  rintro _ ⟨t,rfl⟩
  simpa [repeatRows, Nat.unpair_pair] using hi

noncomputable section

attribute [local instance] Classical.propDecidable

private def occ (x : BenchCountableSetsRows) (r : Cantor) (i : ℕ) : ℕ := Nat.count (fun j => x j = r) i

private theorem occ_measurable {X : Type*} [MeasurableSpace X] {x : X → BenchCountableSetsRows}
    {r : X → Cantor} (hx : Measurable x) (hr : Measurable r) (i : ℕ) :
    Measurable (fun s => occ (x s) (r s) i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [occ, Nat.count_succ] at *
    exact ih.add (Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply i).comp hx) hr)
      measurable_const measurable_const)

private def matchIndex (x y : BenchCountableSetsRows) (i : ℕ) : ℕ :=
  Nat.nth (fun j => x j = y i) (occ y (y i) i)

private theorem matchIndex_spec {x y : BenchCountableSetsRows} (hi : ∀ r ∈ range y, {j : ℕ | x j = r}.Infinite)
    (i : ℕ) : x (matchIndex x y i) = y i ∧ occ x (y i) (matchIndex x y i) = occ y (y i) i :=
  ⟨Nat.nth_mem_of_infinite (hi (y i) (mem_range_self i)) _,
    Nat.count_nth_of_infinite (hi (y i) (mem_range_self i)) _⟩

private theorem matchIndex_inverse {x y : BenchCountableSetsRows} (hi : ∀ r ∈ range y, {j : ℕ | x j = r}.Infinite)
    (i : ℕ) : matchIndex y x (matchIndex x y i) = i := by
  obtain ⟨heq, hcount⟩ := matchIndex_spec hi i
  change Nat.nth (fun j => y j = x (matchIndex x y i))
      (occ x (x (matchIndex x y i)) (matchIndex x y i)) = i
  rw [heq, hcount]
  exact Nat.nth_count (p := fun j => y j = y i) rfl

private theorem matchIndex_measurable {X : Type*} [MeasurableSpace X] {x y : X → BenchCountableSetsRows}
    (hx : Measurable x) (hy : Measurable y)
    (hinf : ∀ s, ∀ r ∈ range (y s), {j : ℕ | x s j = r}.Infinite) (i : ℕ) :
    Measurable (fun s => matchIndex (x s) (y s) i) := by
  let P (s : X) (j : ℕ) := x s j = y s i ∧ occ (x s) (y s i) j = occ (y s) (y s i) i
  have hP (s : X) : ∃ j, P s j := ⟨_, matchIndex_spec (hinf s) i⟩
  have hF : (fun s => Nat.find (hP s)) = fun s => matchIndex (x s) (y s) i := by
    funext s
    obtain ⟨h₁,h₂⟩ := Nat.find_spec (hP s)
    have heq : Nat.nth (fun j => x s j = y s i)
        (occ (x s) (y s i) (Nat.find (hP s))) = Nat.find (hP s) := Nat.nth_count h₁
    rw [h₂] at heq
    exact heq.symm
  rw [← hF]
  exact measurable_find hP fun j =>
    (measurableSet_eq_fun ((measurable_pi_apply j).comp hx)
      ((measurable_pi_apply i).comp hy)).inter
      (measurableSet_eq_fun (occ_measurable hx ((measurable_pi_apply i).comp hy) j)
        (occ_measurable hy ((measurable_pi_apply i).comp hy) i))

theorem bench_E1_not_borelReducible_equalCountableSets : ¬ BorelReducible E1 EqualCountableSets := by
  rintro ⟨f,hf, hred⟩
  let F := repeatRows ∘ f
  have hF : Measurable F := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (Nat.unpair i).1).comp hf
  let minor (n : ℕ) (x : BenchCountableSetsRows) := Function.update x n (fun _ => false)
  have hMinor (n : ℕ) : Measurable (minor n) :=
    (continuous_update n).measurable.comp (measurable_id.prodMk measurable_const)
  have hm (n : ℕ) (x : BenchCountableSetsRows) : EqualCountableSets (F (minor n x)) (F x) := by
    change range (repeatRows _) = range (repeatRows _)
    rw [repeatRange, repeatRange]
    apply (hred _ _).mp
    exact ⟨n+1, fun i hi => Function.update_of_ne (by omega) _ _⟩
  have hInf (n : ℕ) (x : BenchCountableSetsRows) (r : Cantor) (h : r ∈ range (F x)) :
      {j : ℕ | F (minor n x) j = r}.Infinite := repeat_infinite ((hm n x).symm ▸ h)
  have hInf' (n : ℕ) (x : BenchCountableSetsRows) (r : Cantor) (h : r ∈ range (F (minor n x))) :
      {j : ℕ | F x j = r}.Infinite := repeat_infinite ((hm n x) ▸ h)
  let w (n : ℕ) (x : BenchCountableSetsRows) : Perm :=
    ⟨matchIndex (F x) (F (minor n x)), matchIndex (F (minor n x)) (F x),
      matchIndex_inverse (hInf' n x), matchIndex_inverse (hInf n x)⟩
  have hW (n : ℕ) : Measurable (w n) := by
    apply (permCode_inducing.continuous.measurable.measurableEmbedding permCode_inj).measurable_comp_iff.mp
    exact (measurable_pi_lambda _ (fun i => matchIndex_measurable hF (hF.comp (hMinor n))
      (hInf' n) i)).prodMk (measurable_pi_lambda _ (fun i =>
        matchIndex_measurable (hF.comp (hMinor n)) hF (hInf n) i))
  apply bench_E1_not_orbit_of_rowWitnesses F hF w hW
  · exact fun n x => funext fun i => (matchIndex_spec (hInf n x) i).1
  · rintro x y ⟨p, hp⟩
    apply (hred x y).mpr
    change range (f x) = range (f y)
    rw [← repeatRange (f x), ← repeatRange (f y)]
    change range (F x) = range (F y)
    rw [← hp]
    change range (F x) = range (F x ∘ p.symm)
    exact (p.symm.surjective.range_comp (F x)).symm

end

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCountableSets

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCountableFiber
section
                                     

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchCountableFiberRows := ℕ → Cantor

private theorem residual_sections_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace X] [BaireSpace Y]
    [SecondCountableTopology Y] {P : Set (X × Y)} (hP : BaireMeasurableSet P) :
    P ∈ residual (X × Y) ↔ ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x,y) ∈ P := by
  constructor
  · exact bench_residual_sections
  · intro h
    obtain ⟨U, hU, hEq⟩ := hP.residualEq_isOpen
    have hS := bench_residual_sections (Filter.eventuallyEq_set.mp hEq)
    have hKU : ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x,y) ∈ U := by
      filter_upwards [h,hS] with x hx hx'
      filter_upwards [hx,hx'] with y hy he
      exact he.mp hy
    have hDense : Dense U := dense_iff_inter_open.mpr (fun V hVo hVn => by
      obtain ⟨⟨x,y⟩, hxy⟩ := hVn
      obtain ⟨A,B,hA,ha,hB,hb,hAB⟩ := mem_nhds_prod_iff'.mp (hVo.mem_nhds hxy)
      obtain ⟨a,haA,haU⟩ := (dense_of_mem_residual hKU).inter_open_nonempty A hA ⟨x,ha⟩
      obtain ⟨b,hbB,hbU⟩ := (dense_of_mem_residual haU).inter_open_nonempty B hB ⟨y,hb⟩
      exact ⟨(a,b), hAB ⟨haA,hbB⟩, hbU⟩)
    filter_upwards [residual_of_dense_open hU hDense, Filter.eventuallyEq_set.mp hEq]
      with p hp he
    exact he.mpr hp

private theorem residual_of_openSurj {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace X]
    {K : Set Y} (hK : BaireMeasurableSet K) {f : X → Y}
    (hf : Continuous f) (ho : IsOpenMap f) (hs : Surjective f)
    (hpre : f ⁻¹' K ∈ residual X) : K ∈ residual Y := by
  obtain ⟨U,hU,hEq⟩ := hK.residualEq_isOpen
  have hB : ∀ᶠ x in residual X, f x ∈ U := by
    filter_upwards [hpre, bench_preimage_residual hf ho (Filter.eventuallyEq_set.mp hEq)]
      with x hx he
    exact he.mp hx
  have hDense : Dense U := by
    apply dense_iff_inter_open.mpr
    intro V hV hv
    obtain ⟨v,hv⟩ := hv
    obtain ⟨x,rfl⟩ := hs v
    obtain ⟨y,hyV,hyU⟩ := (dense_of_mem_residual hB).inter_open_nonempty
      (f ⁻¹' V) (hV.preimage hf) ⟨x,hv⟩
    exact ⟨f y, hyV, hyU⟩
  filter_upwards [residual_of_dense_open hU hDense, Filter.eventuallyEq_set.mp hEq]
    with p hp he
  exact he.mpr hp

private theorem open_projection {U : Set (BenchCountableFiberRows × Cantor)} (ho : IsOpen U)
    {V : Set Cantor} (hv : IsOpen V) :
    IsOpen {x | ∃ r ∈ V, (x,r) ∈ U} := by
  have heq : {x | ∃ r ∈ V, (x,r) ∈ U} = Prod.fst '' (U ∩ Prod.snd ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨r,hr,hxr⟩
      exact ⟨(x,r),⟨hxr,hr⟩,rfl⟩
    · rintro ⟨⟨x,r⟩,⟨hxr,hr⟩,rfl⟩
      exact ⟨r,hr,hxr⟩
  rw [heq]
  exact isOpenMap_fst _ (ho.inter (hv.preimage continuous_snd))

/-- Countable measurable covers of the single-row slices can be localized
relative to the ambient Borel structure. The covers may depend arbitrarily
on the fixed coordinates. -/
theorem bench_localizeRowCover (P : Set (BenchCountableFiberRows × Cantor)) (hP : MeasurableSet P) (n : ℕ)
    (cover : ∀ x : BenchCountableFiberRows, ∃ V : ℕ → Set Cantor, (∀ i, MeasurableSet (V i)) ∧
      (∀ r : Cantor, ∃ i, r ∈ V i) ∧ ∀ i r t, r ∈ V i → t ∈ V i →
        (Function.update x n r, t) ∈ P) :
    ∀ᶠ x in residual BenchCountableFiberRows, ∃ W : Set Cantor, IsOpen W ∧ x n ∈ W ∧
      ∀ᶠ r in residual Cantor, r ∈ W → (x,r) ∈ P := by
  classical
  let upd : BenchCountableFiberRows × Cantor → BenchCountableFiberRows := fun p => Function.update p.1 n p.2
  have hUpC : Continuous upd := continuous_update n
  have hUpO : IsOpenMap upd := bench_isOpenMap_replaceRow n
  have hUpS : Surjective upd := fun x => ⟨(x,x n), Function.update_eq_self _ _⟩
  obtain ⟨O,hO,hEq⟩ := hP.baireMeasurableSet.residualEq_isOpen
  let U (x : BenchCountableFiberRows) : Set Cantor := {r | (x,r) ∈ O}
  have hU (x : BenchCountableFiberRows) : IsOpen (U x) := hO.preimage (continuous_const.prodMk continuous_id)
  let Good (x : BenchCountableFiberRows) : Prop := ∃ B : countableBasis Cantor, x n ∈ (B : Set Cantor) ∧
    ∀ C : countableBasis Cantor, (C : Set Cantor) ⊆ (B : Set Cantor) →
      ∃ r ∈ (C : Set Cantor), r ∈ U x
  have hGoodMeas : MeasurableSet (setOf Good) := by
    have heq : setOf Good = (⋃ B : countableBasis Cantor,
        {x : BenchCountableFiberRows | x n ∈ (B : Set Cantor)} ∩
      ⋂ C : countableBasis Cantor, ⋂ _ : (C : Set Cantor) ⊆ (B : Set Cantor),
        {x | ∃ r ∈ (C : Set Cantor), (x,r) ∈ O}) := by
      ext x
      simp [Good, U]
    rw [heq]
    refine MeasurableSet.iUnion fun B => (MeasurableSet.preimage
      (isOpen_of_mem_countableBasis B.property).measurableSet (measurable_pi_apply n)).inter ?_
    exact MeasurableSet.iInter fun C => MeasurableSet.iInter fun _ =>
      (open_projection hO (isOpen_of_mem_countableBasis C.property)).measurableSet
  have hGoodPair : ∀ᶠ x in residual BenchCountableFiberRows, ∀ᶠ r in residual Cantor, Good (upd (x,r)) := by
    have hPull := bench_preimage_residual (hUpC.prodMap continuous_id)
      (hUpO.prodMap IsOpenMap.id) (Filter.eventuallyEq_set.mp hEq)
    have hParts := bench_residual_sections (bench_residual_sections hPull)
    filter_upwards [hParts] with x hx
    obtain ⟨A, hAm, hAC, hAP⟩ := cover x
    choose V hVo hVEq using fun i => (hAm i).baireMeasurableSet.residualEq_isOpen
    have hV : ∀ᶠ r in residual Cantor, ∀ i : ℕ, (r ∈ A i ↔ r ∈ V i) :=
      eventually_countable_forall.mpr fun i => Filter.eventuallyEq_set.mp (hVEq i)
    filter_upwards [hV,hx] with r hr hxr
    obtain ⟨y,hy⟩ := hAC r
    have hrV : r ∈ V y := (hr y).mp hy
    obtain ⟨B,hB,hrB,hBV⟩ := (isBasis_countableBasis Cantor).exists_subset_of_mem_open hrV (hVo y)
    refine ⟨⟨B,hB⟩, ?_, ?_⟩
    · simpa [upd] using hrB
    · intro C hCB
      have hEqV : ∀ᶠ t in residual Cantor, t ∈ V y → t ∈ U (upd (x,r)) := by
        filter_upwards [hV,hxr] with t ht ht'
        exact fun h => ht'.mp (hAP y r t hy ((ht y).mpr h))
      obtain ⟨t, htC, ht⟩ := (dense_of_mem_residual hEqV).inter_open_nonempty
        (C : Set Cantor) (isOpen_of_mem_countableBasis C.property)
          (nonempty_of_mem_countableBasis C.property)
      exact ⟨t,htC,ht (hBV (hCB htC))⟩
  have hGood : ∀ᶠ x in residual BenchCountableFiberRows, Good x :=
    residual_of_openSurj hGoodMeas.baireMeasurableSet hUpC hUpO hUpS
      ((residual_sections_iff (hGoodMeas.preimage hUpC.measurable).baireMeasurableSet).mpr hGoodPair)
  have hSections := bench_residual_sections (Filter.eventuallyEq_set.mp hEq)
  filter_upwards [hGood,hSections] with x hx hx'
  obtain ⟨B,hBx,hBx'⟩ := hx
  have hBClose : (B : Set Cantor) ⊆ closure (U x) := by
    intro r hr
    rw [mem_closure_iff]
    intro V hVo hrV
    obtain ⟨C, hC, _, hCsub⟩ := (isBasis_countableBasis Cantor).exists_subset_of_mem_open
      (show r ∈ V ∩ (B : Set Cantor) from ⟨hrV,hr⟩)
      (hVo.inter (isOpen_of_mem_countableBasis B.property))
    obtain ⟨t,htC,htU⟩ := hBx' ⟨C,hC⟩ (hCsub.trans inter_subset_right)
    exact ⟨t,(hCsub htC).1,htU⟩
  have hDense : Dense (interior ((B : Set Cantor)ᶜ) ∪ U x) := by
    apply dense_iff_inter_open.mpr
    intro V hVo hn
    by_cases hVB : (V ∩ (B : Set Cantor)).Nonempty
    · obtain ⟨r,hrV,hrB⟩ := hVB
      have hr := mem_closure_iff.mp (hBClose hrB) V hVo hrV
      obtain ⟨t,htV,htU⟩ := hr
      exact ⟨t,htV,Or.inr htU⟩
    · obtain ⟨r,hr⟩ := hn
      have hsub : V ⊆ (B : Set Cantor)ᶜ := fun t ht hh => hVB ⟨t,ht,hh⟩
      exact ⟨r,hr,Or.inl ((interior_maximal hsub hVo) hr)⟩
  refine ⟨B,isOpen_of_mem_countableBasis B.property,hBx,?_⟩
  filter_upwards [hx',residual_of_dense_open (isOpen_interior.union (hU x)) hDense] with r hr ht
  intro hB
  exact hr.mpr (ht.resolve_left (fun h => interior_subset h hB))

/-- For a map with countable image on every single-row slice, generically
the row can be changed locally while preserving the map's value. -/
theorem bench_countableFiber_rowLocallyConstant
    {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y]
    (g : BenchCountableFiberRows → Y) (hg : Measurable g) (n : ℕ)
    (hc : ∀ x : BenchCountableFiberRows, (range (fun r : Cantor => g (Function.update x n r))).Countable) :
    ∀ᶠ x in residual BenchCountableFiberRows, ∃ W : Set Cantor, IsOpen W ∧ x n ∈ W ∧
      ∀ᶠ r in residual Cantor, r ∈ W → g (Function.update x n r) = g x := by
  let P : Set (BenchCountableFiberRows × Cantor) := {p | g (Function.update p.1 n p.2) = g p.1}
  have hP : MeasurableSet P :=
    measurableSet_eq_fun (hg.comp (continuous_update n).measurable) (hg.comp measurable_fst)
  apply bench_localizeRowCover P hP n
  intro x
  let k (r : Cantor) := g (Function.update x n r)
  letI : Countable (range k) := (hc x).to_subtype
  letI : Nonempty (range k) := ⟨⟨k (fun _ => false), mem_range_self _⟩⟩
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (range k)
  have hk : Measurable k := hg.comp (continuous_const.update n continuous_id).measurable
  refine ⟨fun i => {r | k r = (enum i).val},
    fun i => measurableSet_eq_fun hk measurable_const, ?_, ?_⟩
  · intro r
    obtain ⟨i,hi⟩ := hEnum ⟨k r, mem_range_self r⟩
    exact ⟨i,(congrArg Subtype.val hi).symm⟩
  · intro i r t hr ht
    change g (Function.update (Function.update x n r) n t) = g (Function.update x n r)
    rw [Function.update_idem]
    exact ht.trans hr.symm

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCountableFiber

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCountablePower
section
                                          

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchCountablePowerRows := ℕ → Cantor

private structure FreezeStage (S : Set BenchCountablePowerRows) where
  x : BenchCountablePowerRows
  x_mem : x ∈ S
  U : Set BenchCountablePowerRows
  U_open : IsOpen U
  x_mem_U : x ∈ U

/-- Freezing finitely many output coordinates at each step excludes a
reduction of E1 to the countable product of any countable Borel relation. -/
theorem bench_E1_not_borelReducible_countablePower
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : X → X → Prop}
    (hE : ∀ x, {y | E x y}.Countable) :
    ¬ BorelReducible E1 (PowerRel (ι := ℕ) E) := by
  classical
  rintro ⟨f,hf,hred⟩
  obtain ⟨code,hCode,hi⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (i : ℕ) (x : BenchCountablePowerRows) := code (f x i)
  have hG (i : ℕ) : Measurable (g i) := hCode.comp ((measurable_pi_apply i).comp hf)
  have hCount (i n : ℕ) (x : BenchCountablePowerRows) :
      (range (fun r : Cantor => g i (Function.update x n r))).Countable := by
    apply ((hE (f x i)).image code).mono
    rintro _ ⟨r,rfl⟩
    have he : E1 x (Function.update x n r) :=
      ⟨n+1, fun k hk => (Function.update_of_ne (by omega) _ _).symm⟩
    exact ⟨f (Function.update x n r) i, (hred _ _).mp he i, rfl⟩
  let Good (x : BenchCountablePowerRows) : Prop := ∀ i n : ℕ, ∃ W : Set Cantor,
      IsOpen W ∧ x n ∈ W ∧ ∀ᶠ r in residual Cantor, r ∈ W →
        g i (Function.update x n r) = g i x
  have hGood : setOf Good ∈ residual BenchCountablePowerRows :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun n =>
      bench_countableFiber_rowLocallyConstant (g i) (hG i) n (hCount i n)
  let G (x : BenchCountablePowerRows) (i : ℕ) := g i x
  obtain ⟨D,hDG,hDd,hDG'⟩ := bench_measurable_continuousOn_denseGdelta G
    (measurable_pi_lambda _ hG)
  obtain ⟨U,hUo,hUd,hUc,hIn⟩ := mem_residual_iff.mp (residual_of_dense_Gδ hDG hDd)
  letI : Countable U := hUc.to_subtype
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (Option U)
  let Ustep (n : ℕ) : Set BenchCountablePowerRows := (enum n).elim univ Subtype.val
  have hUstep (n : ℕ) : IsOpen (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep,he]
    | some u => simpa [Ustep,he] using hUo u u.property
  have hUstepDense (n : ℕ) : Dense (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep,he]
    | some u => simpa [Ustep,he] using hUd u u.property
  let Needed : Set BenchCountablePowerRows := {x | Good x ∧ ∀ n, x ∈ Ustep n}
  have hNeeded : Needed ∈ residual BenchCountablePowerRows := (Filter.Eventually.and hGood
    (eventually_countable_forall.mpr (fun n => residual_of_dense_open (hUstep n) (hUstepDense n))))
  have hD (x : BenchCountablePowerRows) (hx : ∀ n, x ∈ Ustep n) : x ∈ D := by
    apply hIn
    intro u hu
    obtain ⟨n,hn⟩ := hEnum (some ⟨u,hu⟩)
    simpa [Ustep,hn] using hx n
  obtain ⟨S,hS,hSN,hSRows⟩ := bench_residual_rowClosed hNeeded
  obtain ⟨x₀,hx₀⟩ := (dense_of_mem_residual hS).nonempty
  let first : FreezeStage S := ⟨x₀,hx₀,univ,isOpen_univ,trivial⟩
  let Spec (n : ℕ) (a b : FreezeStage S) :=
    (∀ i, i ≠ n → b.x i = a.x i) ∧ b.x n ≠ a.x n ∧
      closure b.U ⊆ a.U ∩ Ustep n ∧ ∀ i ≤ n, g i b.x = g i a.x
  have advance (n : ℕ) (a : FreezeStage S) : ∃ b, Spec n a b := by
    choose W hWo hWm hW using fun i : Fin (n+1) => (hSN a.x_mem).1 i.val n
    let Q := a.U ∩ Ustep n
    have hQo : IsOpen Q := a.U_open.inter (hUstep n)
    have haQ : a.x ∈ Q := ⟨a.x_mem_U, (hSN a.x_mem).2 n⟩
    let update (r : Cantor) := Function.update a.x n r
    have hu : Continuous update := continuous_const.update n continuous_id
    let V : Set Cantor := (update ⁻¹' Q) ∩ ⋂ i, W i
    have hV : IsOpen V := (hQo.preimage hu).inter (isOpen_iInter_of_finite hWo)
    have hv : a.x n ∈ V := ⟨by simpa only [update, mem_preimage, Function.update_eq_self]
      using haQ, mem_iInter.mpr hWm⟩
    have hAll : ∀ᶠ r in residual Cantor, ∀ i : Fin (n+1), r ∈ W i →
        g i (update r) = g i a.x := eventually_countable_forall.mpr hW
    obtain ⟨r, hrV, hrne, hrS, hrF⟩ := (dense_of_mem_residual
      ((bench_residual_otherRow (a.x n)).and ((hSRows a.x a.x_mem n).and hAll))).inter_open_nonempty
        V hV ⟨_,hv⟩
    obtain ⟨B,hB,hrB,hsub⟩ := normal_exists_closure_subset isClosed_singleton hQo
      (singleton_subset_iff.mpr (show update r ∈ Q from hrV.1))
    let b : FreezeStage S := ⟨update r, hrS, B, hB, hrB (mem_singleton _)⟩
    refine ⟨b, fun i hi => Function.update_of_ne hi _ _, ?_, hsub, ?_⟩
    · simpa [b,update] using hrne
    · intro i hi
      let j : Fin (n+1) := ⟨i, Nat.lt_succ_of_le hi⟩
      exact hrF j (mem_iInter.mp hrV.2 j)
  let stage : ℕ → FreezeStage S := Nat.rec first (fun n a => Classical.choose (advance n a))
  have hStep (n : ℕ) : Spec n (stage n) (stage (n+1)) := Classical.choose_spec (advance n (stage n))
  let z (n : ℕ) : BenchCountablePowerRows := (stage n).x
  have hPast (i n : ℕ) (hn : i+1 ≤ n) : z n i = z (i+1) i := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hStep n).1 i (by omega)).trans ih
  have hFuture (i n : ℕ) (hn : n ≤ i) : z n i = x₀ i := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((hStep n).1 i (by omega)).trans (ih (by omega))
  let y : BenchCountablePowerRows := fun i => z (i+1) i
  have hy : Tendsto z atTop (𝓝 y) := tendsto_pi_nhds.mpr (fun i =>
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i+1,fun n hn => (hPast i n hn).symm⟩))
  have hMono : Antitone (fun n => (stage n).U) := antitone_nat_of_succ_le (fun n =>
    subset_closure.trans ((hStep n).2.2.1.trans inter_subset_left))
  have hyD : y ∈ D := hD y fun n =>
    inter_subset_right ((hStep n).2.2.1 (isClosed_closure.mem_of_tendsto hy
      (eventually_atTop.mpr ⟨n+1, fun m hm => subset_closure (hMono hm (stage m).x_mem_U)⟩)))
  have hlim : Tendsto (fun n => G (z n)) atTop (𝓝 (G y)) :=
    (hDG' y hyD).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hy
      (Filter.Eventually.of_forall (fun n => hD (z n) (hSN (stage n).x_mem).2)))
  have hFreeze (i n : ℕ) (hin : i ≤ n) : g i (z n) = g i (z i) := by
    induction n,hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hStep n).2.2.2 i hn).trans ih
  have hlimRel (i : ℕ) : f y i = f (z i) i := by
    apply hi
    exact tendsto_nhds_unique
      ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i, fun n hn => (hFreeze i n hn).symm⟩))
  have hE1 (n : ℕ) : E1 x₀ (z n) := ⟨n, fun k hk => (hFuture k n hk).symm⟩
  have hxy : E1 x₀ y := (hred _ _).mpr fun i =>
    (hlimRel i).symm ▸ (hred _ _).mp (hE1 i) i
  obtain ⟨n, hn⟩ := hxy
  exact (hStep n).2.1 ((hn n le_rfl).symm.trans (hFuture n n le_rfl).symm)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCountablePower

-- BEGIN COMPLETE MODULE ComparisonProof.BenchOtherArrows
section
                              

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

end
-- END COMPLETE MODULE ComparisonProof.BenchOtherArrows

-- BEGIN COMPLETE MODULE ComparisonProof.BenchHarmonicBlocks
section
                                       
                           
                                                
                                            

set_option autoImplicit false

open Set Function Topology
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev UnitSequences := ℕ → Set.Icc (0 : ℝ) 1

def UnitL1 (x y : UnitSequences) : Prop :=
  Summable fun n : ℕ => |(x n).val - (y n).val|

private abbrev DyadicBlocks := Σ n : ℕ, Fin (2 ^ n)

private def blockIndex (u : DyadicBlocks) : ℕ := 2 ^ u.1 - 1 + u.2.val

private theorem blockIndex_succ (u : DyadicBlocks) : blockIndex u + 1 = 2^u.1 + u.2.val := by
  unfold blockIndex
  have h : 0 < (2:ℕ)^u.1 := by positivity
  omega

private theorem index_log (u : DyadicBlocks) : Nat.log 2 (blockIndex u + 1) = u.1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [blockIndex_succ]
    exact Nat.le_add_right _ _
  · rw [blockIndex_succ, pow_succ]
    have h := u.2.isLt
    omega

private noncomputable def blockEquiv : DyadicBlocks ≃ ℕ := Equiv.ofBijective blockIndex (by
  constructor
  · intro x y h
    have he : x.1 = y.1 := by rw [← index_log x, ← index_log y, h]
    cases x with
    | mk n i =>
      cases y with
      | mk m j =>
        dsimp only at he
        subst m
        have heq : i = j := Fin.ext (Nat.add_left_cancel h)
        cases heq
        rfl
  · intro n
    let k := Nat.log 2 (n+1)
    have hlow : (2:ℕ)^k ≤ n+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    have hhigh : n+1 < (2:ℕ)^(k+1) := Nat.lt_pow_succ_log_self (by decide) (n+1)
    let v : Fin (2^k) := ⟨n+1-2^k, by rw [pow_succ] at hhigh; omega⟩
    refine ⟨⟨k,v⟩, ?_⟩
    have h := blockIndex_succ ⟨k,v⟩
    change blockIndex ⟨k,v⟩ + 1 = (2:ℕ)^k + (n+1-2^k) at h
    omega)

private noncomputable def roundAt (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℕ :=
  ⌊(2 : ℝ) ^ n * x.val⌋₊

private theorem roundAt_bound (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : roundAt n x ≤ 2^n := by
  have hl := Nat.floor_le (show 0 ≤ (2 : ℝ)^n * x.val from mul_nonneg (by positivity) x.property.1)
  have hu : (2 : ℝ)^n * x.val ≤ (2 : ℝ)^n := by
    simpa using mul_le_mul_of_nonneg_left x.property.2 (show 0 ≤ (2 : ℝ)^n by positivity)
  unfold roundAt
  exact_mod_cast hl.trans hu

private noncomputable def rowsCode (x : UnitSequences) (i : ℕ) : Bool :=
  let q := blockEquiv.symm i
  decide (q.2.val < roundAt q.1 (x q.1))

private theorem rowsCode_measurable : Measurable rowsCode := by
  have hR (n : ℕ) : Measurable (roundAt n) := by
    apply measurable_to_countable'
    intro m
    have heq : roundAt n ⁻¹' {m} =
        (fun x : Set.Icc (0 : ℝ) 1 => (2 : ℝ)^n * x.val) ⁻¹'
          Set.Ico (m : ℝ) ((m : ℝ)+1) := by
      ext x
      exact Nat.floor_eq_iff (mul_nonneg (by positivity) x.property.1)
    rw [heq]
    exact (measurable_const.mul measurable_subtype_coe) measurableSet_Ico
  apply measurable_pi_lambda
  intro i
  let q := blockEquiv.symm i
  exact (measurable_of_countable (fun a : ℕ => decide (q.2.val < a))).comp
    ((hR q.1).comp (measurable_pi_apply q.1))

private noncomputable def diffWeight (x y : UnitSequences) (u : DyadicBlocks) : ℝ :=
  if decide (u.2.val < roundAt u.1 (x u.1)) = decide (u.2.val < roundAt u.1 (y u.1))
  then 0 else 1 / ((blockIndex u : ℝ) + 1)

private theorem diffWeight_nonneg (x y : UnitSequences) (u : DyadicBlocks) :
    0 ≤ diffWeight x y u := by unfold diffWeight; split <;> positivity

private theorem block_summable_iff (x y : UnitSequences) :
    SummableSymmetricDifference (rowsCode x) (rowsCode y) ↔
      Summable fun n : ℕ => ∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩ := by
  have hE : SummableSymmetricDifference (rowsCode x) (rowsCode y) ↔ Summable (diffWeight x y) := by
    unfold SummableSymmetricDifference
    rw [← blockEquiv.summable_iff]
    apply Iff.of_eq
    congr 1
    funext u
    have he : blockEquiv u = blockIndex u := rfl
    have hc (z : UnitSequences) :
        rowsCode z (blockEquiv u) = decide (u.2.val < roundAt u.1 (z u.1)) := by
      unfold rowsCode
      rw [Equiv.symm_apply_apply]
    change (if rowsCode x (blockEquiv u) = rowsCode y (blockEquiv u)
      then 0 else 1 / ((blockEquiv u : ℝ)+1)) = diffWeight x y u
    rw [hc x, hc y, he]
    rfl
  rw [hE, summable_sigma_of_nonneg (diffWeight_nonneg x y)]
  simp only [tsum_fintype]
  exact ⟨And.right, fun h => ⟨fun _ => (hasSum_fintype _).summable, h⟩⟩

private theorem thresholdDiffCount {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j : Fin N, (if decide (j.val < a) = decide (j.val < b) then 0 else (1 : ℝ)) =
      (b : ℝ) - (a : ℝ) := by
  have hcond (j : ℕ) :
      (if decide (j < a) = decide (j < b) then 0 else (1 : ℝ)) =
        if j ∈ Finset.Ico a b then 1 else 0 := by
    by_cases ha : j < a <;> by_cases hb : j < b
    · simp [ha, hb]
    · omega
    · simp [ha, hb, le_of_not_gt ha]
    · simp [ha, hb]
  rw [Fin.sum_univ_eq_sum_range (fun j => if decide (j < a) = decide (j < b) then 0 else (1 : ℝ))]
  simp only [hcond, Finset.sum_boole, Finset.filter_mem_eq_inter]
  have him : Finset.range N ∩ Finset.Ico a b = Finset.Ico a b := by
    apply Finset.inter_eq_right.mpr
    intro j hj
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hbN)
  rw [him, Nat.card_Ico, Nat.cast_sub hab]

private theorem prefixDiffCount {N a b : ℕ} (haN : a ≤ N) (hbN : b ≤ N) :
    ∑ j : Fin N, (if decide (j.val < a) = decide (j.val < b) then 0 else (1 : ℝ)) =
      |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with hab | hba
  · rw [thresholdDiffCount hab hbN, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hab)
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
    simpa only [eq_comm] using thresholdDiffCount hba haN

private theorem harmonic_le (u : DyadicBlocks) :
    1 / (2 * (2 : ℝ)^u.1) ≤ 1 / ((blockIndex u : ℝ)+1) ∧
      1 / ((blockIndex u : ℝ)+1) ≤ 1 / (2 : ℝ)^u.1 := by
  have heq : (blockIndex u : ℝ)+1 = (2:ℝ)^u.1 + u.2.val := by
    exact_mod_cast blockIndex_succ u
  rw [heq]
  have hr : (u.2.val : ℝ) ≤ (2 : ℝ)^u.1 := by exact_mod_cast u.2.isLt.le
  constructor <;> apply one_div_le_one_div_of_le <;> nlinarith

private theorem blockWeights (x y : UnitSequences) (n : ℕ) :
    |(roundAt n (x n) : ℝ) - roundAt n (y n)| / (2 * (2 : ℝ)^n) ≤
        ∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩ ∧
      (∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩) ≤
        |(roundAt n (x n) : ℝ) - roundAt n (y n)| / (2 : ℝ)^n := by
  let F (j : Fin (2^n)) : ℝ :=
    if decide (j.val < roundAt n (x n)) = decide (j.val < roundAt n (y n)) then 0 else 1
  have hcount : (∑ j, F j) = |(roundAt n (x n) : ℝ) - roundAt n (y n)| :=
    prefixDiffCount (roundAt_bound n (x n)) (roundAt_bound n (y n))
  rw [← hcount, div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  constructor <;> apply Finset.sum_le_sum <;> intro j _
  · by_cases hj : decide (j.val < roundAt n (x n)) = decide (j.val < roundAt n (y n))
    · simp only [diffWeight, F, if_pos hj, zero_mul, le_refl]
    · simpa only [diffWeight, F, if_neg hj, one_mul, one_div] using (harmonic_le ⟨n,j⟩).1
  · by_cases hj : decide (j.val < roundAt n (x n)) = decide (j.val < roundAt n (y n))
    · simp only [diffWeight, F, if_pos hj, zero_mul, le_refl]
    · simpa only [diffWeight, F, if_neg hj, one_mul, one_div] using (harmonic_le ⟨n,j⟩).2

private theorem rounding_error (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    |(roundAt n x : ℝ) / (2 : ℝ)^n - x.val| ≤ 1 / (2 : ℝ)^n := by
  have hC : 0 < (2 : ℝ)^n := by positivity
  have h₁ := Nat.floor_le (show 0 ≤ (2 : ℝ)^n * x.val from mul_nonneg hC.le x.property.1)
  have h₂ := Nat.lt_floor_add_one ((2 : ℝ)^n * x.val)
  have hl : x.val - 1 / (2 : ℝ)^n ≤ (roundAt n x : ℝ) / (2 : ℝ)^n := by
    apply (le_div_iff₀ hC).mpr
    rw [sub_mul, div_mul_cancel₀ _ hC.ne']
    change _ ≤ (⌊(2 : ℝ)^n * x.val⌋₊ : ℝ)
    nlinarith
  have hu : (roundAt n x : ℝ) / (2 : ℝ)^n ≤ x.val := by
    apply (div_le_iff₀ hC).mpr
    simpa only [roundAt, mul_comm] using h₁
  rw [abs_le]
  have hnon : 0 ≤ 1 / (2 : ℝ)^n := by positivity
  exact ⟨by linarith, by linarith⟩

theorem bench_unitL1_borelReducible_E2 :
    BorelReducible UnitL1 SummableSymmetricDifference := by
  refine ⟨rowsCode, rowsCode_measurable, fun x y => ?_⟩
  rw [block_summable_iff]
  let d (n : ℕ) := |(x n).val - (y n).val|
  let a (n : ℕ) := |(roundAt n (x n) : ℝ) - roundAt n (y n)| / (2 : ℝ)^n
  let b (n : ℕ) := ∑ j : Fin (2^n), diffWeight x y ⟨n,j⟩
  let err (n : ℕ) := 2 * (1 / (2 : ℝ)^n)
  have hErr : Summable err := by
    simpa [err, one_div, inv_pow] using summable_geometric_two.mul_left (2 : ℝ)
  have hA (n : ℕ) : a n ≤ d n + err n ∧ d n ≤ a n + err n := by
    have C : 0 < (2 : ℝ)^n := by positivity
    have h₁ := rounding_error n (x n)
    have h₂ := rounding_error n (y n)
    have hdiff :
        (roundAt n (x n) : ℝ) / (2 : ℝ)^n - roundAt n (y n) / (2 : ℝ)^n =
          ((roundAt n (x n) : ℝ) - roundAt n (y n)) / (2 : ℝ)^n := by ring
    let g := ((roundAt n (x n) : ℝ) / (2 : ℝ)^n - (x n).val) -
        ((roundAt n (y n) : ℝ) / (2 : ℝ)^n - (y n).val)
    have hgap : |g| ≤ err n := by
      have h := abs_add_le ((roundAt n (x n) : ℝ) / (2 : ℝ)^n - (x n).val)
        (-((roundAt n (y n) : ℝ) / (2 : ℝ)^n - (y n).val))
      rw [← sub_eq_add_neg, abs_neg] at h
      exact h.trans (by dsimp [err]; linarith)
    have hEq : a n = |(roundAt n (x n) : ℝ) / (2 : ℝ)^n -
        roundAt n (y n) / (2 : ℝ)^n| := by
      rw [hdiff, abs_div, abs_of_pos C]
    rw [hEq]
    have ha : (roundAt n (x n) : ℝ) / (2 : ℝ)^n - roundAt n (y n) / (2 : ℝ)^n =
        ((x n).val - (y n).val) + g := by dsimp [g]; ring
    rw [ha]
    have hreverse : |(x n).val - (y n).val| ≤
        |(x n).val - (y n).val + g| + |g| := by
      simpa only [add_neg_cancel_right, abs_neg] using
        abs_add_le ((x n).val - (y n).val + g) (-g)
    exact ⟨(abs_add_le _ _).trans (add_le_add_right hgap _),
      hreverse.trans (add_le_add_right hgap _)⟩
  have hB (n : ℕ) : b n ≤ a n ∧ a n / 2 ≤ b n := by
    obtain ⟨h₁,h₂⟩ := blockWeights x y n
    exact ⟨h₂, by simpa only [a, div_div, mul_comm] using h₁⟩
  constructor
  · intro hd
    exact Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun j _ => diffWeight_nonneg x y ⟨n,j⟩))
      (fun n => (hB n).1.trans (hA n).1) (hd.add hErr)
  · intro hb
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      ((hb.mul_left (2 : ℝ)).add hErr)
    have h := (hB n).2
    linarith [(hA n).2]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchHarmonicBlocks

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCube
section
                                    
                           

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev RealSeq := ℕ → ℝ
abbrev UnitCube := ℕ → Set.Icc (-1 : ℝ) 1

instance : Nonempty UnitCube :=
  ⟨fun _ => ⟨0, by norm_num⟩⟩

private instance : PolishSpace (Set.Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace

theorem bench_unitCube_baire : BaireSpace UnitCube := inferInstance

def cubeVector (h : UnitCube) : RealSeq := fun i => (h i).val

theorem continuous_cubeVector : Continuous cubeVector :=
  continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))

def cubeEndpoint (p : RealSeq × UnitCube) : RealSeq := p.1 + cubeVector p.2

theorem continuous_cubeEndpoint : Continuous cubeEndpoint :=
  continuous_fst.add (continuous_cubeVector.comp continuous_snd)

theorem isOpenMap_cubeEndpoint : IsOpenMap cubeEndpoint := by
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨x, h⟩, hp, rfl⟩
  obtain ⟨U, V, hUo, hx, _hVo, hh, hSub⟩ := mem_nhds_prod_iff'.mp (hS.mem_nhds hp)
  let e := Homeomorph.addRight (cubeVector h)
  have hOpen : IsOpen (e '' U) := e.isOpenMap _ hUo
  refine mem_of_superset (hOpen.mem_nhds ?_) ?_
  · exact ⟨x, hx, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z, h), hSub ⟨hz, hh⟩, rfl⟩

theorem cube_boundedDifference (p : RealSeq × UnitCube) :
    BoundedDifference p.1 (cubeEndpoint p) := by
  refine ⟨1, fun i => ?_⟩
  have hp : -1 ≤ (p.2 i).val ∧ (p.2 i).val ≤ 1 := (p.2 i).property
  change |p.1 i - (p.1 i + (p.2 i).val)| ≤ 1
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2]

/-- On a rectangle of input points and bounded perturbations, a fixed crop
equation witnesses their common future throughout the continuity domain. -/
theorem bench_cube_crop_rectangle {d : ℕ}
    (f : RealSeq → Quadrant d → Cantor)
    (hRel : ∀ x y, BoundedDifference x y → ShiftRel d Cantor (f x) (f y))
    {D : Set RealSeq} (hDG : IsGδ D) (hDd : Dense D) (hf : ContinuousOn f D) :
    ∃ (U : Set RealSeq) (V : Set UnitCube) (x₀ : RealSeq) (h₀ : UnitCube)
      (a b : Quadrant d),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ h₀ ∈ V ∧
      ∀ x ∈ U, ∀ h ∈ V,
        x ∈ D → x + cubeVector h ∈ D →
          forward a (f x) = forward b (f (x + cubeVector h)) := by
  let W := {p : RealSeq × UnitCube | p.1 ∈ D ∧ cubeEndpoint p ∈ D}
  have hWG : IsGδ W := (isGδ_induced continuous_fst hDG).inter
    (isGδ_induced continuous_cubeEndpoint hDG)
  have hWD : Dense W := Dense.inter_of_Gδ (isGδ_induced continuous_fst hDG)
    (isGδ_induced continuous_cubeEndpoint hDG)
    (hDd.preimage isOpenMap_fst) (hDd.preimage isOpenMap_cubeEndpoint)
  let xW (p : W) : D := ⟨p.val.1, p.property.1⟩
  let yW (p : W) : D := ⟨cubeEndpoint p.val, p.property.2⟩
  have hxW : Continuous xW := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hyW : Continuous yW := (continuous_cubeEndpoint.comp continuous_subtype_val).subtype_mk _
  have hfD : Continuous (fun z : D => f z.val) := continuousOn_iff_continuous_restrict.mp hf
  have hClosed (a b : Quadrant d) : IsClosed
      {p : W | forward a (f p.val.1) = forward b (f (cubeEndpoint p.val))} :=
    isClosed_eq ((forward_continuous a).comp (hfD.comp hxW))
      ((forward_continuous b).comp (hfD.comp hyW))
  let Index := Quadrant d × Quadrant d
  choose C hC hCEq using fun u : Index =>
    Topology.IsInducing.subtypeVal.isClosed_iff.mp (hClosed u.1 u.2)
  have hWC : W ⊆ ⋃ i, C i := by
    intro p hp
    obtain ⟨a, b, hab⟩ := hRel p.1 (cubeEndpoint p) (cube_boundedDifference p)
    exact mem_iUnion.mpr ⟨(a, b),
      (Set.ext_iff.mp (hCEq (a, b)) (⟨p, hp⟩ : W)).mpr hab⟩
  obtain ⟨p, hp⟩ := (hWG.dense_iUnion_interior_of_closed hWD hC hWC).nonempty
  obtain ⟨⟨a, b⟩, hab⟩ := mem_iUnion.mp hp
  obtain ⟨U, V, hUo, hx, hVo, hh, hUV⟩ := mem_nhds_prod_iff'.mp
    (isOpen_interior.mem_nhds hab)
  refine ⟨U, V, p.1, p.2, a, b, hUo, hx, hVo, hh, fun x hx' h hh' hxD hyD => ?_⟩
  have hmem : (x, h) ∈ C (a, b) := interior_subset (hUV ⟨hx', hh'⟩)
  exact (Set.ext_iff.mp (hCEq (a, b)) (⟨(x, h), hxD, hyD⟩ : W)).mp hmem

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCube

-- BEGIN COMPLETE MODULE ComparisonProof.BenchTailPerturb
section
                                
                                     
                                     

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

def rationalVector (s : ℕ →₀ ℚ) : RealSeq := fun i => s i

theorem rationalVector_zero : rationalVector 0 = 0 := by
  ext i
  simp [rationalVector]

theorem rationalVector_add (t s : ℕ →₀ ℚ) :
    rationalVector (t + s) = rationalVector t + rationalVector s := by
  funext i
  simp [rationalVector]

def VanishesOn (I : Finset ℕ) (s : ℕ →₀ ℚ) : Prop := ∀ i ∈ I, s i = 0

theorem vanishesOn_nsmul {I : Finset ℕ} {s : ℕ →₀ ℚ} (hs : VanishesOn I s) (n : ℕ) :
    VanishesOn I (n • s) := by
  intro i hi
  simp [hs i hi]

theorem bench_rational_small_steps {I : Finset ℕ} {q : ℕ →₀ ℚ} (hq : VanishesOn I q) :
    ∃ (s : ℕ →₀ ℚ) (n : ℕ), VanishesOn I s ∧
      (∀ i, |rationalVector s i| ≤ 1) ∧ n • s = q := by
  classical
  have hqBound (i : ℕ) : ∃ n : ℕ, |(q i : ℝ)| ≤ n := exists_nat_ge _
  choose M hM using hqBound
  let N := q.support.sup M + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let s : ℕ →₀ ℚ := (N : ℚ)⁻¹ • q
  refine ⟨s, N, ?_, ?_, ?_⟩
  · intro i hi
    simp [s, hq i hi]
  · intro i
    by_cases hi : i ∈ q.support
    · have hb : |(q i : ℝ)| ≤ N := (hM i).trans (by
        exact_mod_cast (Finset.le_sup (f := M) hi).trans (Nat.le_succ _))
      have heq : rationalVector s i = (q i : ℝ) / N := by
        simp [s, rationalVector, div_eq_mul_inv, mul_comm]
      rw [heq, abs_div, abs_of_pos hNR]
      exact (div_le_one hNR).mpr hb
    · have hq0 : q i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [s, rationalVector, hq0]
  · ext i
    simp [s, nsmul_eq_mul, hNQ]

/-- Retain the finitely many selected coordinates of the first sequence. -/
def spliceTail (I : Finset ℕ) (x y : RealSeq) : RealSeq := I.piecewise x y

theorem continuous_spliceTail (I : Finset ℕ) :
    Continuous (fun p : RealSeq × RealSeq => spliceTail I p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ I
  · simpa [spliceTail, Finset.piecewise, h] using (continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : RealSeq × RealSeq → RealSeq))
  · simpa [spliceTail, Finset.piecewise, h] using (continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : RealSeq × RealSeq → RealSeq))

private def spliceHomeo (I : Finset ℕ) : (RealSeq × RealSeq) ≃ₜ (RealSeq × RealSeq) where
  toFun p := (spliceTail I p.1 p.2, spliceTail I p.2 p.1)
  invFun p := (spliceTail I p.1 p.2, spliceTail I p.2 p.1)
  left_inv p := Prod.ext
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
  right_inv p := Prod.ext
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
  continuous_toFun := (continuous_spliceTail I).prodMk
    ((continuous_spliceTail I).comp (continuous_snd.prodMk continuous_fst))
  continuous_invFun := (continuous_spliceTail I).prodMk
    ((continuous_spliceTail I).comp (continuous_snd.prodMk continuous_fst))

theorem isOpenMap_spliceTail (I : Finset ℕ) :
    IsOpenMap (fun p : RealSeq × RealSeq => spliceTail I p.1 p.2) :=
  isOpenMap_fst.comp (spliceHomeo I).isOpenMap

theorem bench_tail_generically_unbounded (I : Finset ℕ) (x : RealSeq) :
    ∀ᶠ y in residual RealSeq, ¬ BoundedDifference x (spliceTail I x y) := by
  classical
  have step (m : ℕ) : ∀ᶠ y in residual RealSeq,
      ∃ i, (m : ℝ) < |x i - spliceTail I x y i| := by
    let U : Set RealSeq := {y | ∃ i, (m : ℝ) < |x i - spliceTail I x y i|}
    change U ∈ residual RealSeq
    apply residual_of_dense_open
    · have heq : U = ⋃ i : ℕ, {y | (m : ℝ) < |x i - spliceTail I x y i|} := by
        ext y
        simp [U]
      rw [heq]
      exact isOpen_iUnion fun i =>
        isOpen_lt continuous_const ((continuous_const.sub
          ((continuous_apply i).comp
            ((continuous_spliceTail I).comp (continuous_const.prodMk continuous_id)))).abs)
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hy⟩ := hVn
      let z : RealSeq := fun i => x i + m + 1
      obtain ⟨J, hJ⟩ := exists_finset_piecewise_mem_of_mem_nhds (hVo.mem_nhds hy) z
      let i := (I ∪ J).sup id + 1
      have hi : i ∉ I ∪ J := fun h => by
        have hle : i ≤ (I ∪ J).sup id := Finset.le_sup (f := id) h
        omega
      have hI : i ∉ I := fun h => hi (Finset.mem_union_left J h)
      have hJ' : i ∉ J := fun h => hi (Finset.mem_union_right I h)
      refine ⟨J.piecewise y z, hJ, i, ?_⟩
      simp only [spliceTail, Finset.piecewise, if_neg hI, if_neg hJ', z]
      have hsub : x i - (x i + (m : ℝ) + 1) = -(m + 1 : ℝ) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      linarith
  filter_upwards [eventually_countable_forall.mpr step] with y hy
  intro h
  obtain ⟨M, hM⟩ := h
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge M
  obtain ⟨i, hi⟩ := hy m
  exact (lt_irrefl _) ((hM i).trans_lt (hm.trans_lt hi))

theorem bench_rational_tail_closure (I : Finset ℕ) (x y : RealSeq)
    (hy : ∀ i ∈ I, y i = x i) :
    y ∈ closure {z | ∃ q : ℕ →₀ ℚ, VanishesOn I q ∧ z = x + rationalVector q} := by
  classical
  rw [mem_closure_iff]
  intro U hUo hyU
  obtain ⟨J, W, hWo, hWy, hWU⟩ := bench_open_cylinder hUo hyU
  have fields (i : ℕ) : ∃ r : ℚ, x i + (r : ℝ) ∈ W i := by
    let V := (fun a : ℝ => x i + a) ⁻¹' W i
    have hVo : IsOpen V := (hWo i).preimage (continuous_const.add continuous_id)
    have hn : V.Nonempty := ⟨y i - x i, by
      change x i + (y i - x i) ∈ W i
      simpa [add_comm] using hWy i⟩
    obtain ⟨_, hv, ⟨r, rfl⟩⟩ :=
      (show Dense (Set.range (fun q : ℚ => (q : ℝ))) from Rat.denseRange_cast).inter_open_nonempty
        V hVo hn
    exact ⟨r, hv⟩
  choose q hq using fields
  let t := J \ I
  let s : ℕ →₀ ℚ := Finsupp.onFinset t (fun i => if i ∈ t then q i else 0)
    (by intro a h; by_contra! hn; exact h (if_neg hn))
  have hs_apply (i : ℕ) : s i = if i ∈ t then q i else 0 := rfl
  have hsI : VanishesOn I s := by
    intro i hi
    rw [hs_apply, if_neg]
    exact fun ht => (Finset.mem_sdiff.mp ht).2 hi
  refine ⟨x + rationalVector s, hWU ?_, s, hsI, rfl⟩
  intro i hi
  by_cases hI : i ∈ I
  · have hsi := hsI i hI
    simpa [rationalVector, hsi, hy i hI] using hWy i
  · have ht : i ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hi, hI⟩
    simpa only [Pi.add_apply, rationalVector, hs_apply, if_pos ht] using hq i

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchTailPerturb

-- BEGIN COMPLETE MODULE ComparisonProof.BenchWeightedReverse
section
                                       
                                            

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private def SmallTail (I : Finset ℕ) (s : ℕ →₀ ℚ) : Prop :=
  VanishesOn I s ∧ ∀ i, |rationalVector s i| ≤ 1

private theorem overlap_open {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i)
    {s : ℕ →₀ ℚ} (hs : SmallTail I s) :
    ∃ V : Set UnitCube, IsOpen V ∧ V.Nonempty ∧
      ∀ h ∈ V, ∃ h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          cubeVector h = rationalVector s + cubeVector h' := by
  classical
  let V : Set UnitCube := Set.pi (↑I) W ∩
    ⋂ i ∈ s.support, {h | (h i).val - rationalVector s i ∈ Set.Ioo (-1 : ℝ) 1}
  have hVo : IsOpen V := (isOpen_set_pi I.finite_toSet (fun i _ => hW i)).inter
    (isOpen_biInter_finset fun i _ =>
      isOpen_Ioo.preimage (((continuous_apply i).comp continuous_cubeVector).sub continuous_const))
  have hS (i : ℕ) : -1 ≤ rationalVector s i ∧ rationalVector s i ≤ 1 :=
    abs_le.mp (hs.2 i)
  let h : UnitCube := fun i =>
    if i ∈ I then h₀ i else ⟨rationalVector s i / 2, by
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩⟩
  have hMem : h ∈ V := by
    constructor
    · intro i hi
      have hI := Finset.mem_coe.mp hi
      simpa [h, hI] using hh₀ i
    · simp only [mem_iInter, mem_setOf_eq]
      intro i hi
      have hI : i ∉ I := fun hm => (Finsupp.mem_support_iff.mp hi) (hs.1 i hm)
      rw [show (h i).val = rationalVector s i / 2 by simp [h, hI]]
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩
  refine ⟨V, hVo, ⟨h, hMem⟩, ?_⟩
  intro g hg
  have hgI (i : ℕ) : (g i).val - rationalVector s i ∈ Set.Icc (-1 : ℝ) 1 := by
    by_cases hi : i ∈ s.support
    · have hop := mem_iInter.mp (mem_iInter.mp hg.2 i) hi
      exact ⟨hop.1.le, hop.2.le⟩
    · simp [rationalVector, Finsupp.notMem_support_iff.mp hi, (g i).property]
  let g' : UnitCube := fun i => ⟨(g i).val - rationalVector s i, hgI i⟩
  refine ⟨g', hg.1, ?_, ?_⟩
  · intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : g' i = g i := Subtype.ext (by simp [g', rationalVector, hs.1 i hi'])
    exact heq ▸ hg.1 i hi
  · funext i
    change (g i).val = rationalVector s i + ((g i).val - rationalVector s i)
    ring

private theorem generic_overlap {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i) {D : Set RealSeq} (hD : D ∈ residual RealSeq) :
    ∀ᶠ x in residual RealSeq, ∀ s : ℕ →₀ ℚ, SmallTail I s →
      ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          x + cubeVector h ∈ D ∧ cubeVector h = rationalVector s + cubeVector h' := by
  letI : BaireSpace UnitCube := bench_unitCube_baire
  apply eventually_countable_forall.mpr
  intro s
  by_cases hs : SmallTail I s
  · obtain ⟨V, hVo, hVn, hV⟩ := overlap_open hW hh₀ hs
    have hSec : ∀ᶠ x in residual RealSeq,
        ∀ᶠ h in residual UnitCube, x + cubeVector h ∈ D :=
      bench_residual_sections
        (bench_preimage_residual continuous_cubeEndpoint isOpenMap_cubeEndpoint hD)
    filter_upwards [hSec] with x hx _
    obtain ⟨h, hhV, hhD⟩ := (dense_of_mem_residual hx).inter_open_nonempty V hVo hVn
    obtain ⟨h', hW₁, hW₂, heq⟩ := hV h hhV
    exact ⟨h, h', hW₁, hW₂, hhD, heq⟩
  · exact Filter.Eventually.of_forall (fun _ h => (hs h).elim)

/-- If a Borel map sends bounded perturbations to common futures, it cannot
keep an entire residual family in every finite-coordinate fiber unrelated. -/
theorem bench_boundedHom_tail_obstruction (d : ℕ)
    (f : RealSeq → Quadrant d → Cantor)
    (hf : Measurable f)
    (hHom : ∀ x y, BoundedDifference x y → ShiftRel d Cantor (f x) (f y))
    (hFar : ∀ K x, ∀ᶠ y in residual RealSeq,
      ¬ ShiftRel d Cantor (f x) (f (spliceTail K x y))) : False := by
  classical
  obtain ⟨D, hDG, hDd, hDf⟩ := bench_measurable_continuousOn_denseGdelta f hf
  have hD : D ∈ residual RealSeq := residual_of_dense_Gδ hDG hDd
  obtain ⟨U, V, x₀, h₀, a, b, hUo, hU₀, hVo, hV₀, hRect⟩ :=
    bench_cube_crop_rectangle f hHom hDG hDd hDf
  obtain ⟨I, W, hWo, hW₀, hWV⟩ := bench_open_cylinder hVo hV₀
  obtain ⟨J, Q, hQo, hQ₀, hQU⟩ := bench_open_cylinder hUo hU₀
  let K := I ∪ J
  have hGO := generic_overlap (I := I) hWo hW₀ hD
  have translated : ∀ᶠ x in residual RealSeq, ∀ t : ℕ →₀ ℚ,
      (x + rationalVector t ∈ D) ∧
      (∀ s : ℕ →₀ ℚ, SmallTail I s → ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          (x + rationalVector t) + cubeVector h ∈ D ∧
            cubeVector h = rationalVector s + cubeVector h') := by
    apply eventually_countable_forall.mpr
    intro t
    let e := Homeomorph.addRight (rationalVector t)
    exact bench_preimage_residual e.continuous e.isOpenMap (Filter.Eventually.and hD hGO)
  have hSplice : ∀ᶠ x in residual RealSeq,
      ∀ᶠ y in residual RealSeq, spliceTail K x y ∈ D :=
    bench_residual_sections (bench_preimage_residual
      (continuous_spliceTail K) (isOpenMap_spliceTail K) hD)
  let U' := Set.pi (↑J) Q
  have hU'o : IsOpen U' := isOpen_set_pi J.finite_toSet (fun i _ => hQo i)
  have hU'n : U'.Nonempty := ⟨x₀, fun i _ => hQ₀ i⟩
  obtain ⟨x, hxU, hxT, hxS⟩ :=
    (dense_of_mem_residual (translated.and hSplice)).inter_open_nonempty U' hU'o hU'n
  have hxD : x ∈ D := by simpa [rationalVector_zero] using (hxT 0).1
  have stay {t : ℕ →₀ ℚ} (ht : VanishesOn K t) : x + rationalVector t ∈ U := by
    apply hQU
    intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : (x + rationalVector t) i = x i := by
      simp [rationalVector, ht i (Finset.mem_union_right I hi')]
    rw [heq]
    exact hxU i hi
  have oneStep (t s : ℕ →₀ ℚ) (ht : VanishesOn K t) (hs : SmallTail K s) :
      forward a (f (x + rationalVector t)) =
        forward a (f (x + rationalVector (t + s))) := by
    have hsI : SmallTail I s :=
      ⟨fun i hi => hs.1 i (Finset.mem_union_left J hi), hs.2⟩
    obtain ⟨h, h', hhV, hh'V, hhD, heq⟩ := (hxT t).2 s hsI
    have hts : VanishesOn K (t + s) := by
      intro i hi
      simp [ht i hi, hs.1 i hi]
    have hEq : (x + rationalVector t) + cubeVector h =
        (x + rationalVector (t + s)) + cubeVector h' := by
      rw [heq, rationalVector_add]
      ac_rfl
    have hh'D : (x + rationalVector (t + s)) + cubeVector h' ∈ D := hEq ▸ hhD
    rw [hRect _ (stay ht) _ (hWV hhV) (hxT t).1 hhD,
      hRect _ (stay hts) _ (hWV hh'V) (hxT (t + s)).1 hh'D, hEq]
  have tailEqual (q : ℕ →₀ ℚ) (hq : VanishesOn K q) :
      forward a (f x) = forward a (f (x + rationalVector q)) := by
    obtain ⟨s, n, hs, hSmall, rfl⟩ := bench_rational_small_steps hq
    clear hq
    induction n with
    | zero => simp [rationalVector_zero]
    | succ n ih =>
      rw [succ_nsmul]
      exact ih.trans (oneStep _ _ (vanishesOn_nsmul hs n) ⟨hs, hSmall⟩)
  obtain ⟨y, hyD, hyFar⟩ := (dense_of_mem_residual
    (hxS.and (hFar K x))).nonempty
  let z := spliceTail K x y
  have hzD : z ∈ D := hyD
  have hClose : z ∈ closure {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} :=
    bench_rational_tail_closure K x z (fun i hi => by simp [z, spliceTail, hi])
  have hfClosed : IsClosed {z' : D | forward a (f z'.val) = forward a (f x)} :=
    isClosed_eq ((forward_continuous a).comp
      (continuousOn_iff_continuous_restrict.mp hDf)) continuous_const
  obtain ⟨B, hB, hBEq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hfClosed
  have hSub : {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} ⊆ B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Set.ext_iff.mp hBEq (⟨x + rationalVector q, (hxT q).1⟩ : D)).mpr
      (tailEqual q hq).symm
  have hzB := (closure_minimal hSub hB) hClose
  exact hyFar ⟨a, a, ((Set.ext_iff.mp hBEq (⟨z, hzD⟩ : D)).mp hzB).symm⟩

private noncomputable def radius (i : ℕ) : ℝ := ((1 : ℝ) / 2) ^ i

private theorem radius_pos (i : ℕ) : 0 < radius i := by unfold radius; positivity

private noncomputable def scaled (x : RealSeq) : RealSeq := fun i => radius i * x i

private noncomputable def scaling : RealSeq ≃ₜ RealSeq where
  toFun := scaled
  invFun x i := x i / radius i
  left_inv x := funext (fun i => by simp [scaled, (radius_pos i).ne'])
  right_inv x := funext (fun i => by
    change radius i * (x i / radius i) = x i
    field_simp [(radius_pos i).ne'])
  continuous_toFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (continuous_apply i).div_const _

private theorem scaled_splice (I : Finset ℕ) (x y : RealSeq) :
    scaled (spliceTail I x y) = spliceTail I (scaled x) (scaled y) := by
  funext i
  by_cases hi : i ∈ I <;> simp [scaled, spliceTail, Finset.piecewise, hi]

private theorem scaled_abs_diff (x y : RealSeq) (i : ℕ) :
    |scaled x i - scaled y i| = radius i * |x i - y i| := by
  rw [scaled, scaled, ← mul_sub, abs_mul, abs_of_pos (radius_pos i)]

private theorem bounded_of_null (x : RealSeq) (hx : Tendsto x atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ i, |x i| ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx 1 zero_lt_one)
  let s : ℝ := ∑ j ∈ Finset.range N, |x j|
  refine ⟨s + 1, fun i => ?_⟩
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hi : i < N
  · have hh : |x i| ≤ s := Finset.single_le_sum (f := fun j => |x j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hi)
    linarith
  · have hh : |x i| < 1 := by simpa [Real.dist_eq] using hN i (le_of_not_gt hi)
    linarith

theorem bench_modC0_implies_boundedDifference {x y : RealSeq} (h : ModC0 x y) :
    BoundedDifference x y := bounded_of_null (fun i => x i - y i) h

theorem bench_modLp_implies_boundedDifference {p : ℝ} (hp : 1 ≤ p)
    {x y : RealSeq} (h : ModLp p x y) : BoundedDifference x y := by
  obtain ⟨M, hM⟩ := bounded_of_null (fun i => |x i - y i| ^ p) h.tendsto_atTop_zero
  refine ⟨max M 1, fun i => ?_⟩
  by_cases hi : |x i - y i| ≤ 1
  · exact hi.trans (le_max_right _ _)
  · have hpow : |x i - y i| ≤ |x i - y i| ^ p := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hi) hp)
    have hMp : |x i - y i| ^ p ≤ M := (le_abs_self _).trans (hM i)
    exact hpow.trans (hMp.trans (le_max_left _ _))

private theorem scaled_modC0 {x y : RealSeq} (h : BoundedDifference x y) :
    ModC0 (scaled x) (scaled y) := by
  obtain ⟨M, hM⟩ := h
  have hR : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hRM : Tendsto (fun i => radius i * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hR.mul_const M
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ hRM
  intro i
  rw [Real.norm_eq_abs, scaled_abs_diff]
  exact mul_le_mul_of_nonneg_left (hM i) (radius_pos i).le

private theorem scaled_modLp {p : ℝ} (hp : 1 ≤ p)
    {x y : RealSeq} (h : BoundedDifference x y) : ModLp p (scaled x) (scaled y) := by
  obtain ⟨M, hM⟩ := h
  have hs : Summable (fun i => radius i * M ^ p) := summable_geometric_two.mul_right _
  apply Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (abs_nonneg _) _) _ hs
  intro i
  rw [scaled_abs_diff, Real.mul_rpow (radius_pos i).le (abs_nonneg _)]
  have hr₁ : radius i ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hrp : radius i ^ p ≤ radius i := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (radius_pos i) hr₁ hp
  exact mul_le_mul hrp (Real.rpow_le_rpow (abs_nonneg _) (hM i) (by linarith))
    (Real.rpow_nonneg (abs_nonneg _) _) (radius_pos i).le

theorem bench_geometricScaling_modL1 {x y : RealSeq} (h : BoundedDifference x y) :
    Summable (fun i => |((1 : ℝ) / 2) ^ i * x i - ((1 : ℝ) / 2) ^ i * y i|) := by
  simpa only [ModLp, scaled, radius, Real.rpow_one] using scaled_modLp le_rfl h

private theorem not_reduce_scaled {d : ℕ} {R : RealSeq → RealSeq → Prop}
    (hSmall : ∀ x y, BoundedDifference x y → R (scaled x) (scaled y))
    (hLarge : ∀ x y, R x y → BoundedDifference x y) :
    ¬ BorelReducible R (ShiftRel d Cantor) := by
  rintro ⟨f, hf, hr⟩
  apply bench_boundedHom_tail_obstruction d (f ∘ scaled) (hf.comp scaling.continuous.measurable)
  · intro x y h
    exact (hr _ _).mp (hSmall x y h)
  · intro I x
    have hGeneric := bench_preimage_residual scaling.continuous scaling.isOpenMap
      (bench_tail_generically_unbounded I (scaled x))
    filter_upwards [hGeneric] with y hy
    intro hed
    apply hy
    change BoundedDifference (scaled x) (spliceTail I (scaled x) (scaled y))
    rw [← scaled_splice]
    exact hLarge _ _ ((hr _ _).mpr hed)

theorem bench_modC0_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible ModC0 (ShiftRel d Cantor) :=
  not_reduce_scaled (fun _ _ => scaled_modC0) (fun _ _ => bench_modC0_implies_boundedDifference)

theorem bench_modLp_not_borelReducible_shift (d : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    ¬ BorelReducible (ModLp p) (ShiftRel d Cantor) :=
  not_reduce_scaled (fun _ _ => scaled_modLp hp) (fun _ _ => bench_modLp_implies_boundedDifference hp)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.BenchWeightedReverse

-- BEGIN COMPLETE MODULE ComparisonProof.BenchHarmonicReverse
section
                                          
                                           

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)

private theorem clamp_lipschitz : LipschitzWith 1 clamp := by
  have hmin : LipschitzWith 1 (fun x : ℝ => min x 1) := by
    simpa only [one_mul, Function.comp_apply] using
      lipschitzWith_min.comp (LipschitzWith.prodMk_right (α := ℝ) (1 : ℝ))
  have hmax : LipschitzWith 1 (fun x : ℝ => max 0 x) := by
    simpa only [one_mul, Function.comp_apply] using
      lipschitzWith_max.comp (LipschitzWith.prodMk_left (β := ℝ) (0 : ℝ))
  simpa only [clamp, one_mul, Function.comp_apply] using hmax.comp hmin

private noncomputable def weight (i : ℕ) : ℝ := ((1 : ℝ)/2)^i

private noncomputable def clamped (x : RealSeq) (i : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨clamp (weight i * x i), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clamped_continuous : Continuous clamped := continuous_pi fun i =>
  (clamp_lipschitz.continuous.comp (continuous_const.mul (continuous_apply i))).subtype_mk _

private theorem clamped_small {x y : RealSeq} (h : BoundedDifference x y) :
    UnitL1 (clamped x) (clamped y) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _
    (bench_geometricScaling_modL1 h)
  intro i
  simpa only [clamped, Real.dist_eq, weight, NNReal.coe_one, one_mul] using
    (clamp_lipschitz.dist_le_mul (weight i * x i) (weight i * y i))

private theorem residual_clamped_large (K : Finset ℕ) (x : RealSeq) :
    ∀ᶠ y in residual RealSeq, ¬ UnitL1 (clamped x) (clamped (spliceTail K x y)) := by
  classical
  let far (y : RealSeq) (i : ℕ) : Prop :=
    1 / 4 < |(clamped x i).val - (clamped (spliceTail K x y) i).val|
  have hOne (N : ℕ) : ∀ᶠ y in residual RealSeq, ∃ i, N ≤ i ∧ far y i := by
    let W : Set RealSeq := {y | ∃ i, N ≤ i ∧ far y i}
    change W ∈ residual RealSeq
    apply residual_of_dense_open
    · have heq : W = ⋃ i : ℕ, ⋃ _ : N ≤ i, {y | far y i} := by ext y; simp [W]
      rw [heq]
      refine isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_lt continuous_const ?_
      exact (continuous_const.sub (continuous_subtype_val.comp
        ((continuous_apply i).comp (clamped_continuous.comp
          ((continuous_spliceTail K).comp (continuous_const.prodMk continuous_id)))))).abs
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hy⟩ := hVn
      let v : RealSeq := fun i =>
        if (clamped x i).val ≤ 1/2 then (weight i)⁻¹ else 0
      obtain ⟨J, hJ⟩ := exists_finset_piecewise_mem_of_mem_nhds (hVo.mem_nhds hy) v
      let i := (K ∪ J).sup id + N + 1
      have hi : i ∉ K ∪ J := fun h => by
        have hle : i ≤ (K ∪ J).sup id := Finset.le_sup (f := id) h
        omega
      have hK : i ∉ K := fun h => hi (Finset.mem_union_left J h)
      have hJ' : i ∉ J := fun h => hi (Finset.mem_union_right K h)
      refine ⟨J.piecewise y v, hJ, i, by dsimp [i]; omega, ?_⟩
      have hv : (spliceTail K x (J.piecewise y v)) i = v i := by
        simp [spliceTail, hK, hJ']
      change 1/4 < |(clamped x i).val - clamp (weight i * (spliceTail K x (J.piecewise y v)) i)|
      rw [hv]
      have hW : weight i ≠ 0 := by unfold weight; positivity
      have hx : (clamped x i).val ∈ Set.Icc (0:ℝ) 1 := (clamped x i).property
      by_cases h : (clamped x i).val ≤ 1/2
      · simp only [v, if_pos h, mul_inv_cancel₀ hW, clamp, min_self, max_eq_right zero_le_one]
        have hnon : (clamped x i).val - 1 ≤ 0 := sub_nonpos.mpr hx.2
        rw [abs_of_nonpos hnon]
        linarith
      · simp only [v, if_neg h, mul_zero, clamp, min_eq_left zero_le_one, max_self, sub_zero,
          abs_of_nonneg hx.1]
        linarith
  filter_upwards [eventually_countable_forall.mpr hOne] with y hy
  intro h
  have hLim := Metric.tendsto_nhds.mp h.tendsto_atTop_zero (1/4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLim
  obtain ⟨i, hi, hf⟩ := hy N
  have hval := hN i hi
  rw [Real.dist_eq, sub_zero, abs_abs] at hval
  exact (not_lt_of_ge hval.le) hf

theorem bench_unitL1_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible UnitL1 (ShiftRel d Cantor) := by
  rintro ⟨f, hf, hred⟩
  refine bench_boundedHom_tail_obstruction d (f ∘ clamped)
    (hf.comp clamped_continuous.measurable) ?_ ?_
  · intro x y h
    exact (hred _ _).mp (clamped_small h)
  · intro I x
    filter_upwards [residual_clamped_large I x] with y hy
    exact fun h => hy ((hred _ _).mpr h)

theorem bench_E2_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible SummableSymmetricDifference (ShiftRel d Cantor) :=
  fun h => bench_unitL1_not_borelReducible_shift d (bench_unitL1_borelReducible_E2.trans h)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchHarmonicReverse

-- BEGIN COMPLETE MODULE ComparisonProof.BenchAdditiveWitnesses
section
                                     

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

end
-- END COMPLETE MODULE ComparisonProof.BenchAdditiveWitnesses

-- BEGIN COMPLETE MODULE ComparisonProof.BenchC0Forward
section
                                             
                                                 
                                     

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped ZeroAtInfty

namespace HypersmoothCounterexamples.Comparisons

private abbrev Czero := C₀(ℕ, ℝ)

private theorem nat_cocompact : cocompact ℕ = atTop := by
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

private def ofNull (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 0)) : Czero :=
  ⟨⟨z, continuous_of_discreteTopology⟩, nat_cocompact.symm ▸ hz⟩

private abbrev RationalPrefix := Σ n : ℕ, Fin n → ℚ

private def rPrefix (s : RationalPrefix) : Czero :=
  ofNull (fun i => if hi : i < s.1 then (s.2 ⟨i,hi⟩ : ℝ) else 0)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨s.1, fun j hj => by simp [not_lt_of_ge hj]⟩))

private theorem c0_separable : SeparableSpace Czero := by
  apply SeparableSpace.of_denseRange rPrefix
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hT : Tendsto (fun i => f i) atTop (𝓝 0) := nat_cocompact ▸ f.zero_at_infty'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hT (ε/2) (by positivity))
  have hq (i : Fin N) : ∃ q : ℚ, dist (f i.val) (q : ℝ) < ε/2 := by
    obtain ⟨z,hz,⟨q,rfl⟩⟩ := Rat.denseRange_cast.inter_open_nonempty (Metric.ball (f i.val) (ε/2))
      Metric.isOpen_ball ⟨f i.val, Metric.mem_ball_self (by positivity)⟩
    exact ⟨q, by simpa only [Metric.mem_ball, dist_comm] using hz⟩
  choose q hq' using hq
  let s : RationalPrefix := ⟨N,q⟩
  refine ⟨rPrefix s, ⟨s,rfl⟩, ?_⟩
  have hNorm : dist f (rPrefix s) ≤ ε/2 := by
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro i
    change dist (f i) (if h : i < N then (q ⟨i,h⟩ : ℝ) else 0) ≤ ε/2
    by_cases hi : i < N
    · simpa only [dif_pos hi] using (hq' ⟨i, hi⟩).le
    · simpa only [dif_neg hi] using (hN i (le_of_not_gt hi)).le
  exact lt_of_le_of_lt hNorm (by linarith)

private def c0Coe : Czero →+ (ℕ → ℝ) where
  toFun f i := f i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem bench_E1_not_borelReducible_ModC0 : ¬ BorelReducible E1 ModC0 := by
  letI : SeparableSpace Czero := c0_separable
  letI : PolishSpace Czero := ⟨⟩
  letI : MeasurableSpace Czero := borel Czero
  letI : BorelSpace Czero := ⟨rfl⟩
  have hm : Continuous c0Coe := continuous_pi fun i => by
    apply LipschitzWith.continuous (K := 1)
    intro a b
    simp only [ENNReal.coe_one, one_mul]
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    exact @BoundedContinuousFunction.dist_coe_le_dist ℕ ℝ _ _ a.toBCF b.toBCF i
  apply bench_E1_not_borelReducible_cosets c0Coe hm (fun _ _ h =>
    ZeroAtInftyContinuousMap.ext (fun i => congrFun h i))
  intro x y
  constructor
  · intro h
    have hn : Tendsto (fun i => y i - x i) atTop (𝓝 0) := by
      simpa only [neg_sub, neg_zero] using h.neg
    exact ⟨ofNull _ hn, funext (fun i => sub_add_cancel (y i) (x i))⟩
  · rintro ⟨a, ha⟩
    have hdiff : (fun i => x i - y i) = fun i => -(a i) := by
      funext i
      have h := congrFun ha i
      change a i + x i = y i at h
      linarith
    have hd : Tendsto (fun i => a i) atTop (𝓝 0) := nat_cocompact ▸ a.zero_at_infty'
    simpa only [ModC0, hdiff, neg_zero] using hd.neg

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchC0Forward

-- BEGIN COMPLETE MODULE ComparisonProof.BenchLpForward
section
                                             
                                         
                                     

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal

namespace HypersmoothCounterexamples.Comparisons

private abbrev RealLp (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

private abbrev RationalPattern := Σ s : Finset ℕ, s → ℚ

private noncomputable def lpApprox (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (r : RationalPattern) : RealLp p :=
  ∑ i ∈ r.1.attach, lp.single p i.val (r.2 i : ℝ)

private theorem realLp_separable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SeparableSpace (RealLp p) := by
  classical
  apply SeparableSpace.of_denseRange (lpApprox p)
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hSum := lp.hasSum_single hp f
  have hEv : ∀ᶠ s : Finset ℕ in atTop,
      dist (∑ i ∈ s, lp.single p i (f i)) f < ε/2 :=
    Metric.tendsto_nhds.mp hSum (ε/2) (by positivity)
  obtain ⟨s, hs⟩ := hEv.exists
  let δ := ε / (2 * (s.card + 1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hq (i : s) : ∃ q : ℚ, dist (f i.val) (q : ℝ) < δ := by
    obtain ⟨z,hz,⟨q,rfl⟩⟩ := Rat.denseRange_cast.inter_open_nonempty (Metric.ball (f i.val) δ)
      Metric.isOpen_ball ⟨f i.val, Metric.mem_ball_self hδ⟩
    exact ⟨q, by simpa only [Metric.mem_ball, dist_comm] using hz⟩
  choose q hq' using hq
  let r : RationalPattern := ⟨s, q⟩
  refine ⟨lpApprox p r, ⟨r, rfl⟩, ?_⟩
  have hA : dist f (∑ i ∈ s.attach, lp.single p i.val (f i.val)) < ε/2 := by
    rw [Finset.sum_attach s (fun i => lp.single p i (f i))]
    rw [dist_comm f]
    exact hs
  have hp₀ : 0 < p := zero_lt_one.trans_le Fact.out
  have hB : dist (∑ i ∈ s.attach, lp.single p i.val (f i.val)) (lpApprox p r) ≤
      (s.card : ℝ) * δ := by
    change dist (∑ i ∈ s.attach, lp.single p i.val (f i.val))
      (∑ i ∈ s.attach, lp.single (E := fun _ : ℕ => ℝ) p i.val (q i : ℝ)) ≤
        (s.card : ℝ) * δ
    calc
      _ ≤ ∑ _ ∈ s.attach, δ := by
        apply dist_sum_sum_le_of_le
        intro i _
        have ht := (hq' i).le
        simpa only [dist_eq_norm, ← lp.single_sub, lp.norm_single hp₀] using ht
      _ = _ := by simp
  have hBound : (s.card : ℝ) * δ ≤ ε/2 := by
    have h₁ : (s.card : ℝ) * δ ≤ (s.card + 1 : ℝ) * δ := by gcongr; linarith
    have h₂ : (s.card + 1 : ℝ) * δ = ε/2 := by
      dsimp [δ]
      field_simp
    exact h₁.trans h₂.le
  exact (dist_triangle _ _ _).trans_lt (by linarith [hA, hB, hBound])

private def lpCoe (p : ℝ≥0∞) [Fact (1 ≤ p)] : RealLp p →+ (ℕ → ℝ) where
  toFun f i := f i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem bench_E1_not_borelReducible_ModLp (p : ℝ) (hp : 1 ≤ p) :
    ¬ BorelReducible E1 (ModLp p) := by
  let q := ENNReal.ofReal p
  have hp₀ : 0 ≤ p := by linarith
  have hReal : q.toReal = p := ENNReal.toReal_ofReal hp₀
  letI : Fact (1 ≤ q) := ⟨by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  letI : SeparableSpace (RealLp q) := realLp_separable q ENNReal.ofReal_ne_top
  letI : PolishSpace (RealLp q) := ⟨⟩
  letI : MeasurableSpace (RealLp q) := borel _
  letI : BorelSpace (RealLp q) := ⟨rfl⟩
  have hm : Continuous (lpCoe q) := continuous_pi fun i =>
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) q i).continuous
  apply bench_E1_not_borelReducible_cosets (lpCoe q) hm (fun _ _ h => Subtype.ext h)
  intro x y
  have hpos : 0 < q.toReal := by rw [hReal]; linarith
  constructor
  · intro h
    have ha : Memℓp (fun i => y i - x i) q := by
      apply (memℓp_gen_iff hpos).mpr
      simpa only [Real.norm_eq_abs, hReal, abs_sub_comm] using h
    exact ⟨⟨_, ha⟩, funext (fun i => sub_add_cancel (y i) (x i))⟩
  · rintro ⟨a, ha⟩
    have hdiff : (fun i => x i - y i) = fun i => -(a i) := by
      funext i
      have h := congrFun ha i
      change a i + x i = y i at h
      linarith
    have hs := (memℓp_gen_iff hpos).mp (lp.memℓp a)
    have hs' : Summable (fun i => |a i| ^ p) := by
      simpa only [Real.norm_eq_abs, hReal] using hs
    change Summable (fun i => |x i - y i| ^ p)
    convert hs' using 1
    funext i
    rw [congrFun hdiff i, abs_neg]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchLpForward

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMeasureTV
section
                                          
                                                     
                                                               
                                            

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal symmDiff

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchMeasureTVProba := ProbabilityMeasure Cantor
private abbrev BenchMeasureTVRows := ℕ → Cantor

theorem bench_cantor_clopens_countable : Countable (Clopens Cantor) := by
  classical
  have h (s : Clopens Cantor) : ∃ t : Finset (countableBasis Cantor),
      s.1 = (Subtype.val '' (t : Set (countableBasis Cantor))).sUnion :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
      (isBasis_countableBasis Cantor) s.1 s.2.1.isCompact s.2.2
  let code (s : Clopens Cantor) := (h s).choose
  have hInj : Injective code := by
    intro s t (he : (h s).choose = (h t).choose)
    ext1
    change s.carrier = t.carrier
    rw [(h s).choose_spec, (h t).choose_spec, he]
  exact hInj.countable

def TVClose (ε : ℝ) (μ ν : BenchMeasureTVProba) : Prop :=
  ∀ C : Clopens Cantor, |μ.toMeasure.real C - ν.toMeasure.real C| ≤ ε

theorem tvClose_measurable {X : Type*} [MeasurableSpace X] {f g : X → BenchMeasureTVProba}
    (hf : Measurable f) (hg : Measurable g) (ε : ℝ) :
    MeasurableSet {x | TVClose ε (f x) (g x)} := by
  letI : Countable (Clopens Cantor) := bench_cantor_clopens_countable
  simp only [TVClose, setOf_forall]
  refine MeasurableSet.iInter fun C => measurableSet_le ?_ measurable_const
  have h (k : X → BenchMeasureTVProba) (hk : Measurable k) :
    Measurable (fun x => (k x).toMeasure.real C) :=
    ((Measure.measurable_coe C.isClopen.isOpen.measurableSet).comp
      (measurable_subtype_coe.comp hk)).ennreal_toReal
  exact continuous_abs.measurable.comp ((h f hf).sub (h g hg))

theorem tvClose_symm {ε : ℝ} {μ ν : BenchMeasureTVProba} (h : TVClose ε μ ν) : TVClose ε ν μ :=
  fun C => by rw [abs_sub_comm (ν.toMeasure.real C) (μ.toMeasure.real C)]; exact h C

theorem tvClose_triangle {ε δ : ℝ} {μ ν υ : BenchMeasureTVProba}
    (h : TVClose ε μ ν) (h' : TVClose δ ν υ) : TVClose (ε+δ) μ υ :=
  fun C => (abs_sub_le _ _ _).trans (add_le_add (h C) (h' C))

private theorem cantor_clopen_approx (μ : Measure Cantor) [IsFiniteMeasure μ]
    {S : Set Cantor} (hS : MeasurableSet S) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Clopens Cantor, μ (S ∆ C) < ε := by
  have hhalf : ε/2 ≠ 0 := by simp [hε]
  obtain ⟨A,hAS,hAc,hAm⟩ := hS.exists_isCompact_diff_lt (measure_ne_top μ S) hhalf
  obtain ⟨B,hSB,hBo,_,hBm⟩ := hS.exists_isOpen_diff_lt (measure_ne_top μ S) hhalf
  obtain ⟨C,hCc,hAC,hCB⟩ := exists_clopen_of_closed_subset_open hAc.isClosed hBo
    (hAS.trans hSB)
  refine ⟨⟨C,hCc⟩, ?_⟩
  have hh : S ∆ C ⊆ (S \ A) ∪ (B \ S) := by
    rintro x (⟨hxS,hxC⟩ | ⟨hxC,hxS⟩)
    · exact Or.inl ⟨hxS, fun hxA => hxC (hAC hxA)⟩
    · exact Or.inr ⟨hCB hxC,hxS⟩
  apply (measure_mono hh).trans_lt ((measure_union_le _ _).trans_lt ?_)
  exact (ENNReal.add_lt_add hAm hBm).trans_le (by rw [ENNReal.add_halves])

theorem tvClose_apply_measurable {ε : ℝ} {μ ν : BenchMeasureTVProba} (h : TVClose ε μ ν)
    {A : Set Cantor} (hA : MeasurableSet A) :
    |μ.toMeasure.real A - ν.toMeasure.real A| ≤ ε := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let η := μ.toMeasure + ν.toMeasure
  have hd : ENNReal.ofReal (δ/2) ≠ 0 := by simp [show 0 < δ/2 by positivity]
  obtain ⟨C,hC⟩ := cantor_clopen_approx η hA hd
  have hCmeas : MeasurableSet (C : Set Cantor) := C.isClopen.isOpen.measurableSet
  have hc₀ : μ.toMeasure.real (A ∆ C) ≤ δ/2 := by
    rw [measureReal_def]
    have hl : μ.toMeasure (A ∆ C) ≤ η (A ∆ C) := by
      simp only [η, Measure.add_apply, le_self_add]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hl.trans hC.le))
  have hc₁ : ν.toMeasure.real (A ∆ C) ≤ δ/2 := by
    rw [measureReal_def]
    have hl : ν.toMeasure (A ∆ C) ≤ η (A ∆ C) := by
      simp only [η, Measure.add_apply, le_add_self]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hl.trans hC.le))
  have hu := (abs_measureReal_sub_le_measureReal_symmDiff (μ := μ.toMeasure)
    hA.nullMeasurableSet hCmeas.nullMeasurableSet).trans hc₀
  have hv := (abs_measureReal_sub_le_measureReal_symmDiff (μ := ν.toMeasure)
    hA.nullMeasurableSet hCmeas.nullMeasurableSet).trans hc₁
  have ht := (abs_sub_le (μ.toMeasure.real A) (μ.toMeasure.real C) (ν.toMeasure.real A)).trans
    (add_le_add_right (abs_sub_le (μ.toMeasure.real C) (ν.toMeasure.real C)
      (ν.toMeasure.real A)) _)
  rw [abs_sub_comm (ν.toMeasure.real C) (ν.toMeasure.real A)] at ht
  linarith [h C]

private noncomputable def rnLp (ν μ : BenchMeasureTVProba) : Lp ℝ 1 ν.toMeasure :=
  (memLp_one_iff_integrable.mpr (integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (ν := ν.toMeasure) (measure_ne_top μ.toMeasure univ)))).toLp
      (fun x => (μ.toMeasure.rnDeriv ν.toMeasure x).toReal)

private theorem integral_rnLp (ν μ : BenchMeasureTVProba) (h : μ.toMeasure ≪ ν.toMeasure)
    {A : Set Cantor} (hA : MeasurableSet A) :
    ∫ x in A, rnLp ν μ x ∂ν.toMeasure = μ.toMeasure.real A := by
  unfold rnLp
  rw [setIntegral_congr_ae hA ((MemLp.coeFn_toLp _).mono fun _ hx _ => hx)]
  rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hA,
    Measure.withDensity_rnDeriv_eq _ _ h]

private theorem tvClose_of_rnDist (ν μ ξ : BenchMeasureTVProba)
    (hμ : μ.toMeasure ≪ ν.toMeasure) (hξ : ξ.toMeasure ≪ ν.toMeasure) :
    TVClose (dist (rnLp ν μ) (rnLp ν ξ)) μ ξ := by
  intro A
  have hA : MeasurableSet (A : Set Cantor) := A.isClopen.isOpen.measurableSet
  rw [← integral_rnLp ν μ hμ hA, ← integral_rnLp ν ξ hξ hA, dist_eq_norm,
    L1.norm_eq_integral_norm]
  have hSum : ∫ x in A, (rnLp ν μ - rnLp ν ξ) x ∂ν.toMeasure =
      (∫ x in A, rnLp ν μ x ∂ν.toMeasure) - ∫ x in A, rnLp ν ξ x ∂ν.toMeasure := by
    have hEq := Lp.coeFn_sub (rnLp ν μ) (rnLp ν ξ)
    rw [setIntegral_congr_ae hA (hEq.mono fun _ hx _ => hx)]
    change (∫ x in (A : Set Cantor), rnLp ν μ x - rnLp ν ξ x ∂ν.toMeasure) = _
    exact integral_sub (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn
  rw [← hSum, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (L1.integrable_coeFn _).norm (Eventually.of_forall (fun _ => norm_nonneg _)))

/-- Measurable images in one absolute-continuity class admit countable
measurable covers by sets of arbitrarily small total variation diameter. -/
theorem tvClose_countable_cover {X : Type*} [MeasurableSpace X] [Nonempty X]
    (f : X → BenchMeasureTVProba) (hf : Measurable f) (ν : BenchMeasureTVProba)
    (hν : ∀ x, (f x).toMeasure ≪ ν.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set X, (∀ i, MeasurableSet (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      ∀ i x y, x ∈ V i → y ∈ V i → TVClose ε (f x) (f y) := by
  classical
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let k := rnLp ν ∘ f
  letI : Nonempty (range k) := ⟨⟨k (Classical.choice ‹Nonempty X›),mem_range_self _⟩⟩
  obtain ⟨q, hq⟩ := exists_dense_seq (range k)
  have hName (i : ℕ) : ∃ x, k x = (q i).val := (q i).property
  choose c hc using hName
  let V (i : ℕ) : Set X := {x | TVClose (ε/2) (f x) (f (c i))}
  refine ⟨V, fun _ => tvClose_measurable hf measurable_const _, ?_, ?_⟩
  · intro x
    let s : range k := ⟨k x,mem_range_self x⟩
    obtain ⟨u, hu, ⟨i,rfl⟩⟩ := hq.inter_open_nonempty (Metric.ball s (ε/2))
      Metric.isOpen_ball ⟨s,Metric.mem_ball_self (by positivity)⟩
    have hd : dist (k x) (k (c i)) ≤ ε/2 := by
      rw [hc i]
      rw [dist_comm]
      exact (show dist (q i) s < ε/2 from hu).le
    exact ⟨i, fun A => (tvClose_of_rnDist ν _ _ (hν x) (hν (c i)) A).trans hd⟩
  · intro i x y hx hy
    have h := tvClose_triangle hx (tvClose_symm hy)
    convert h using 1
    ring

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMeasureTV

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMeasureAccuracy
section
                                     

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace HypersmoothCounterexamples.Comparisons

/-- Finite absolute continuity gives a uniform modulus on measurable sets. -/
theorem bench_ac_uniform {μ ν : Measure Cantor} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Set Cantor, MeasurableSet A → ν.real A ≤ δ → μ.real A ≤ ε := by
  let w (x : Cantor) := (μ.rnDeriv ν x).toReal
  have hw : Measurable w := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let S (n : ℕ) : Set Cantor := {x | (n : ℝ) < w x}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const hw
  have hMono : Antitone S := fun n m hnm _ hx => (by exact_mod_cast hnm : (n : ℝ) ≤ m).trans_lt hx
  have hEmpty : (⋂ n, S n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    obtain ⟨n : ℕ,hn⟩ := exists_nat_ge (w x)
    exact (not_lt_of_ge hn) (mem_iInter.mp hx n)
  have ht : Tendsto (fun n => μ (S n)) atTop (𝓝 0) := by
    simpa only [hEmpty, measure_empty] using tendsto_measure_iInter_atTop
      (μ := μ) (fun n => (hS n).nullMeasurableSet) hMono ⟨0,measure_ne_top _ _⟩
  have he : (0 : ℝ≥0∞) < ENNReal.ofReal (ε/2) := by simpa using (half_pos hε)
  obtain ⟨M,hM⟩ := ((tendsto_order.mp ht).2 _ he).exists
  have hTail : μ.real (S M) ≤ ε/2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hM.le
  let δ := ε / (2 * ((M : ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,fun A hA hsmall => ?_⟩
  have hT : MeasurableSet (A \ S M) := hA.diff (hS M)
  have hI : μ.real (A \ S M) = ∫ x in A \ S M, w x ∂ν := by
    rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hT,
      Measure.withDensity_rnDeriv_eq _ _ h]
  have hMain : μ.real (A \ S M) ≤ (M : ℝ) * ν.real A := by
    rw [hI]
    have hInt : IntegrableOn w (A \ S M) ν :=
      Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ _)
    calc
      _ ≤ ∫ _ in A \ S M, (M : ℝ) ∂ν := setIntegral_mono_on hInt
        (integrable_const _).integrableOn hT (fun x hx => le_of_not_gt hx.2)
      _ = ν.real (A \ S M) * (M : ℝ) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ν.real A * (M : ℝ) :=
        mul_le_mul_of_nonneg_right (measureReal_mono (μ := ν) diff_subset) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ν.real A := mul_comm _ _
  have hScaled : (M : ℝ) * δ ≤ ε/2 := by
    have heq : ((M : ℝ)+1) * δ = ε/2 := by dsimp [δ]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  have hs : A ⊆ (A \ S M) ∪ S M := by
    intro x hx
    by_cases h : x ∈ S M
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (by
    have hA' := hMain.trans ((mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)).trans hScaled)
    linarith))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMeasureAccuracy

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMeasureForward
section
                                           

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

end
-- END COMPLETE MODULE ComparisonProof.BenchMeasureForward

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMeasureLower
section
                                       
                                            

set_option autoImplicit false

open Set Function MeasureTheory
open scoped ENNReal

namespace HypersmoothCounterexamples.Comparisons

private noncomputable def atomWeight (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-1 - (n : ℤ))

private theorem atomWeight_pos (n : ℕ) : 0 < atomWeight n := by
  unfold atomWeight
  exact ENNReal.zpow_pos (by norm_num) (by norm_num) _

private noncomputable def atomLaw (x : ℕ → Cantor) : Measure Cantor :=
  Measure.sum fun n : ℕ => atomWeight n • Measure.dirac (x n)

private theorem atomLaw_probability (x : ℕ → Cantor) : IsProbabilityMeasure (atomLaw x) := by
  refine ⟨?_⟩
  rw [atomLaw, Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one] using
    ENNReal.tsum_two_zpow_neg_add_one

private theorem atomLaw_measurable : Measurable atomLaw := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [atomLaw, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
  exact Measurable.tsum (fun n => measurable_const.mul
    ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_pi_apply n))))

private theorem atomLaw_null_iff (x : ℕ → Cantor) {A : Set Cantor} (hA : MeasurableSet A) :
    atomLaw x A = 0 ↔ ∀ n : ℕ, x n ∉ A := by
  classical
  rw [atomLaw, Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  constructor
  · intro h n hn
    have hz := h n
    simp [hn, (atomWeight_pos n).ne'] at hz
  · intro h n
    simp [h n]

theorem bench_equalCountableSets_to_equivalentCantorMeasures :
    BorelReducible EqualCountableSets EquivalentCantorMeasures := by
  let code (x : ℕ → Cantor) : ProbabilityMeasure Cantor := ⟨atomLaw x, atomLaw_probability x⟩
  refine ⟨code, atomLaw_measurable.subtype_mk, fun x y => ?_⟩
  constructor
  · intro h
    have mono {q r : ℕ → Cantor} (h₀ : range q ⊆ range r) :
        (atomLaw q).AbsolutelyContinuous (atomLaw r) := by
      apply Measure.AbsolutelyContinuous.mk
      intro A hA hz
      rw [atomLaw_null_iff q hA]
      intro n hn
      obtain ⟨m,hm⟩ := h₀ (mem_range_self n)
      exact (atomLaw_null_iff r hA).mp hz m (hm ▸ hn)
    exact ⟨mono h.le, mono h.ge⟩
  · rintro ⟨hxy, hyx⟩
    have mono {q r : ℕ → Cantor} (h₀ : (atomLaw q).AbsolutelyContinuous (atomLaw r)) :
        range q ⊆ range r := by
      rintro _ ⟨n,rfl⟩
      by_contra hz
      have hR : atomLaw r {q n} = 0 := (atomLaw_null_iff r (measurableSet_singleton _)).mpr
        (fun m hm => hz ⟨m,hm⟩)
      exact ((atomLaw_null_iff q (measurableSet_singleton _)).mp (h₀ hR) n) (mem_singleton _)
    exact (mono hxy).antisymm (mono hyx)

theorem bench_equivalentCantorMeasures_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible EquivalentCantorMeasures (ShiftRel d Cantor) :=
  fun h => bench_e3_not_borelReducible_shift d
    (bench_E3_to_equalCountableSets.trans (bench_equalCountableSets_to_equivalentCantorMeasures.trans h))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMeasureLower

-- BEGIN COMPLETE MODULE ComparisonProof.BenchFreeBernoulli
section
                                                 
                                          
                                         
                                                        
                                            

set_option autoImplicit false

open Set Filter Function Topology MeasureTheory
open scoped Topology ENNReal

namespace HypersmoothCounterexamples.Comparisons.BernoulliWitness

abbrev Group := FreeGroup (Fin 2)
abbrev Ambient := Group → Cantor
abbrev Letter := Fin 2 × Bool

instance : Countable Group := by unfold Group FreeGroup; infer_instance

def letterGroup (a : Letter) : Group := if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹

def reverseLetter (a : Letter) : Letter := (a.1, !a.2)

theorem letterGroup_reverse (a : Letter) : letterGroup (reverseLetter a) = (letterGroup a)⁻¹ := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [reverseLetter, letterGroup]

def shift (g : Group) (x : Ambient) : Ambient := fun h => x (g⁻¹ * h)

@[simp] theorem shift_one (x : Ambient) : shift 1 x = x := by ext h; simp [shift]

theorem shift_mul (g h : Group) (x : Ambient) : shift g (shift h x) = shift (g*h) x := by
  ext k; simp [shift, mul_inv_rev, mul_assoc]

theorem shift_continuous (g : Group) : Continuous (shift g) :=
  continuous_pi fun _ => continuous_apply _

def Free (x : Ambient) : Prop := ∀ g : Group, shift g x = x → g = 1

abbrev X := Subtype Free

theorem free_measurable : MeasurableSet (setOf Free) := by
  change MeasurableSet {x : Ambient | ∀ g : Group, shift g x = x → g = 1}
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro g
  by_cases hg : g = 1
  · simp [hg]
  · simp only [hg, imp_false]
    exact (measurableSet_eq_fun (shift_continuous g).measurable measurable_id).compl

instance : StandardBorelSpace X := free_measurable.standardBorel

theorem free_shift (g : Group) {x : Ambient} (hx : Free x) : Free (shift g x) := by
  intro h hh
  have he : shift (g⁻¹*h*g) x = x := by
    calc
      _ = shift g⁻¹ (shift h (shift g x)) := by simp only [shift_mul, mul_assoc]
      _ = x := by rw [hh,shift_mul,inv_mul_cancel,shift_one]
  have hg := hx _ he
  have hmul := congrArg (fun z => g*z*g⁻¹) hg
  simpa [mul_assoc] using hmul

instance : MulAction Group X where
  smul g x := ⟨shift g x.val, free_shift g x.property⟩
  one_smul x := Subtype.ext (shift_one x.val)
  mul_smul g h x := Subtype.ext (shift_mul g h x.val).symm

theorem smul_free (g : Group) (x : X) (h : g • x = x) : g = 1 :=
  x.property g (congrArg Subtype.val h)

theorem smul_measurable (g : Group) : Measurable (fun x : X => g • x) :=
  ((shift_continuous g).measurable.comp measurable_subtype_coe).subtype_mk

def Orbit (x y : X) : Prop := ∃ g : Group, g • x = y

theorem orbit_equivalence : Equivalence Orbit := by
  refine ⟨fun x => ⟨1,one_smul _ _⟩, ?_, ?_⟩
  · rintro _ _ ⟨g,rfl⟩
    exact ⟨g⁻¹, inv_smul_smul _ _⟩
  · rintro _ _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h*g, mul_smul _ _ _⟩

theorem orbit_countableBorel : IsCountableBorelRel Orbit := by
  refine ⟨orbit_equivalence, ?_, ?_⟩
  · change MeasurableSet {p : X × X | ∃ g : Group, g • p.1 = p.2}
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun g =>
      measurableSet_eq_fun ((smul_measurable g).comp measurable_fst) measurable_snd
  · intro x
    exact countable_range (fun g : Group => g • x)

noncomputable section

def bitLaw : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac true + (1/2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure bitLaw := by
  constructor
  norm_num [bitLaw, ENNReal.inv_two_add_inv_two]

private theorem bitLaw_singleton (b : Bool) : bitLaw {b} = (1/2 : ℝ≥0∞) := by
  cases b <;> norm_num [bitLaw, Measure.dirac_apply]

private theorem halfPow_tendsto : Tendsto (fun n : ℕ => (1/2 : ℝ≥0∞)^n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2), ENNReal.ofReal_zero,
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] using ENNReal.tendsto_ofReal hr

def cantorLaw : Measure Cantor := Measure.infinitePi (fun _ : ℕ => bitLaw)

instance : IsProbabilityMeasure cantorLaw := by unfold cantorLaw; infer_instance

private theorem cantorLaw_singleton (x : Cantor) : cantorLaw {x} = 0 := by
  have step (n : ℕ) : cantorLaw {x} ≤ (1/2 : ℝ≥0∞)^n := by
    let s := Finset.range n
    have hsub : ({x} : Set Cantor) ⊆ Set.pi (s : Set ℕ) (fun i => {x i}) := by
      rintro y rfl
      simp
    calc
      cantorLaw {x} ≤ cantorLaw (Set.pi (s : Set ℕ) (fun i => {x i})) := measure_mono hsub
      _ = ∏ i ∈ s, bitLaw {x i} := Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)
      _ = _ := by simp [s,bitLaw_singleton]
  exact le_antisymm (ge_of_tendsto halfPow_tendsto (Eventually.of_forall step)) bot_le

instance : NoAtoms cantorLaw := ⟨cantorLaw_singleton⟩

def ambientLaw : Measure Ambient := Measure.infinitePi (fun _ : Group => cantorLaw)

instance : IsProbabilityMeasure ambientLaw := by unfold ambientLaw; infer_instance

theorem ambient_preserving (g : Group) : MeasurePreserving (shift g) ambientLaw ambientLaw := by
  refine ⟨(shift_continuous g).measurable, ?_⟩
  have hmap := Measure.infinitePi_map_piCongrLeft (fun _ : Group => cantorLaw) (Equiv.mulLeft g)
  have hfun : shift g = (MeasurableEquiv.piCongrLeft (fun _ : Group => Cantor) (Equiv.mulLeft g)) := by
    funext x h
    obtain ⟨k,rfl⟩ := (Equiv.mulLeft g).surjective h
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [shift]
  simpa only [← hfun, ambientLaw] using hmap

theorem pair_map (g h : Group) (hgh : g ≠ h) :
    ambientLaw.map (fun x => (x g,x h)) = cantorLaw.prod cantorLaw := by
  classical
  apply Eq.symm
  apply Measure.prod_eq
  intro A B hA hB
  let s : Finset Group := {g,h}
  let V (i : Group) : Set Cantor := if i = g then A else B
  have hv (i : Group) : MeasurableSet (V i) := by
    by_cases hi : i = g <;> simp [V,hi,hA,hB]
  have heq : (fun x : Ambient => (x g,x h)) ⁻¹' (A ×ˢ B) = Set.pi (s : Set Group) V := by
    ext x
    simp [s,V,hgh.symm]
  rw [Measure.map_apply ((measurable_pi_apply g).prodMk (measurable_pi_apply h)) (hA.prod hB),
    heq]
  change ambientLaw (Set.pi (s : Set Group) V) = cantorLaw A * cantorLaw B
  rw [show ambientLaw (Set.pi (s : Set Group) V) = ∏ i ∈ s, cantorLaw (V i) from
    Measure.infinitePi_pi _ (fun i _ => hv i)]
  simp [V,s,hgh,hgh.symm]

theorem fixed_null (g : Group) (hg : g ≠ 1) :
    ambientLaw {x : Ambient | shift g x = x} = 0 := by
  let T : Set (Cantor × Cantor) := {p | p.1 = p.2}
  have hT : MeasurableSet T := measurableSet_eq_fun measurable_fst measurable_snd
  have hNull : (cantorLaw.prod cantorLaw) T = 0 := by
    apply Measure.measure_prod_null_of_ae_null hT
    apply Filter.Eventually.of_forall
    intro z
    convert cantorLaw_singleton z using 2
    ext t
    simp [T,eq_comm]
  let e (x : Ambient) := (x g, x 1)
  have he : Measurable e := (measurable_pi_apply g).prodMk (measurable_pi_apply 1)
  have hsub : {x : Ambient | shift g x = x} ⊆ e ⁻¹' T := by
    intro x hx
    change x g = x 1
    have hv := congrFun hx g
    simpa [shift] using hv.symm
  have hZero : ambientLaw (e ⁻¹' T) = 0 := by
    rw [← Measure.map_apply he hT]
    exact pair_map g 1 hg ▸ hNull
  exact le_antisymm ((measure_mono hsub).trans hZero.le) bot_le

theorem free_full : ∀ᵐ x ∂ambientLaw, Free x := by
  apply ae_all_iff.mpr
  intro g
  by_cases hg : g = 1
  · exact Eventually.of_forall fun _ _ => hg
  · rw [ae_iff]
    simpa [hg] using fixed_null g hg

def μ : Measure X := Measure.comap (Subtype.val : X → Ambient) ambientLaw

instance : IsProbabilityMeasure μ := by
  constructor
  have hfull : ambientLaw.restrict (setOf Free) = ambientLaw :=
    Measure.restrict_eq_self_of_ae_mem free_full
  have hu := congrArg (fun m : Measure Ambient => m univ) hfull
  change ambientLaw.restrict (setOf Free) univ = ambientLaw univ at hu
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ] at hu
  calc
    μ univ = ambientLaw ((Subtype.val : X → Ambient) '' (univ : Set X)) :=
      comap_subtype_coe_apply (s := setOf Free) free_measurable ambientLaw univ
    _ = ambientLaw (setOf Free) := by
      apply congrArg ambientLaw
      ext x
      constructor
      · rintro ⟨y,_,rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    _ = 1 := hu

theorem smul_preserving (g : Group) :
    MeasurePreserving (fun x : X => g • x) μ μ := by
  refine ⟨smul_measurable g, ?_⟩
  have hEmb := MeasurableEmbedding.subtype_coe free_measurable
  have hMap : μ.map (Subtype.val : X → Ambient) = ambientLaw :=
    (map_comap_subtype_coe (s := setOf Free) free_measurable ambientLaw).trans
      (Measure.restrict_eq_self_of_ae_mem free_full)
  apply hEmb.map_injective
  calc
    _ = Measure.map (shift g ∘ (Subtype.val : X → Ambient)) μ :=
      Measure.map_map (g := (Subtype.val : X → Ambient)) measurable_subtype_coe (smul_measurable g)
    _ = ambientLaw.map (shift g) := by
      rw [← Measure.map_map (shift_continuous g).measurable measurable_subtype_coe, hMap]
    _ = _ := (ambient_preserving g).map_eq.trans hMap.symm

end

end HypersmoothCounterexamples.Comparisons.BernoulliWitness

end
-- END COMPLETE MODULE ComparisonProof.BenchFreeBernoulli

-- BEGIN COMPLETE MODULE ComparisonProof.BenchFreeCones
section
                                         
                                           

set_option autoImplicit false

open Set Filter Topology
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons.BernoulliWitness

def cone (a : Letter) : Set Group := {g | g.toWord.head? = some a}

lemma letterGroup_eq_mk (a : Letter) : letterGroup a = FreeGroup.mk [a] := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [letterGroup, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

lemma toWord_letter_mul (a : Letter) (g : Group) :
    (letterGroup a * g).toWord = FreeGroup.reduce (a :: g.toWord) := by
  rw [letterGroup_eq_mk, ← FreeGroup.mk_toWord (x := g), FreeGroup.mul_mk, FreeGroup.toWord_mk]
  simp only [List.singleton_append, FreeGroup.toWord_mk, FreeGroup.reduce_toWord]

lemma cancellation_iff_reverse (a b : Letter) :
    (a.1 = b.1 ∧ a.2 = !b.2) ↔ b = reverseLetter a := by
  rcases a with ⟨i, ab⟩
  rcases b with ⟨j, bb⟩
  cases ab <;> cases bb <;> simp [reverseLetter, Prod.ext_iff, eq_comm]

lemma not_reduced_reverse_cons (a : Letter) (L : List Letter) :
    ¬ FreeGroup.IsReduced (reverseLetter a :: a :: L) := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [reverseLetter, FreeGroup.isReduced_cons_cons]

theorem cone_letter_mul_iff (a : Letter) (g : Group) :
    letterGroup a * g ∈ cone a ↔ g ∉ cone (reverseLetter a) := by
  unfold cone
  simp only [mem_setOf_eq]
  rw [toWord_letter_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases hw : g.toWord with
  | nil => simp
  | cons b L =>
      change (if a.1 = b.1 ∧ a.2 = !b.2 then L else a :: b :: L).head? = some a ↔
        (some b : Option Letter) ≠ some (reverseLetter a)
      by_cases hb : b = reverseLetter a
      · rw [if_pos ((cancellation_iff_reverse a b).mpr hb)]
        simp only [hb, ne_eq, not_true_eq_false, iff_false]
        intro hhead
        have hred : FreeGroup.IsReduced (b :: L) := by
          rw [← hw]
          exact FreeGroup.isReduced_toWord
        cases L with
        | nil => simp at hhead
        | cons c tail =>
            have hca : c = a := Option.some.inj hhead
            subst c
            rw [hb] at hred
            exact not_reduced_reverse_cons a tail hred
      · have hc : ¬ (a.1 = b.1 ∧ a.2 = !b.2) :=
          fun h => hb ((cancellation_iff_reverse a b).mp h)
        simp only [if_neg hc, List.head?_cons, true_iff, ne_eq, Option.some.injEq]
        exact hb

theorem cone_preimage_left (a : Letter) :
    (fun g : Group => letterGroup a * g) ⁻¹' cone a = (cone (reverseLetter a))ᶜ := by
  ext g
  exact cone_letter_mul_iff a g

theorem cone_disjoint {a b : Letter} (hab : a ≠ b) : Disjoint (cone a) (cone b) := by
  rw [Set.disjoint_left]
  intro g ha hb
  exact hab (Option.some.inj (ha.symm.trans hb))


/-- The two generator cones obstruct approximate invariance of finitely
additive probability masses, already on four disjoint subsets. -/
theorem no_approximately_invariant_mass (mass : ℕ → Set Group → ℝ)
    (hTotal : ∀ n, mass n univ = 1) (hPos : ∀ n S, 0 ≤ mass n S)
    (hAdd : ∀ n (S T : Set Group), Disjoint S T → mass n (S ∪ T) = mass n S + mass n T)
    (hInv : ∀ a : Letter, Tendsto (fun n =>
      mass n ((fun g : Group => letterGroup a * g) ⁻¹' cone a) - mass n (cone a)) atTop (𝓝 0)) :
    False := by
  have hComp (n : ℕ) (S : Set Group) : mass n Sᶜ = 1 - mass n S := by
    have h := hAdd n S Sᶜ disjoint_compl_right
    rw [union_compl_self, hTotal n] at h
    linarith
  have hLim (a : Letter) : Tendsto (fun n => mass n (cone a) + mass n (cone (reverseLetter a)))
      atTop (𝓝 1) := by
    have heq (n : ℕ) : mass n (cone a) + mass n (cone (reverseLetter a)) =
        1 - (mass n ((fun g : Group => letterGroup a * g) ⁻¹' cone a) - mass n (cone a)) := by
      rw [cone_preimage_left, hComp]
      ring
    simpa only [sub_zero, heq] using (tendsto_const_nhds.sub (hInv a))
  let a : Letter := (0,true)
  let b : Letter := (1,true)
  let C := cone a ∪ cone (reverseLetter a)
  let D := cone b ∪ cone (reverseLetter b)
  have ha : Disjoint (cone a) (cone (reverseLetter a)) := cone_disjoint (by decide)
  have hb : Disjoint (cone b) (cone (reverseLetter b)) := cone_disjoint (by decide)
  have hd : Disjoint C D := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) (hy | hy)
    · exact (Set.disjoint_left.mp (cone_disjoint (a := a) (b := b) (by decide))) hx hy
    · exact (Set.disjoint_left.mp (cone_disjoint (a := a) (b := reverseLetter b) (by decide))) hx hy
    · exact (Set.disjoint_left.mp (cone_disjoint (a := reverseLetter a) (b := b) (by decide))) hx hy
    · exact (Set.disjoint_left.mp (cone_disjoint (a := reverseLetter a) (b := reverseLetter b) (by decide))) hx hy
  have hBound (n : ℕ) : mass n (cone a) + mass n (cone (reverseLetter a)) +
      (mass n (cone b) + mass n (cone (reverseLetter b))) ≤ 1 := by
    rw [← hAdd n _ _ ha, ← hAdd n _ _ hb, ← hAdd n C D hd]
    have h := hComp n (C ∪ D)
    linarith [hPos n (C ∪ D)ᶜ]
  have h := le_of_tendsto ((hLim a).add (hLim b)) (Filter.Eventually.of_forall hBound)
  norm_num at h

end HypersmoothCounterexamples.Comparisons.BernoulliWitness


end
-- END COMPLETE MODULE ComparisonProof.BenchFreeCones

-- BEGIN COMPLETE MODULE ComparisonProof.BenchBernoulliTree
section
                                     
                                                

set_option autoImplicit false

open Set Function SimpleGraph

namespace HypersmoothCounterexamples.Comparisons.BernoulliWitness

theorem letterGroup_ne_one (a : Letter) : letterGroup a ≠ 1 := by
  intro h
  have h' := congrArg FreeGroup.toWord h
  rw [letterGroup_eq_mk, FreeGroup.toWord_mk] at h'
  simp at h'

private def cayley : SimpleGraph Group where
  Adj g h := ∃ a : Letter, letterGroup a * g = h
  symm := by
    rintro g h ⟨a,rfl⟩
    exact ⟨reverseLetter a, by rw [letterGroup_reverse, inv_mul_cancel_left]⟩
  loopless := ⟨fun g ⟨a,ha⟩ => letterGroup_ne_one a
    (mul_right_cancel (ha.trans (one_mul g).symm))⟩

private theorem downward {g : Group} {a : Letter}
    (h : (letterGroup a * g).toWord.length ≤ g.toWord.length) :
    g.toWord.head? = some (reverseLetter a) := by
  rw [toWord_letter_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord] at h
  cases hw : g.toWord with
  | nil => simp [hw] at h
  | cons b L =>
    by_cases hb : b = reverseLetter a
    · simp [hb]
    · have hcancel : ¬ (a.1 = b.1 ∧ a.2 = !b.2) := fun h => hb ((cancellation_iff_reverse a b).mp h)
      simp [hw,hcancel] at h

private theorem cayley_downward_unique {g h k : Group}
    (h₁ : cayley.Adj g h) (h₂ : cayley.Adj g k)
    (hh : h.toWord.length ≤ g.toWord.length) (hk : k.toWord.length ≤ g.toWord.length) : h = k := by
  obtain ⟨a,rfl⟩ := h₁
  obtain ⟨b,rfl⟩ := h₂
  have hab := Option.some.inj ((downward hh).symm.trans (downward hk))
  have hInv : Function.Involutive reverseLetter := by
    rintro ⟨i,z⟩
    cases z <;> rfl
  rw [hInv.injective hab]

private theorem cayley_acyclic : cayley.IsAcyclic := by
  classical
  intro x c hc
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image c.support.toFinset
    (fun g : Group => g.toWord.length) ⟨x,List.mem_toFinset.mpr c.start_mem_support⟩
  have hm := List.mem_toFinset.mp hv
  let r := c.rotate v hm
  have hrc : r.IsCycle := hc.rotate hm
  have hAdj₁ := r.adj_snd hrc.not_nil
  have hAdj₂ := (r.adj_penultimate hrc.not_nil).symm
  have hS : r.snd ∈ r.support := r.getVert_mem_support 1
  have hP : r.penultimate ∈ r.support := r.getVert_mem_support (r.length - 1)
  have hm' {z : Group} (hz : z ∈ r.support) : z.toWord.length ≤ v.toWord.length :=
    hmax z (List.mem_toFinset.mpr ((c.mem_support_rotate_iff v hm).mp hz))
  exact hrc.snd_ne_penultimate (cayley_downward_unique hAdj₁ hAdj₂ (hm' hS) (hm' hP))

def treeGraph : SimpleGraph X where
  Adj x y := ∃ a : Letter, letterGroup a • x = y
  symm := by
    rintro x y ⟨a,rfl⟩
    exact ⟨reverseLetter a, by rw [letterGroup_reverse, inv_smul_smul]⟩
  loopless := ⟨fun x ⟨a,ha⟩ => letterGroup_ne_one a (smul_free _ _ ha)⟩

theorem treeGraph_measurable : MeasurableSet {p : X × X | treeGraph.Adj p.1 p.2} := by
  change MeasurableSet {p : X × X | ∃ a : Letter, letterGroup a • p.1 = p.2}
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun ((smul_measurable (letterGroup a)).comp measurable_fst) measurable_snd

theorem treeGraph_reachable (x y : X) : Orbit x y ↔ treeGraph.Reachable x y := by
  constructor
  · rintro ⟨g,rfl⟩
    have reach (g : Group) : ∀ z : X, treeGraph.Reachable z (g • z) := by
      induction g using FreeGroup.induction_on with
      | C1 => intro z; rw [one_smul]
      | of i =>
        intro z
        exact (show treeGraph.Adj z ((FreeGroup.of i) • z) from ⟨(i,true),rfl⟩).reachable
      | inv_of i _ =>
        intro z
        exact (show treeGraph.Adj z (((FreeGroup.of i)⁻¹) • z) from ⟨(i,false),rfl⟩).reachable
      | mul g h hg hh =>
        intro z
        simpa only [mul_smul] using (hh z).trans (hg (h • z))
    exact reach g x
  · rintro ⟨w⟩
    induction w with
    | nil => exact orbit_equivalence.refl _
    | cons h _ ih =>
      obtain ⟨a,ha⟩ := h
      exact orbit_equivalence.trans ⟨letterGroup a,ha⟩ ih

theorem smul_orbit_injective (x : X) : Injective (fun g : Group => g • x) := by
  intro g h he
  change g • x = h • x at he
  have ht : (h⁻¹*g) • x = x := by rw [mul_smul,he,inv_smul_smul]
  have hh := smul_free _ _ ht
  exact (inv_mul_eq_one.mp hh).symm

theorem treeGraph_acyclic : treeGraph.IsAcyclic := by
  classical
  intro x w hw
  let S := {y | Orbit x y}
  have hs (y : X) (hy : y ∈ w.support) : y ∈ S :=
    (treeGraph_reachable x y).mpr ⟨w.takeUntil y hy⟩
  let w' := w.induce S hs
  have hw' : w'.IsCycle := by
    let inc := SimpleGraph.Embedding.induce (G := treeGraph) S
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := inc.toHom) (p := w')
      inc.injective).mp
    change ((w.induce S hs).map (SimpleGraph.Embedding.induce (G := treeGraph) S).toHom).IsCycle
    rw [SimpleGraph.Walk.map_induce]
    exact hw
  let code (y : S) : Group := y.property.choose
  have hSpec (y : S) : code y • x = y.val := y.property.choose_spec
  have hInj : Injective code := by
    intro y z he
    exact Subtype.ext ((hSpec y).symm.trans ((congrArg (fun g => g • x) he).trans (hSpec z)))
  let hom : treeGraph.induce S →g cayley :=
    { toFun := code
      map_rel' := by
        rintro y z ⟨a,ha⟩
        refine ⟨a, smul_orbit_injective x ?_⟩
        change (letterGroup a * code y) • x = code z • x
        rw [mul_smul,hSpec,hSpec]
        exact ha }
  exact cayley_acyclic (w'.map hom) (hw'.map hInj)

theorem orbit_treeable : IsBorelTreeable Orbit :=
  ⟨treeGraph,treeGraph_measurable,treeGraph_acyclic,treeGraph_reachable⟩

end HypersmoothCounterexamples.Comparisons.BernoulliWitness

end
-- END COMPLETE MODULE ComparisonProof.BenchBernoulliTree

-- BEGIN COMPLETE MODULE ComparisonProof.CountableSelection
section
                                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem measurableSet_countable_choice_test {X I : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {chooseIndex : X → I} (hIndex : Measurable chooseIndex) {P : I → X → Prop}
    (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | P (chooseIndex x) x} := by
  have eq : {x | P (chooseIndex x) x} = ⋃ i, (chooseIndex ⁻¹' {i}) ∩ {x | P i x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨_, rfl, hx⟩, fun ⟨_, h, hp⟩ => h.symm ▸ hp⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => ((MeasurableSet.singleton i).preimage hIndex).inter (hP i)

theorem least_index_eq_of_iff {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∃ n, P n) (hQ : ∃ n, Q n) (h : ∀ n, P n ↔ Q n) :
    Nat.find hP = Nat.find hQ :=
  le_antisymm (Nat.find_min' hP ((h _).mpr (Nat.find_spec hQ)))
    (Nat.find_min' hQ ((h _).mp (Nat.find_spec hP)))

theorem measurable_countable_eval {X I A : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace A] {f : X → I → A} {index : X → I}
    (hf : Measurable f) (hi : Measurable index) : Measurable fun x => f x (index x) := by
  intro s hs
  exact measurableSet_countable_choice_test hi
    (fun i => ((measurable_pi_apply i).comp hf) hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.CountableSelection

-- BEGIN COMPLETE MODULE ComparisonProof.BenchConditionalCrops
section
                                         
                                                              
                                            

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HypersmoothCounterexamples.Comparisons

theorem cropImage_measurable {I X Y : Type*} [Countable I] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] (F : I → X → Y) (hF : ∀ i, Measurable (F i)) :
    MeasurableSet {p : Y × X | ∃ i, F i p.2 = p.1} := by
  have e : {p : Y × X | ∃ i, F i p.2 = p.1} = ⋃ i, {p : Y × X | F i p.2 = p.1} := by
    ext p
    simp
  rw [e]
  exact MeasurableSet.iUnion fun i => measurableSet_eq_fun ((hF i).comp measurable_snd) measurable_fst

/-- Combine countably many crop maps into one joint law. The conditional
kernel is supported on their common family of fibers almost everywhere,
simultaneously for the pullback along each crop. -/
theorem exists_conditional_cropKernel {I X Y : Type*} [Countable I] [Nonempty I]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : I → X → Y) (hF : ∀ i, Measurable (F i)) :
    ∃ κ : Kernel Y X, IsMarkovKernel κ ∧
      ∀ᵐ x ∂μ, ∀ i, ∀ᵐ z ∂κ (F i x), ∃ j, F j z = F i x := by
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let γ : Measure ℕ := Measure.sum fun n => ((2 : ℝ≥0∞)⁻¹)^n • Measure.dirac n
  letI : IsFiniteMeasure γ := ⟨by
    change Measure.sum (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹)^n • Measure.dirac n) Set.univ < ∞
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp⟩
  let toY (p : ℕ × X) := F (e p.1) p.2
  let pair (p : ℕ × X) := (toY p, p.2)
  have hToY : Measurable toY := by
    change Measurable (fun p : ℕ × X => (fun n => F (e n) p.2) p.1)
    apply measurable_countable_eval (f := fun p : ℕ × X => fun n => F (e n) p.2)
    · exact measurable_pi_lambda _ fun n => (hF (e n)).comp measurable_snd
    · exact measurable_fst
  have hPair : Measurable pair := hToY.prodMk measurable_snd
  let ν := γ.prod μ
  let ρ := ν.map pair
  letI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let κ := ρ.condKernel
  have hk : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel ρ.condKernel)
  let J : Set (Y × X) := {p | ∃ i, F i p.2 = p.1}
  have hJ : MeasurableSet J := cropImage_measurable F hF
  have hJae : ∀ᵐ p ∂ρ, p ∈ J :=
    (ae_map_iff hPair.aemeasurable hJ).mpr (Filter.Eventually.of_forall fun p => ⟨e p.1, rfl⟩)
  have ha : ∀ᵐ y ∂ρ.fst, ∀ᵐ x ∂κ y, (y, x) ∈ J := by
    apply Measure.ae_ae_of_ae_compProd
    change ∀ᵐ p ∂ρ.fst ⊗ₘ ρ.condKernel, p ∈ J
    rw [ρ.disintegrate ρ.condKernel]
    exact hJae
  let U : Set Y := {y | ∀ᵐ x ∂κ y, (y, x) ∈ J}
  have hUm : MeasurableSet U := by
    have hu : U = {y | κ y (Prod.mk y ⁻¹' Jᶜ) = 0} := by
      ext y
      simp [U, measure_eq_zero_iff_ae_notMem]
    rw [hu]
    exact (measurableSet_singleton 0).preimage (Kernel.measurable_kernel_prodMk_left hJ.compl)
  have hUzero : ρ.fst Uᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr (ha.mono fun _ h => by simpa [U] using h)
  have mapY : ρ.fst = ν.map toY := by
    change (ν.map pair).map Prod.fst = ν.map toY
    rw [Measure.map_map measurable_fst hPair]
    rfl
  refine ⟨κ, hk, ae_all_iff.mpr fun i => ?_⟩
  obtain ⟨n, hn⟩ := he i
  let bad : Set X := (F i) ⁻¹' Uᶜ
  have sub : ({n} : Set ℕ) ×ˢ bad ⊆ toY ⁻¹' Uᶜ := by
    rintro ⟨m, x⟩ ⟨hm, hx⟩
    have eq : m = n := hm
    simpa [eq, toY, hn] using hx
  have ne : γ {n} ≠ 0 := by
    change Measure.sum (fun i : ℕ => ((2 : ℝ≥0∞)⁻¹)^i • Measure.dirac i) {n} ≠ 0
    rw [Measure.sum_smul_dirac_singleton]
    exact pow_ne_zero _ (by simp)
  have heq : γ {n} * μ bad = 0 := by
    rw [mapY, Measure.map_apply hToY hUm.compl] at hUzero
    exact le_antisymm (calc
      _ = ν (({n} : Set ℕ) ×ˢ bad) := (Measure.prod_prod _ _).symm
      _ ≤ ν (toY ⁻¹' Uᶜ) := measure_mono sub
      _ = 0 := hUzero) bot_le
  have hnz : μ bad = 0 := (mul_eq_zero.mp heq).resolve_left ne
  exact (measure_eq_zero_iff_ae_notMem.mp hnz).mono fun x hx => by
    have hx' : F i x ∈ U := by simpa [bad] using hx
    exact hx'

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchConditionalCrops

-- BEGIN COMPLETE MODULE ComparisonProof.LatticeBasics
section
                           
                                                      
                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def natLattice {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)

def positivePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (h i).toNat

theorem natLattice_add {d : ℕ} (a b : Quadrant d) :
    natLattice (a + b) = natLattice a + natLattice b := by
  funext i
  exact Int.natCast_add (a i) (b i)

theorem natLattice_injective (d : ℕ) : Function.Injective (@natLattice d) := by
  intro a b h
  funext i
  exact Int.ofNat.inj (congrFun h i)

theorem positivePart_sub_negativePart {d : ℕ} (h : Fin d → ℤ) :
    natLattice (positivePart h) - natLattice (positivePart (-h)) = h := by
  funext i
  change ((h i).toNat : ℤ) - ((-h i).toNat : ℤ) = h i
  omega

theorem cropDifference_ne_zero {d : ℕ} {a b : Quadrant d} (hab : a ≠ b) :
    cropDifference a b ≠ 0 := by
  intro he
  apply hab
  funext i
  have hi := congrFun he i
  change (a i : ℤ) - (b i : ℤ) = 0 at hi
  omega

theorem positivePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (cropDifference a b) = a := by
  funext i
  change min (a i) (b i) + ((a i : ℤ) - (b i : ℤ)).toNat = a i
  omega

theorem negativePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (-cropDifference a b) = b := by
  funext i
  change min (a i) (b i) + (-((a i : ℤ) - (b i : ℤ))).toNat = b i
  omega

theorem not_disagrees_past_crops {d : ℕ} {A : Type*} {x : Quadrant d → A}
    {a b u : Quadrant d} (h : forward a x = forward b x) (hu : ∀ i, min (a i) (b i) ≤ u i) :
    ¬ Disagrees x (cropDifference a b) u := by
  let v : Quadrant d := fun i => u i - min (a i) (b i)
  have hbase : v + (fun i => min (a i) (b i)) = u := by
    funext i
    exact Nat.sub_add_cancel (hu i)
  have ha : v + a = u + positivePart (cropDifference a b) := by
    calc
      v + a = v + ((fun i => min (a i) (b i)) + positivePart (cropDifference a b)) :=
        congrArg (v + ·) (positivePart_cropDifference a b).symm
      _ = u + positivePart (cropDifference a b) := by rw [← add_assoc, hbase]
  have hb : v + b = u + positivePart (-cropDifference a b) := by
    calc
      v + b = v + ((fun i => min (a i) (b i)) + positivePart (-cropDifference a b)) :=
        congrArg (v + ·) (negativePart_cropDifference a b).symm
      _ = u + positivePart (-cropDifference a b) := by rw [← add_assoc, hbase]
  exact not_not_intro (by simpa only [forward, ha, hb] using congrFun h v)

theorem free_cofinal_disagreements {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) {h : Fin d → ℤ} (hh : h ≠ 0) :
    IsCofinal (Disagrees x h) := by
  classical
  intro n
  by_contra! hnone
  let start : Quadrant d := fun _ => n
  have he : forward (start + positivePart h) x = forward (start + positivePart (-h)) x := by
    funext v
    have hv : ∀ i, n ≤ (v + start) i := fun i => Nat.le_add_left n (v i)
    have eq : x ((v + start) + positivePart h) = x ((v + start) + positivePart (-h)) :=
      not_ne_iff.mp (hnone (v + start) hv)
    simpa only [forward, add_assoc] using eq
  have parts : positivePart h = positivePart (-h) :=
    add_left_cancel (hx he)
  apply hh
  rw [← positivePart_sub_negativePart h, parts, sub_self]

theorem exists_twoSidedNormal {d : ℕ} (hd : 2 ≤ d) :
    ∃ L : Fin d → ℤ, TwoSidedNormal L := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, ?_, ?_⟩
  · exact ⟨i, by simp⟩
  · exact ⟨j, by simp [hij.symm]⟩

theorem strongResidual_free {d : ℕ} {A : Type*} (hd : 2 ≤ d)
    {x : Quadrant d → A} (hx : HasStrongResidualDisagreements x) :
    HasFreeTranslates x := by
  intro a b he
  by_contra hne
  obtain ⟨L, hL⟩ := exists_twoSidedNormal hd
  obtain ⟨m, hm⟩ := hx L hL _ (cropDifference_ne_zero hne)
  let n := Finset.univ.sup fun i => min (a i) (b i)
  obtain ⟨u, hu, _, hud⟩ := hm n
  have hmin (i : Fin d) : min (a i) (b i) ≤ n :=
    Finset.le_sup (f := fun j => min (a j) (b j)) (Finset.mem_univ i)
  exact not_disagrees_past_crops he (fun i => le_trans (hmin i) (hu i)) hud

theorem strongResidual_to_residual {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (StrongResidualRel d) (ResidualRel d) := by
  refine ⟨fun x => ⟨x.val, strongResidual_free hd x.property,
    strongResidual_disagreements_of_disagreements x.property⟩, ?_, fun _ _ => Iff.rfl⟩
  exact measurable_subtype_coe.subtype_mk

theorem normalValue_add {d : ℕ} (L a b : Fin d → ℤ) :
    NormalValue L (a + b) = NormalValue L a + NormalValue L b := by
  simp [NormalValue, mul_add, Finset.sum_add_distrib]

theorem normalValue_mul {d : ℕ} (L a : Fin d → ℤ) (k : ℤ) :
    NormalValue L (fun i => k * a i) = k * NormalValue L a := by
  rw [NormalValue, NormalValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twoSidedNormal_positive_ray {d : ℕ} {L : Fin d → ℤ}
    (hL : TwoSidedNormal L) :
    ∃ p : Quadrant d, (∀ i, 0 < p i) ∧ NormalValue L (natLattice p) = 0 := by
  classical
  let pos (i : Fin d) : ℤ := max (L i) 0
  let neg (i : Fin d) : ℤ := max (-L i) 0
  let P := ∑ i, pos i
  let N := ∑ i, neg i
  have hP : 0 < P := by
    obtain ⟨i, hi⟩ := hL.1
    exact lt_of_lt_of_le (lt_of_lt_of_le hi (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (L j) 0) (Finset.mem_univ i))
  have hN : 0 < N := by
    obtain ⟨i, hi⟩ := hL.2
    have hni : 0 < -L i := by omega
    exact lt_of_lt_of_le (lt_of_lt_of_le hni (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (-L j) 0) (Finset.mem_univ i))
  let v : Fin d → ℤ := fun i => if 0 < L i then N else P
  have hv (i : Fin d) : 0 < v i := by
    dsimp [v]
    split <;> assumption
  have hvNat (i : Fin d) : 0 < (v i).toNat := by
    have h := hv i
    omega
  refine ⟨fun i => (v i).toNat, hvNat, ?_⟩
  have cast : natLattice (fun i => (v i).toNat) = v :=
    funext fun i => Int.toNat_of_nonneg (le_of_lt (hv i))
  rw [cast]
  calc
    NormalValue L v = ∑ i, (pos i * N - neg i * P) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < L i
      · have h' : -L i ≤ 0 := by omega
        simp [v, h, pos, neg, max_eq_left (le_of_lt h), max_eq_right h']
      · have h0 : L i ≤ 0 := by omega
        have h' : 0 ≤ -L i := by omega
        simp [v, h, pos, neg, max_eq_right h0, max_eq_left h']
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change P * N - N * P = 0
      ring

theorem cofinal_finite_disjunction {d : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → Quadrant d → Prop} (h : IsCofinal fun u => ∃ i, P i u) :
    ∃ i, IsCofinal (P i) := by
  classical
  by_contra hn
  have bounds (i : ι) : ∃ b : ℕ, ∀ u : Quadrant d, (∀ j, b ≤ u j) → ¬ P i u := by
    have hi : ¬ IsCofinal (P i) := fun hp => hn ⟨i, hp⟩
    unfold IsCofinal at hi
    push_neg at hi
    exact hi
  choose b hb using bounds
  obtain ⟨u, hu, i, hui⟩ := h (Finset.univ.sup b)
  exact hb i u (fun j => le_trans (Finset.le_sup (Finset.mem_univ i)) (hu j)) hui

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.LatticeBasics

-- BEGIN COMPLETE MODULE ComparisonProof.SiteAxis
section
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def axisSite {d : ℕ} (i : Fin d) (n : ℕ) : Quadrant d :=
  fun j => if j = i then n else 0

@[simp] theorem axisSite_zero {d : ℕ} (i : Fin d) : axisSite i 0 = 0 := by
  funext j
  simp [axisSite]

theorem axisSite_add {d : ℕ} (i : Fin d) (n m : ℕ) :
    axisSite i n + axisSite i m = axisSite i (n + m) := by
  funext j
  by_cases h : j = i <;> simp [axisSite, h]

theorem axisSite_ne_zero {d : ℕ} (i : Fin d) {n : ℕ} (hn : n ≠ 0) :
    axisSite i n ≠ 0 := by
  intro e
  apply hn
  simpa [axisSite] using congrFun e i

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SiteAxis

-- BEGIN COMPLETE MODULE ComparisonProof.BenchQuadrantAverage
section
                               
                                            
                               

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev AverageBox (d n : ℕ) := Fin d → Fin (n + 1)

def averageBoxSite {d n : ℕ} (u : AverageBox d n) : Quadrant d := fun i => (u i).val

noncomputable def quadrantAverage {d : ℕ} (g : Quadrant d → ℝ) (n : ℕ) : ℝ :=
  (∑ u : AverageBox d n, g (averageBoxSite u)) / (Fintype.card (AverageBox d n) : ℝ)

theorem quadrantAverage_nonneg {d : ℕ} {g : Quadrant d → ℝ} (hg : ∀ u, 0 ≤ g u) (n : ℕ) :
    0 ≤ quadrantAverage g n := div_nonneg (Finset.sum_nonneg fun u _ => hg (averageBoxSite u)) (by positivity)

theorem quadrantAverage_le_one {d : ℕ} {g : Quadrant d → ℝ} (hg : ∀ u, g u ≤ 1) (n : ℕ) :
    quadrantAverage g n ≤ 1 := by
  unfold quadrantAverage
  have hpos : (0 : ℝ) < Fintype.card (AverageBox d n) := by
    exact_mod_cast Fintype.card_pos (α := AverageBox d n)
  apply (div_le_iff₀ hpos).mpr
  simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum (s := Finset.univ) fun u _ => hg (averageBoxSite u))

theorem quadrantAverage_shiftAxis {d : ℕ} (g : Quadrant d → ℝ) (hg : ∀ u, g u ∈ Set.Icc 0 1)
    (i : Fin d) (n : ℕ) :
    |quadrantAverage (fun u => g (u + axisSite i 1)) n - quadrantAverage g n| ≤ 1 / ((n : ℝ) + 1) := by
  classical
  let R := {j : Fin d // j ≠ i} → Fin (n + 1)
  let e : AverageBox d n ≃ Fin (n + 1) × R := Equiv.piSplitAt i (fun _ => Fin (n + 1))
  let val (r : R) (j : ℕ) : Quadrant d := fun a => if h : a = i then j else (r ⟨a, h⟩).val
  have atSite (k : Fin (n + 1)) (r : R) : averageBoxSite (e.symm (k,r)) = val r k.val := by
    funext a
    by_cases h : a = i
    · subst a
      simp [e, Equiv.piSplitAt, val, averageBoxSite]
    · simp [e, Equiv.piSplitAt, val, averageBoxSite, h]
  have atNext (k : Fin (n + 1)) (r : R) :
      averageBoxSite (e.symm (k,r)) + axisSite i 1 = val r (k.val + 1) := by
    rw [atSite]
    funext a
    by_cases h : a = i <;> simp [val, axisSite, h]
  have slice (r : R) :
      ∑ k : Fin (n + 1), (g (val r (k.val + 1)) - g (val r k.val)) = g (val r (n + 1)) - g (val r 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => g (val r (k + 1)) - g (val r k))]
    simpa only [← Finset.sum_neg_distrib, neg_sub] using
      congrArg Neg.neg (Finset.sum_range_sub' (fun k => g (val r k)) (n + 1))
  have numerator :
      (∑ u : AverageBox d n, (g (averageBoxSite u + axisSite i 1) - g (averageBoxSite u))) =
      ∑ r : R, (g (val r (n + 1)) - g (val r 0)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [atNext, atSite]
    exact slice r
  have card : Fintype.card (AverageBox d n) = (n + 1) * Fintype.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have size : |∑ r : R, (g (val r (n + 1)) - g (val r 0))| ≤ (Fintype.card R : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have one (r : R) : |g (val r (n + 1)) - g (val r 0)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [(hg (val r (n + 1))).1, (hg (val r 0)).2],
        by linarith [(hg (val r (n + 1))).2, (hg (val r 0)).1]⟩
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) fun r _ => one r)
  simp only [quadrantAverage, ← sub_div, ← Finset.sum_sub_distrib, numerator, card,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, abs_div, abs_of_nonneg (by positivity :
      0 ≤ ((n : ℝ) + 1) * (Fintype.card R : ℝ))]
  calc
    _ ≤ (Fintype.card R : ℝ) / (((n : ℝ) + 1) * (Fintype.card R : ℝ)) :=
      div_le_div_of_nonneg_right size (by positivity)
    _ = _ := by field_simp

theorem quadrantAverage_shiftBound {d : ℕ} (g : Quadrant d → ℝ) (hg : ∀ u, g u ∈ Set.Icc 0 1)
    (b : Quadrant d) (n : ℕ) :
    |quadrantAverage (fun u => g (u + b)) n - quadrantAverage g n| ≤
      (∑ i, (b i : ℝ)) / ((n : ℝ) + 1) := by
  classical
  have inductionStep (m : ℕ) : ∀ b : Quadrant d, (∑ i, b i) = m →
      |quadrantAverage (fun u => g (u + b)) n - quadrantAverage g n| ≤
        (∑ i, (b i : ℝ)) / ((n : ℝ) + 1) := by
    induction m with
    | zero =>
      intro b h
      have hz : b = 0 := funext fun i => Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)).trans h.le)
      subst b
      simp
    | succ m ih =>
      intro b h
      obtain ⟨i, hi⟩ : ∃ i, 0 < b i := by
        by_contra! none
        have hz : b = 0 := funext fun i => Nat.eq_zero_of_le_zero (none i)
        simp [hz] at h
      let a : Quadrant d := fun j => if j = i then b j - 1 else b j
      have ha : a + axisSite i 1 = b := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [a, axisSite, Nat.sub_add_cancel hi]
        · simp [a, axisSite, hj]
      have hsum (s : ℕ) : (∑ j : Fin d, axisSite i s j) = s := by
        simp [axisSite]
      have hma : (∑ i, a i) = m := by
        rw [← ha] at h
        have hq := hsum 1
        simp only [Pi.add_apply, Finset.sum_add_distrib, hq] at h
        omega
      have he := quadrantAverage_shiftAxis (fun u => g (u + a)) (fun u => hg (u + a)) i n
      have hh : (fun u => g (u + axisSite i 1 + a)) = fun u => g (u + b) := by
        funext u
        rw [← ha]
        congr 1
        abel
      rw [hh] at he
      calc
        _ ≤ |quadrantAverage (fun u => g (u + b)) n - quadrantAverage (fun u => g (u + a)) n| +
            |quadrantAverage (fun u => g (u + a)) n - quadrantAverage g n| := abs_sub_le _ _ _
        _ ≤ 1 / ((n : ℝ) + 1) + (∑ i, (a i : ℝ)) / ((n : ℝ) + 1) := add_le_add he (ih a hma)
        _ = _ := by
          have hq := congrArg (fun n : ℕ => (n : ℝ)) (hsum 1)
          simp only [Nat.cast_sum, Nat.cast_one] at hq
          rw [← ha]
          simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, hq]
          ring
  exact inductionStep _ b rfl

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchQuadrantAverage

-- BEGIN COMPLETE MODULE ComparisonProof.BenchOrbitAverages
section
                                            
                                           
                           
                                                          

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace HypersmoothCounterexamples.Comparisons

def orbitTargets {G X : Type*} [Group G] [MulAction G X] (A : Set G) (x : X) : Set X :=
  {z | ∃ g ∈ A, z = g⁻¹ • x}

theorem orbitTargets_graph_measurable {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableEq X] (h : ∀ g : G, Measurable (fun x : X => g • x)) (A : Set G) :
    MeasurableSet {p : X × X | p.2 ∈ orbitTargets A p.1} := by
  rw [show {p : X × X | p.2 ∈ orbitTargets A p.1} =
      ⋃ g : G, ⋃ _ : g ∈ A, {p : X × X | p.2 = g⁻¹ • p.1} by ext p; simp [orbitTargets]]
  exact MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun measurable_snd ((h g⁻¹).comp measurable_fst)

theorem orbitTargets_mapLeft {G X : Type*} [Group G] [MulAction G X] (A : Set G) (h : G) (x : X) :
    orbitTargets ((fun g => h * g) ⁻¹' A) x = orbitTargets A (h • x) := by
  ext z
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨h * g, hg, by simp [mul_smul]⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨h⁻¹ * g, ?_, by simp [mul_smul]⟩
    simpa using hg

theorem orbitTargets_disjoint {G X : Type*} [Group G] [MulAction G X]
    (hfree : ∀ x : X, Function.Injective (fun g : G => g • x)) {A B : Set G} (h : Disjoint A B) (x : X) :
    Disjoint (orbitTargets A x) (orbitTargets B x) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨g, hg, rfl⟩ ⟨t, ht, he⟩
  have e : g = t := inv_injective (hfree x he)
  exact Set.disjoint_left.mp h hg (e.symm ▸ ht)

theorem orbitTargets_union {G X : Type*} [Group G] [MulAction G X] (A B : Set G) (x : X) :
    orbitTargets (A ∪ B) x = orbitTargets A x ∪ orbitTargets B x := by
  ext z
  simp only [orbitTargets, mem_setOf_eq, mem_union]
  aesop

theorem exists_approximate_invariant_masses {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (acts : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hfree : ∀ x : X, Function.Injective (fun g : G => g • x)) (d : ℕ)
    (f : X → Quadrant d → Cantor) (hf : Measurable f)
    (hred : ∀ x y, (∃ g : G, g • x = y) ↔ ShiftRel d Cantor (f x) (f y)) :
    ∃ p : ℕ → Set G → ℝ, (∀ n A, 0 ≤ p n A) ∧ (∀ n, p n univ = 1) ∧
      (∀ n A B, Disjoint A B → p n (A ∪ B) = p n A + p n B) ∧
      ∀ h A, Tendsto (fun n => p n ((fun g => h * g) ⁻¹' A) - p n A) atTop (𝓝 0) := by
  let F (a : Quadrant d) (x : X) := forward a (f x)
  have hF (a : Quadrant d) : Measurable (F a) := (forward_measurable a).comp hf
  obtain ⟨κ, hk, supports⟩ := exists_conditional_cropKernel μ F hF
  letI : IsMarkovKernel κ := hk
  let weight (a : Quadrant d) (A : Set G) (x y : X) : ℝ := (κ (F a x)).real (orbitTargets A y)
  have weightMeas (a : Quadrant d) (A : Set G) : Measurable (fun p : X × X => weight a A p.1 p.2) := by
    let η : Kernel (X × X) X := κ.comap (fun p : X × X => F a p.1) ((hF a).comp measurable_fst)
    let S : Set ((X × X) × X) := {p | p.2 ∈ orbitTargets A p.1.2}
    have hs : MeasurableSet S := (orbitTargets_graph_measurable (fun g => (acts g).measurable) A).preimage
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hm := (Kernel.measurable_kernel_prodMk_left (κ := η) hs).ennreal_toReal
    simpa only [weight, Measure.real, η, Kernel.comap_apply, S] using hm
  have weightBound (a : Quadrant d) (A : Set G) (x y : X) : weight a A x y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact measureReal_le_one
  let ave (n : ℕ) (A : Set G) (x y : X) := quadrantAverage (fun a => weight a A x y) n
  have aveBound (n : ℕ) (A : Set G) (x y : X) : ave n A x y ∈ Icc (0 : ℝ) 1 :=
    ⟨quadrantAverage_nonneg (fun a => (weightBound a A x y).1) _,
      quadrantAverage_le_one (fun a => (weightBound a A x y).2) _⟩
  have aveMeas (n : ℕ) (A : Set G) : Measurable (fun p : X × X => ave n A p.1 p.2) := by
    exact (Finset.measurable_sum _ fun u _ => weightMeas (averageBoxSite u) A).div_const _
  let p (n : ℕ) (A : Set G) := ∫ x, ave n A x x ∂μ
  have integrableAve (n : ℕ) (A : Set G) (h : G) :
      Integrable (fun x => ave n A x (h • x)) μ := by
    apply Integrable.of_bound ((aveMeas n A).comp (measurable_id.prodMk (acts h).measurable)).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      change ‖ave n A x (h • x)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (aveBound n A x (h • x)).1]
      exact (aveBound n A x (h • x)).2
  have idInt (n : ℕ) (A : Set G) : Integrable (fun x => ave n A x x) μ := by
    simpa only [one_smul] using integrableAve n A 1
  refine ⟨p, fun n A => integral_nonneg (fun x => (aveBound n A x x).1), ?_, ?_, ?_⟩
  · intro n
    have good : ∀ᵐ x ∂μ, ∀ a, weight a univ x x = 1 := supports.mono fun x hx a => by
      have hmem : ∀ᵐ z ∂κ (F a x), z ∈ orbitTargets (univ : Set G) x := (hx a).mono fun z hz => by
        obtain ⟨b, hab⟩ := hz
        obtain ⟨g, hg⟩ := (hred x z).mpr ⟨a, b, hab.symm⟩
        exact ⟨g⁻¹, mem_univ _, by simpa using hg.symm⟩
      change ((κ (F a x)) (orbitTargets univ x)).toReal = 1
      have aeUniv : orbitTargets (univ : Set G) x =ᵐ[κ (F a x)] (univ : Set X) :=
        hmem.mono fun z hz => propext (iff_true_intro hz)
      rw [measure_congr aeUniv, measure_univ, ENNReal.toReal_one]
    have c : (fun x => ave n (univ : Set G) x x) =ᵐ[μ] fun _ => 1 := good.mono fun x hx => by
      have hp : (0 : ℝ) < Fintype.card (AverageBox d n) := by
        exact_mod_cast Fintype.card_pos (α := AverageBox d n)
      change ave n (univ : Set G) x x = 1
      simp only [ave, quadrantAverage, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self hp.ne'
    dsimp [p]
    rw [integral_congr_ae c]
    simp
  · intro n A B hd
    have disj (x : X) := orbitTargets_disjoint hfree hd x
    have measB (x : X) : MeasurableSet (orbitTargets B x) :=
      measurable_prodMk_left ((orbitTargets_graph_measurable (fun g => (acts g).measurable) B))
    have add (a : Quadrant d) (x : X) : weight a (A ∪ B) x x = weight a A x x + weight a B x x := by
      simp only [weight, orbitTargets_union]
      exact measureReal_union (disj x) (measB x)
    have hdv (x : X) : ave n (A ∪ B) x x = ave n A x x + ave n B x x := by
      simp only [ave, quadrantAverage, add, Finset.sum_add_distrib, add_div]
    simp only [p, hdv, integral_add (idInt n A) (idInt n B)]
  · intro h A
    let move : X ≃ᵐ X := ⟨MulAction.toPerm h, (acts h).measurable, (acts h⁻¹).measurable⟩
    have movedInt (n : ℕ) : Integrable (fun x => ave n A (h • x) (h • x)) μ := by
      apply Integrable.of_bound ((aveMeas n A).comp ((acts h).measurable.prodMk (acts h).measurable)).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun x => by
        change ‖ave n A (h • x) (h • x)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (aveBound n A _ _).1]
        exact (aveBound n A _ _).2
    have pointLimit (x : X) : Tendsto (fun n => ave n A x (h • x) - ave n A (h • x) (h • x)) atTop (𝓝 0) := by
      obtain ⟨b, c, eq⟩ := (hred x (h • x)).mp ⟨h, rfl⟩
      have translated (a : Quadrant d) : F (a + b) x = F (a + c) (h • x) := by
        simpa only [F, forward_add_eq] using congrArg (forward a) eq
      let g₁ (a : Quadrant d) := weight a A x (h • x)
      let g₂ (a : Quadrant d) := weight a A (h • x) (h • x)
      have matchAvg (n : ℕ) : quadrantAverage (fun a => g₁ (a+b)) n = quadrantAverage (fun a => g₂ (a+c)) n := by
        congr 1
        funext a
        simp only [g₁, g₂, weight, translated]
      have bd (n : ℕ) : |ave n A x (h • x) - ave n A (h • x) (h • x)| ≤
          ((∑ i, (b i : ℝ)) + ∑ i, (c i : ℝ)) / ((n : ℝ) + 1) := by
        change |quadrantAverage g₁ n - quadrantAverage g₂ n| ≤ _
        rw [add_div]
        have hb := quadrantAverage_shiftBound g₁ (fun a => weightBound a A x (h • x)) b n
        rw [abs_sub_comm, matchAvg n] at hb
        exact (abs_sub_le _ (quadrantAverage (fun a => g₂ (a + c)) n) _).trans
          (add_le_add hb (quadrantAverage_shiftBound g₂ (fun a => weightBound a A (h • x) (h • x)) c n))
      exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using bd n)
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have translatedInt (n : ℕ) :
        p n ((fun g => h * g) ⁻¹' A) - p n A = ∫ x, ave n A x (h • x) - ave n A (h • x) (h • x) ∂μ := by
      calc
        _ = (∫ x, ave n A x (h • x) ∂μ) - ∫ x, ave n A x x ∂μ := by
          simp only [p, ave, quadrantAverage, weight, orbitTargets_mapLeft]
        _ = (∫ x, ave n A x (h • x) ∂μ) - ∫ x, ave n A (h • x) (h • x) ∂μ := by
          rw [(acts h).integral_comp move.measurableEmbedding (fun x => ave n A x x)]
        _ = _ := (integral_sub (integrableAve n A h) (movedInt n)).symm
    simp_rw [translatedInt]
    have hm (n : ℕ) : AEStronglyMeasurable (fun x => ave n A x (h • x) - ave n A (h • x) (h • x)) μ :=
      ((integrableAve n A h).sub (movedInt n)).aestronglyMeasurable
    have normBound (n : ℕ) : ∀ᵐ x ∂μ, ‖ave n A x (h • x) - ave n A (h • x) (h • x)‖ ≤ 1 :=
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(aveBound n A x (h • x)).1, (aveBound n A x (h • x)).2,
          (aveBound n A (h • x) (h • x)).1, (aveBound n A (h • x) (h • x)).2]
    simpa using tendsto_integral_of_dominated_convergence (bound := fun _ : X => 1)
      hm (integrable_const 1) normBound (Filter.Eventually.of_forall pointLimit)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchOrbitAverages

-- BEGIN COMPLETE MODULE ComparisonProof.BenchBernoulliObstruction
section
                                         
                                         

set_option autoImplicit false

open MeasureTheory

namespace HypersmoothCounterexamples.Comparisons

theorem bernoulli_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible BernoulliWitness.Orbit (ShiftRel d Cantor) := by
  letI : Nonempty BernoulliWitness.X := nonempty_of_isProbabilityMeasure BernoulliWitness.μ
  rintro ⟨f,hf,hred⟩
  obtain ⟨p,hPos,hTotal,hAdd,hInv⟩ := exists_approximate_invariant_masses
    BernoulliWitness.μ BernoulliWitness.smul_preserving BernoulliWitness.smul_orbit_injective
    d f hf hred
  exact BernoulliWitness.no_approximately_invariant_mass p hTotal hPos hAdd
    (fun a => hInv (BernoulliWitness.letterGroup a) (BernoulliWitness.cone a))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchBernoulliObstruction

-- BEGIN COMPLETE MODULE Solutions.ComparisonOtherBenchmarks
section
                                         
                                         
                                          
                                           
                                     
                                     
                                          
                                        
                                                

set_option autoImplicit false

open Set Function Topology TopologicalSpace

namespace HypersmoothCounterexamples.Comparisons

universe u v

private def RaisedOrbit (x y : ULift.{u} BernoulliWitness.X) : Prop :=
  BernoulliWitness.Orbit x.down y.down

private theorem raised_standardBorel : StandardBorelSpace (ULift.{u} BernoulliWitness.X) := by
  obtain ⟨t,hB,hP⟩ := (inferInstance : StandardBorelSpace BernoulliWitness.X).polish
  letI : TopologicalSpace BernoulliWitness.X := t
  letI : BorelSpace BernoulliWitness.X := hB
  letI : PolishSpace BernoulliWitness.X := hP
  letI : TopologicalSpace (ULift.{u} BernoulliWitness.X) := inferInstance
  letI : PolishSpace (ULift.{u} BernoulliWitness.X) :=
    Homeomorph.ulift.isClosedEmbedding.polishSpace
  infer_instance

private theorem raised_countable : IsCountableBorelRel RaisedOrbit.{u} := by
  refine ⟨BernoulliWitness.orbit_equivalence.comap ULift.down, ?_, ?_⟩
  · exact BernoulliWitness.orbit_countableBorel.2.1.preimage
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd))
  · intro x
    have h : {y : ULift.{u} BernoulliWitness.X | RaisedOrbit x y} =
        ULift.up '' {y | BernoulliWitness.Orbit x.down y} := by
      ext y
      exact ⟨fun hy => ⟨y.down,hy,ULift.up_down y⟩,
        fun ⟨z,hz,hz'⟩ => hz' ▸ (show RaisedOrbit x ⟨z⟩ from hz)⟩
    rw [h]
    exact (BernoulliWitness.orbit_countableBorel.2.2 x.down).image _

private theorem raised_treeable : IsBorelTreeable RaisedOrbit.{u} := by
  let e : ULift.{u} BernoulliWitness.X ≃ BernoulliWitness.X := Equiv.ulift
  let G := BernoulliWitness.treeGraph.comap e.toEmbedding
  let g : G ≃g BernoulliWitness.treeGraph := SimpleGraph.Iso.comap e _
  refine ⟨G, ?_, g.isAcyclic_iff.mpr BernoulliWitness.treeGraph_acyclic, fun x y => ?_⟩
  · exact BernoulliWitness.treeGraph_measurable.preimage
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd))
  · exact (BernoulliWitness.treeGraph_reachable x.down y.down).trans g.reachable_iff

private theorem orbit_to_raised : BorelReducible BernoulliWitness.Orbit RaisedOrbit.{u} :=
  ⟨ULift.up, measurable_up, fun _ _ => Iff.rfl⟩

private theorem diagonal_power {X : Type*} [MeasurableSpace X] (E : X → X → Prop) :
    BorelReducible E (PowerRel (ι := ℕ) E) :=
  ⟨fun x _ => x, measurable_pi_lambda _ (fun _ => measurable_id),
    fun _ _ => ⟨fun h _ => h, fun h => h 0⟩⟩

private theorem countable_benchmarks (R : BenchmarkedShift)
    (hBern : ¬ BorelReducible BernoulliWitness.Orbit R.rel)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : X → X → Prop}
    (hCount : IsCountableBorelRel E) (hOrbit : BorelReducible BernoulliWitness.Orbit E) :
    BorelIncomparable R.rel E ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) E) := by
  have first := (E1_strict_benchmarked R).1
  have hRight := diagonal_power E
  have hPower : ¬ BorelReducible R.rel (PowerRel (ι := ℕ) E) := fun h =>
    bench_E1_not_borelReducible_countablePower hCount.2.2 (first.trans h)
  exact ⟨⟨fun h => hPower (h.trans hRight), fun h => hBern (hOrbit.trans h)⟩,
    ⟨hPower, fun h => hBern (hOrbit.trans (hRight.trans h))⟩⟩

theorem quadrantOtherBenchmarks_of_bernoulli
    (hBern : ∀ d, ¬ BorelReducible BernoulliWitness.Orbit (ShiftRel d Cantor))
    (R : BenchmarkedShift) :
    BorelIncomparable R.rel EqualCountableSets ∧
      BorelIncomparable R.rel SummableSymmetricDifference ∧
      BorelIncomparable R.rel ModC0 ∧
      (∀ p : ℝ, 1 ≤ p → BorelIncomparable R.rel (ModLp p)) ∧
      BorelIncomparable R.rel EquivalentCantorMeasures ∧
      (∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (Einf : X → X → Prop),
        IsUniversalCountableBorelRel Einf →
          BorelIncomparable R.rel Einf ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) Einf)) ∧
      (∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y] (EinfT : Y → Y → Prop),
        IsUniversalCountableTreeableBorelRel EinfT →
          BorelIncomparable R.rel EinfT ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) EinfT)) := by
  have first := (E1_strict_benchmarked R).1
  obtain ⟨d,hd⟩ := benchmarked_to_cantor R
  have hNo : ¬ BorelReducible BernoulliWitness.Orbit R.rel := fun h => hBern d (h.trans hd)
  refine ⟨⟨fun h => bench_E1_not_borelReducible_equalCountableSets (first.trans h),
    fun h => E3_not_borelReducible_benchmarked R (bench_E3_to_equalCountableSets.trans h)⟩,
    ⟨fun h => bench_E1_not_borelReducible_ModLp 1 le_rfl
      (first.trans (h.trans bench_summableSymmetricDifference_to_ModLp)),
      fun h => bench_E2_not_borelReducible_shift d (h.trans hd)⟩,
    ⟨fun h => bench_E1_not_borelReducible_ModC0 (first.trans h),
      fun h => bench_modC0_not_borelReducible_shift d (h.trans hd)⟩,
    fun p hp => ⟨fun h => bench_E1_not_borelReducible_ModLp p hp (first.trans h),
      fun h => bench_modLp_not_borelReducible_shift d p hp (h.trans hd)⟩,
    ⟨fun h => bench_E1_not_borelReducible_equivalentCantorMeasures (first.trans h),
      fun h => bench_equivalentCantorMeasures_not_borelReducible_shift d (h.trans hd)⟩,
    ?_, ?_⟩
  · intro X _ _ E hE
    letI : StandardBorelSpace (ULift.{u} BernoulliWitness.X) := raised_standardBorel
    exact countable_benchmarks R hNo hE.1
      (orbit_to_raised.trans (hE.2 (ULift.{u} BernoulliWitness.X) RaisedOrbit raised_countable))
  · intro Y _ _ E hE
    letI : StandardBorelSpace (ULift.{v} BernoulliWitness.X) := raised_standardBorel
    exact countable_benchmarks R hNo hE.1
      (orbit_to_raised.trans (hE.2.2 (ULift.{v} BernoulliWitness.X) RaisedOrbit
        raised_countable raised_treeable))

theorem quadrantOtherBenchmarks (R : BenchmarkedShift) :
    BorelIncomparable R.rel EqualCountableSets ∧
      BorelIncomparable R.rel SummableSymmetricDifference ∧
      BorelIncomparable R.rel ModC0 ∧
      (∀ p : ℝ, 1 ≤ p → BorelIncomparable R.rel (ModLp p)) ∧
      BorelIncomparable R.rel EquivalentCantorMeasures ∧
      (∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (Einf : X → X → Prop),
        IsUniversalCountableBorelRel Einf →
          BorelIncomparable R.rel Einf ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) Einf)) ∧
      (∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y] (EinfT : Y → Y → Prop),
        IsUniversalCountableTreeableBorelRel EinfT →
          BorelIncomparable R.rel EinfT ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) EinfT)) :=
  quadrantOtherBenchmarks_of_bernoulli bernoulli_not_borelReducible_shift R

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonOtherBenchmarks

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples in
theorem solution
    (R : BenchmarkedShift) :
    BorelIncomparable R.rel EqualCountableSets ∧
      BorelIncomparable R.rel SummableSymmetricDifference ∧
      BorelIncomparable R.rel ModC0 ∧
      (∀ p : ℝ, 1 ≤ p → BorelIncomparable R.rel (ModLp p)) ∧
      BorelIncomparable R.rel EquivalentCantorMeasures ∧
      (∀ (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (Einf : X → X → Prop),
        IsUniversalCountableBorelRel Einf →
          BorelIncomparable R.rel Einf ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) Einf)) ∧
      (∀ (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] (EinfT : Y → Y → Prop),
        IsUniversalCountableTreeableBorelRel EinfT →
          BorelIncomparable R.rel EinfT ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) EinfT)) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.quadrantOtherBenchmarks
  | apply @HypersmoothCounterexamples.Comparisons.quadrantOtherBenchmarks <;> assumption

#print axioms solution
