import ComparisonProof.BenchCofinalFinite
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Function MeasureTheory

namespace HypersmoothCounterexamples.Comparisons

theorem measurable_variable_vadd {d : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    {A : X → Quadrant d} (hA : Measurable A) :
    Measurable (fun x : X => A x +ᵥ x) := by
  intro S hS
  change MeasurableSet {x : X | A x +ᵥ x ∈ S}
  rw [show {x | A x +ᵥ x ∈ S} =
      ⋃ a : Quadrant d, {x | A x = a} ∩ {x | a +ᵥ x ∈ S} by
    ext x
    simp [And.comm]]
  exact MeasurableSet.iUnion fun a =>
    (hA (measurableSet_singleton a)).inter (hT a hS)

/-- Choose synchronized actual crops from a finite eventual-state refinement. -/
theorem exists_cofinalCrops_of_finite_orbit_refinement {d : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (A : ℕ → X → Quadrant d) (hA : ∀ n, Measurable (A n))
    (hFiniteStates : ∀ x : X, ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, EventualEq (fun n => A n (a +ᵥ x) +ᵥ (a +ᵥ x))
        (fun n => A n (b +ᵥ x) +ᵥ (b +ᵥ x))) :
    ∃ C : ℕ → X → Quadrant d, (∀ n, Measurable (C n)) ∧
      ∀ x y : X, ActionRel (d := d) x y →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x = C n y +ᵥ y := by
  classical
  let state (n : ℕ) (x : X) := A n x +ᵥ x
  have hState (n : ℕ) : Measurable (state n) := measurable_variable_vadd hT (hA n)
  obtain ⟨enc,hEnc,hInject⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (x : X) (n : ℕ) := enc (state n x)
  have hg : Measurable g := measurable_pi_lambda _ fun n => hEnc.comp (hState n)
  have hFinite (x : X) : ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, E1 (g (a +ᵥ x)) (g (b +ᵥ x)) := by
    obtain ⟨S,hS⟩ := hFiniteStates x
    refine ⟨S,fun a => ?_⟩
    obtain ⟨b,hb,N,hN⟩ := hS a
    exact ⟨b,hb,N,fun n hn => congrArg enc (hN n hn)⟩
  let F (x y : X) := E1 (g x) (g y)
  have hF : Equivalence F := bench_eventualEq_equivalence.comap g
  let Qual (x : X) (a : Quadrant d) : Prop :=
    ∀ b : Quadrant d, ∃ c : Quadrant d, F (a +ᵥ x) ((b + c) +ᵥ x)
  have hQualMeas (a : Quadrant d) : MeasurableSet {x | Qual x a} := by
    simp only [Qual, setOf_forall, setOf_exists]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iUnion (fun c => ?_))
    exact bench_measurableSet_eventualEq.preimage
      ((hg.comp (hT a)).prodMk (hg.comp (hT (b + c))))
  have hQualTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Qual x a) : ∃ b, Qual y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨u, v, huv⟩ := hxy
    obtain ⟨c, hac⟩ := ha u
    have hAlign (z : Quadrant d) : (u + z) +ᵥ x = (v + z) +ᵥ y := by
      rw [add_comm u z, add_comm v z, add_vadd, add_vadd, huv]
    rw [hAlign c] at hac
    refine ⟨v + c, ?_, hac⟩
    intro b
    obtain ⟨t, hat⟩ := ha (u + b)
    rw [add_assoc u b t, hAlign, ← add_assoc, add_comm v b, add_assoc] at hat
    exact ⟨v + t, hF.trans (hF.symm hac) hat⟩
  have hQualNonempty (x : X) : ∃ a, Qual x a := by
    by_contra! hn
    obtain ⟨S, hS⟩ := hFinite x
    have hObs (a : Quadrant d) : ∃ b : Quadrant d, ∀ c : Quadrant d,
        ¬ F (a +ᵥ x) ((b + c) +ᵥ x) := by
      simpa only [Qual, not_forall, not_exists] using hn a
    choose obs hobs using hObs
    obtain ⟨b, hb, hab⟩ := hS (∑ a ∈ S, obs a)
    have heq : obs b + (∑ a ∈ S.erase b, obs a) = ∑ a ∈ S, obs a :=
      Finset.add_sum_erase _ _ hb
    exact hobs b _ (heq.symm ▸ hF.symm hab)
  let Rep (x : X) (a : Quadrant d) : Prop := Qual x a ∧
    ∀ b : Quadrant d, Encodable.encode b < Encodable.encode a →
      Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)
  have hRepMeas (a : Quadrant d) : MeasurableSet {x | Rep x a} := by
    change MeasurableSet ({x | Qual x a} ∩ {x | ∀ b : Quadrant d,
      Encodable.encode b < Encodable.encode a → Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)})
    apply (hQualMeas a).inter
    simp only [setOf_forall]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iInter (fun (_ : Encodable.encode b <
      Encodable.encode a) => ?_))
    have hm : MeasurableSet {x | F (a +ᵥ x) (b +ᵥ x)} :=
      bench_measurableSet_eventualEq.preimage ((hg.comp (hT a)).prodMk (hg.comp (hT b)))
    exact ((hQualMeas b).inter hm).compl.congr (Set.ext (fun _ => by simp))
  have hRepChoose {x : X} {a : Quadrant d} (ha : Qual x a) :
      ∃ b, Rep x b ∧ F (a +ᵥ x) (b +ᵥ x) := by
    let P (n : ℕ) : Prop := ∃ b : Quadrant d, Encodable.encode b = n ∧
      Qual x b ∧ F (a +ᵥ x) (b +ᵥ x)
    have hex : ∃ n, P n := ⟨Encodable.encode a, a, rfl, ha, hF.refl _⟩
    obtain ⟨b, hb, hbq, hab⟩ := Nat.find_spec hex
    exact ⟨b, ⟨hbq, fun c hc hcq hbc =>
      Nat.not_lt_of_ge (Nat.find_min' hex ⟨c, rfl, hcq, hF.trans hab hbc⟩)
        (hb ▸ hc)⟩, hab⟩
  have hRepEq {x : X} {a b : Quadrant d} (ha : Rep x a) (hb : Rep x b)
      (hab : F (a +ᵥ x) (b +ᵥ x)) : a = b := by
    rcases lt_trichotomy (Encodable.encode a) (Encodable.encode b) with hlt | heq | hgt
    · exact (hb.2 a hlt ha.1 (hF.symm hab)).elim
    · exact Encodable.encode_injective heq
    · exact (ha.2 b hgt hb.1 hab).elim
  have hRepFinite (x : X) : (setOf (Rep x)).Finite := by
    obtain ⟨S, hS⟩ := hFinite x
    choose sel hsel hlink using hS
    have hInj : Set.InjOn sel (setOf (Rep x)) := by
      intro a ha b hb heq
      exact hRepEq ha hb (hF.trans (hlink a) (heq ▸ hF.symm (hlink b)))
    exact Set.Finite.of_finite_image (S.finite_toSet.subset (by
      rintro _ ⟨a, _, rfl⟩
      exact hsel a)) hInj
  have hRepTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Rep x a) : ∃ b, Rep y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨b, hb, hab⟩ := hQualTransfer hxy ha.1
    obtain ⟨c, hc, hbc⟩ := hRepChoose hb
    exact ⟨c, hc, hF.trans hab hbc⟩
  obtain ⟨enumerate, hEnumerate⟩ := exists_surjective_nat (Quadrant d)
  let key (n : ℕ) (x : X) (a : Quadrant d) := embeddingReal X (state n (a +ᵥ x))
  have keyMeas (n : ℕ) (a : Quadrant d) : Measurable (fun x => key n x a) :=
    (measurableEmbedding_embeddingReal X).measurable.comp ((hState n).comp (hT a))
  let best (n k : ℕ) (x : X) := Rep x (enumerate k) ∧
    ∀ b : Quadrant d, Rep x b → key n x (enumerate k) ≤ key n x b
  have bestExists (n : ℕ) (x : X) : ∃ k, best n k x := by
    obtain ⟨a,ha⟩ := hQualNonempty x
    obtain ⟨b,hb,_⟩ := hRepChoose ha
    obtain ⟨t,ht,hBest⟩ := Set.exists_min_image (setOf (Rep x)) (key n x)
      (hRepFinite x) ⟨b,hb⟩
    obtain ⟨k,rfl⟩ := hEnumerate t
    exact ⟨k,ht,hBest⟩
  have bestMeas (n k : ℕ) : MeasurableSet {x | best n k x} := by
    change MeasurableSet ({x | Rep x (enumerate k)} ∩
      {x | ∀ b : Quadrant d, Rep x b → key n x (enumerate k) ≤ key n x b})
    apply (hRepMeas _).inter
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun b => ?_
    rw [show {x | Rep x b → key n x (enumerate k) ≤ key n x b} =
      {x | Rep x b}ᶜ ∪ {x | key n x (enumerate k) ≤ key n x b} by ext x; simp [imp_iff_not_or]]
    exact (hRepMeas b).compl.union (measurableSet_le (keyMeas n _) (keyMeas n b))
  let chooseRep (n : ℕ) (x : X) := enumerate (Nat.find (bestExists n x))
  let C (n : ℕ) (x : X) := A n (chooseRep n x +ᵥ x) + chooseRep n x
  have hBest (n : ℕ) (x : X) : Rep x (chooseRep n x) ∧
      ∀ b : Quadrant d, Rep x b → key n x (chooseRep n x) ≤ key n x b :=
    Nat.find_spec (bestExists n x)
  have hC (n : ℕ) : Measurable (C n) :=
    Measurable.find (f := fun k x => A n (enumerate k +ᵥ x) + enumerate k)
      (p := best n) (fun k =>
        (measurable_of_countable (fun a : Quadrant d => a + enumerate k)).comp
          ((hA n).comp (hT (enumerate k)))) (bestMeas n) (bestExists n)
  have eventuallyTransfer {u v : X} (huv : ActionRel (d := d) u v) : ∃ k : ℕ,
      ∀ a : Quadrant d, Rep u a → ∀ l ≥ k, ∃ b : Quadrant d,
        Rep v b ∧ key l u a = key l v b := by
    let S := (hRepFinite u).toFinset
    have hS (a : S) : Rep u a.val :=
      (Set.Finite.mem_toFinset (hRepFinite u)).mp a.property
    have h (a : S) : ∃ b : Quadrant d, Rep v b ∧ F (a.val +ᵥ u) (b +ᵥ v) :=
      hRepTransfer huv (hS a)
    choose b hb hF' using h
    have hN (a : S) : ∃ N : ℕ, ∀ l ≥ N, g (a.val +ᵥ u) l = g (b a +ᵥ v) l :=
      hF' a
    choose N hN' using hN
    refine ⟨Finset.univ.sup N, fun a ha l hl => ?_⟩
    let a' : S := ⟨a, (Set.Finite.mem_toFinset (hRepFinite u)).mpr ha⟩
    have hle : N a' ≤ l := (Finset.le_sup (Finset.mem_univ a')).trans hl
    exact ⟨b a', hb a', congrArg (embeddingReal X) (hInject (hN' a' l hle))⟩
  refine ⟨C,hC,?_⟩
  intro x y he
  obtain ⟨L,hL⟩ := eventuallyTransfer he
  obtain ⟨M,hM⟩ := eventuallyTransfer (bench_actionRel_equivalence.symm he)
  refine ⟨max L M,fun n hn => ?_⟩
  obtain ⟨b,hb,eb⟩ := hL (chooseRep n x) (hBest n x).1 n ((le_max_left _ _).trans hn)
  obtain ⟨a,ha,ea⟩ := hM (chooseRep n y) (hBest n y).1 n ((le_max_right _ _).trans hn)
  have e : key n x (chooseRep n x) = key n y (chooseRep n y) := by
    apply le_antisymm
    · rw [ea]
      exact (hBest n x).2 a ha
    · rw [eb]
      exact (hBest n y).2 b hb
  have ee := (measurableEmbedding_embeddingReal X).injective e
  change A n (chooseRep n x +ᵥ x) +ᵥ (chooseRep n x +ᵥ x) =
    A n (chooseRep n y +ᵥ y) +ᵥ (chooseRep n y +ᵥ y) at ee
  simpa only [← add_vadd] using ee

end HypersmoothCounterexamples.Comparisons