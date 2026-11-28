import ComparisonProof.OrbitLimits
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def probeCylinder {J X : Type*} (obs : J → X → Bool) (spec : List (J × Bool)) : Set X :=
  {x | ∀ q ∈ spec, obs q.1 x = q.2}

@[simp] theorem mem_probeCylinder_nil {J X : Type*} (obs : J → X → Bool) (x : X) :
    x ∈ probeCylinder obs [] := by simp [probeCylinder]

theorem probeCylinder_cons {J X : Type*} (obs : J → X → Bool) (q : J × Bool)
    (spec : List (J × Bool)) :
    probeCylinder obs (q :: spec) = {x | obs q.1 x = q.2} ∩ probeCylinder obs spec := by
  ext x
  simp [probeCylinder, or_imp, forall_and]

theorem probeEq_isClopen {X : Type*} [TopologicalSpace X] {p : X → Bool}
    (h : Continuous p) (b : Bool) : IsClopen {x | p x = b} :=
  ⟨isClosed_singleton.preimage h, (isOpen_discrete {b}).preimage h⟩

theorem probeCylinder_isClopen {J X : Type*} [TopologicalSpace X] (obs : J → X → Bool)
    (hc : ∀ j, Continuous (obs j)) (p : List (J × Bool)) :
    IsClopen (probeCylinder obs p) := by
  induction p with
  | nil =>
    have eq : probeCylinder obs [] = Set.univ := by ext x; simp
    rw [eq]
    exact isClopen_univ
  | cons q p ih =>
    rw [probeCylinder_cons]
    exact (probeEq_isClopen (hc q.1) q.2).inter ih

def setAtLeast {X : Type*} (K : Set X) (n : ℕ) : Prop :=
  ∃ f : Fin n → X, Function.Injective f ∧ ∀ i, f i ∈ K

theorem setAtLeast_iff_ncard {X : Type*} {K : Set X} (hK : K.Finite) (n : ℕ) :
    setAtLeast K n ↔ n ≤ K.ncard := by
  classical
  letI : Fintype K := hK.fintype
  have card : Fintype.card K = K.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  constructor
  · rintro ⟨f, hf, hmem⟩
    let g (i : Fin n) : K := ⟨f i, hmem i⟩
    have inj : Function.Injective g := by
      intro a b h
      exact hf (congrArg Subtype.val h)
    simpa only [Fintype.card_fin, card] using Fintype.card_le_of_injective g inj
  · intro hn
    let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
    have hn' : n ≤ Fintype.card K := card.symm ▸ hn
    let g (i : Fin n) : K := e.symm (Fin.castLE hn' i)
    have inj : Function.Injective g := e.symm.injective.comp (Fin.castLE_injective hn')
    exact ⟨fun i => (g i).val, Subtype.val_injective.comp inj, fun i => (g i).property⟩

theorem setInfinite_iff_setAtLeast {X : Type*} (K : Set X) :
    K.Infinite ↔ ∀ n, setAtLeast K n := by
  constructor
  · intro hi n
    obtain ⟨S, hS, hc⟩ := hi.exists_subset_card_eq n
    have hfinite := S.finite_toSet
    have eq : (↑S : Set X).ncard = n := by simpa using hc
    obtain ⟨f, hinj, hf⟩ :=
      (setAtLeast_iff_ncard hfinite n).mpr (le_of_eq eq.symm)
    exact ⟨f, hinj, fun i => hS (hf i)⟩
  · intro hu hf
    have h := (setAtLeast_iff_ncard hf (K.ncard + 1)).mp (hu _)
    omega

theorem setAtLeast_iff_cylinders {J X : Type*} (obs : J → X → Bool)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    (K : Set X) (n : ℕ) :
    setAtLeast K n ↔ ∃ p : Fin n → List (J × Bool),
      Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
        ∀ i, (K ∩ probeCylinder obs (p i)).Nonempty := by
  classical
  constructor
  · rintro ⟨f, hinj, hmem⟩
    let D := Σ i : Fin n, {j : Fin n // i ≠ j}
    let sep (x : D) : J := Classical.choose (hsep (fun h => x.2.property (hinj h)))
    let I : Finset J := Finset.univ.image sep
    let p (i : Fin n) : List (J × Bool) := I.toList.map (fun j => (j, obs j (f i)))
    refine ⟨p, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      let k : D := ⟨i, j, hij⟩
      let t := sep k
      have key : obs t (f i) ≠ obs t (f j) :=
        Classical.choose_spec (hsep (fun h => k.2.property (hinj h)))
      have ht : t ∈ I := Finset.mem_image_of_mem sep (Finset.mem_univ k)
      have at_i := hxi (t, obs t (f i))
        (List.mem_map.mpr ⟨t, (Finset.mem_toList).mpr ht, rfl⟩)
      have at_j := hxj (t, obs t (f j))
        (List.mem_map.mpr ⟨t, (Finset.mem_toList).mpr ht, rfl⟩)
      exact key (at_i.symm.trans at_j)
    · intro i
      refine ⟨f i, hmem i, ?_⟩
      intro q hq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      rfl
  · rintro ⟨p, hpair, hhit⟩
    choose f hf using hhit
    refine ⟨f, ?_, fun i => (hf i).1⟩
    intro i j he
    by_contra hij
    exact (Set.disjoint_left.mp (hpair hij)) (hf i).2 (by simpa only [he] using (hf j).2)

theorem measurableSet_tailOrbitAtLeast {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {U : Set (Quadrant d → A)} (hU : IsClopen U) (n : ℕ) :
    MeasurableSet {x : Quadrant d → A | setAtLeast (tailOrbitLimit x ∩ U) n} := by
  have eq : {x : Quadrant d → A | setAtLeast (tailOrbitLimit x ∩ U) n} =
      ⋃ p : Fin n → List (J × Bool), {x |
        Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
          ∀ i, (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iUnion, Set.inter_assoc] using
      setAtLeast_iff_cylinders obs hsep (tailOrbitLimit x ∩ U) n
  rw [eq]
  apply MeasurableSet.iUnion
  intro p
  by_cases hp : Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j)))
  · have he : {x : Quadrant d → A | Pairwise (fun i j => Disjoint
        (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
        ∀ i, (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} =
        ⋂ i, {x | (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} := by
      ext x
      simp [hp]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_tailOrbitLimit_hits (hU.inter (probeCylinder_isClopen obs hc (p i)))
  · simp [hp]

theorem measurableSet_tailOrbitInfinite {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    MeasurableSet {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Infinite} := by
  have eq : {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Infinite} =
      ⋂ n, {x | setAtLeast (tailOrbitLimit x ∩ U) n} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iInter] using
      setInfinite_iff_setAtLeast (tailOrbitLimit x ∩ U)
  rw [eq]
  exact MeasurableSet.iInter fun n => measurableSet_tailOrbitAtLeast obs hc hsep hU n


theorem measurable_tailOrbit_ncard {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y) :
    Measurable fun x : Quadrant d → A => (tailOrbitLimit x).ncard := by
  let InfiniteTail := {x : Quadrant d → A | (tailOrbitLimit x).Infinite}
  let Enough (n : ℕ) := {x : Quadrant d → A | setAtLeast (tailOrbitLimit x) n}
  have hinf : MeasurableSet InfiniteTail := by
    simpa [InfiniteTail] using measurableSet_tailOrbitInfinite obs hc hsep isClopen_univ
  have henough (n : ℕ) : MeasurableSet (Enough n) := by
    simpa [Enough] using measurableSet_tailOrbitAtLeast obs hc hsep isClopen_univ n
  apply measurable_to_countable'
  intro n
  have eq : (fun x : Quadrant d → A => (tailOrbitLimit x).ncard) ⁻¹' {n} =
      (InfiniteTailᶜ ∩ Enough n ∩ (Enough (n + 1))ᶜ) ∪
      (if n = 0 then InfiniteTail else ∅) := by
    classical
    ext x
    change (tailOrbitLimit x).ncard = n ↔ _
    by_cases h : (tailOrbitLimit x).Finite
    · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      have ni : x ∉ InfiniteTail := fun hi => hi h
      have good (k : ℕ) : x ∈ Enough k ↔ k ≤ (tailOrbitLimit x).ncard :=
        setAtLeast_iff_ncard h k
      have nfalse : x ∉ (if n = 0 then InfiniteTail else ∅) := by
        split <;> simp_all
      rw [good n, good (n + 1)]
      simp [ni, nfalse]
      omega
    · have hi : x ∈ InfiniteTail := h
      rw [(show (tailOrbitLimit x).Infinite from h).ncard]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hi, not_true_eq_false,
        false_and, false_or]
      by_cases hn : n = 0
      · simp [hn, hi]
      · simp [hn, Ne.symm hn]
  rw [eq]
  refine ((hinf.compl.inter (henough n)).inter (henough (n + 1)).compl).union ?_
  split
  · exact hinf
  · exact MeasurableSet.empty

/-- Reading each bit at each site separates Cantor-valued arrays by clopen tests. -/
def cantorArrayProbe {d : ℕ} (q : Quadrant d × ℕ) (x : Quadrant d → Cantor) : Bool :=
  x q.1 q.2

theorem cantorArrayProbe_continuous {d : ℕ} (q : Quadrant d × ℕ) :
    Continuous (cantorArrayProbe q) :=
  (continuous_apply q.2).comp (continuous_apply q.1)

theorem cantorArrayProbe_separates {d : ℕ} {x y : Quadrant d → Cantor} (h : x ≠ y) :
    ∃ q, cantorArrayProbe q x ≠ cantorArrayProbe q y := by
  by_contra! he
  exact h (funext fun u => funext fun j => he (u, j))

theorem measurable_cantorTailOrbit_ncard (d : ℕ) :
    Measurable fun x : Quadrant d → Cantor => (tailOrbitLimit x).ncard :=
  measurable_tailOrbit_ncard cantorArrayProbe cantorArrayProbe_continuous cantorArrayProbe_separates

end HypersmoothCounterexamples.Comparisons

