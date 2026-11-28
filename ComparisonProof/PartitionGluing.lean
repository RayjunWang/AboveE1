import ComparisonProof.TwoTracks
import ComparisonProof.CountableSelection

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem borelReducible_complement_split {X : Type*} [MeasurableSpace X] (E : X → X → Prop)
    (P : Set X) (hP : MeasurableSet P)
    (same : ∀ x y, E x y → (x ∈ P ↔ y ∈ P)) :
    BorelReducible E (SumRel (fun x y : P => E x.val y.val)
      (fun x y : (Pᶜ : Set X) => E x.val y.val)) := by
  classical
  let split (x : X) : P ⊕ (Pᶜ : Set X) :=
    if hx : x ∈ P then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  refine ⟨split, ?_, ?_⟩
  · intro S hS
    have e : split ⁻¹' S =
        Subtype.val '' ((Sum.inl : P → P ⊕ (Pᶜ : Set X)) ⁻¹' S) ∪
        Subtype.val '' ((Sum.inr : (Pᶜ : Set X) → P ⊕ (Pᶜ : Set X)) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      constructor
      · intro hx
        by_cases hp : x ∈ P
        · exact Or.inl ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
        · exact Or.inr ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · simpa [split, x.property] using hx
        · have hp : (x : X) ∉ P := x.property
          simpa [split, hp] using hx
    rw [e]
    exact ((MeasurableEmbedding.subtype_coe hP).measurableSet_image.mpr
      (hS.preimage measurable_inl)).union
      ((MeasurableEmbedding.subtype_coe hP.compl).measurableSet_image.mpr
        (hS.preimage measurable_inr))
  · intro x y
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [split, hx, hy, SumRel]
    · exact fun h => hy ((same x y h).mp hx)
    · exact fun h => hx ((same x y h).mpr hy)

private def binaryTag {d : ℕ} (b : Bool) (x : Quadrant d → Bool) (v : Quadrant d) : Bool × Bool :=
  (b, x v)

private theorem binaryTag_related_iff {d : ℕ} (a b : Bool) (x y : Quadrant d → Bool) :
    CommonFuture (binaryTag a x) (binaryTag b y) ↔ a = b ∧ CommonFuture x y := by
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨congrArg Prod.fst (congrFun h 0), p, q,
      funext fun v => congrArg Prod.snd (congrFun h v)⟩
  · rintro ⟨rfl, p, q, h⟩
    exact ⟨p, q, funext fun v => congrArg (fun b => (a, b)) (congrFun h v)⟩

theorem binaryShift_absorbs_sum {d : ℕ} (axis : Fin d) :
    BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d Bool) := by
  let tag := Sum.elim (binaryTag (d := d) false) (binaryTag true)
  have htag (b : Bool) : Measurable (binaryTag (d := d) b) :=
    measurable_pi_lambda _ fun u => measurable_const.prodMk (measurable_pi_apply u)
  have h : BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d (Bool × Bool)) := by
    refine ⟨tag, (htag false).sumElim (htag true), ?_⟩
    intro x y
    cases x <;> cases y <;>
      simp [tag, ShiftRel, SumRel, binaryTag_related_iff]
  exact h.trans (markerPack_reduces axis twoBitCode_injective)

theorem tagged_partition_reduces {X Y I : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    {E : X → X → Prop} {F : Y → Y → Prop} (i : X → I)
    (fits : ∀ j, MeasurableSet {x | i x = j}) (invariant : ∀ x y, E x y → i x = i y)
    (reductions : ∀ j, BorelReducible (fun x y : {x // i x = j} => E x.val y.val) F)
    (tag : I → Y → Y) (htag : ∀ j, Measurable (tag j))
    (isolates : ∀ j k x y, F (tag j x) (tag k y) ↔ j = k ∧ F x y) :
    BorelReducible E F := by
  classical
  choose g hg hred using reductions
  let branch (j : I) (x : {x // i x = j}) := tag j (g j x)
  let f (x : X) := branch (i x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro S hS
    have eq : f ⁻¹' S = ⋃ j : I, Subtype.val '' ((branch j) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨i x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨j, ⟨z, hz⟩, hm, rfl⟩
        subst j
        exact hm
    rw [eq]
    exact MeasurableSet.iUnion fun j => (MeasurableEmbedding.subtype_coe (fits j)).measurableSet_image.mpr
      (hS.preimage ((htag j).comp (hg j)))
  · intro x y
    have same {j k : I} (x' : {x // i x = j}) (y' : {x // i x = k}) (e : j = k) :
        E x'.val y'.val ↔ F (branch j x') (branch k y') := by
      subst k
      exact (hred j x' y').trans ((isolates j j _ _).trans (and_iff_right rfl)).symm
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (invariant x y h)).mp h
    · intro h
      have hj : i x = i y := ((isolates (i x) (i y) _ _).mp h).1
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ hj).mpr h


theorem countable_partition_to_cantorShift {d : ℕ} {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} (index : X → ℕ) (hindex : Measurable index)
    (invariant : ∀ x y, E x y → index x = index y)
    (branch : ∀ j, BorelReducible (fun x y : {x // index x = j} => E x.val y.val)
      (ShiftRel d Cantor)) :
    BorelReducible E (ShiftRel d Cantor) := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let addTag (n : ℕ) (x : Quadrant d → Cantor) : Quadrant d → Cantor :=
    fun u => code (n, x u)
  refine tagged_partition_reduces index
    (fun j => (MeasurableSet.singleton j).preimage hindex) invariant branch addTag
    (fun j => measurable_pi_lambda _ fun u => hc.comp (measurable_const.prodMk
      (measurable_pi_apply u))) ?_
  intro j k x y
  constructor
  · rintro ⟨a, b, eq⟩
    have pairs (u : Quadrant d) : (j, x (u + a)) = (k, y (u + b)) :=
      hinj (congrFun eq u)
    exact ⟨congrArg Prod.fst (pairs 0), a, b, funext fun u => congrArg Prod.snd (pairs u)⟩
  · rintro ⟨rfl, a, b, eq⟩
    exact ⟨a, b, funext fun u => congrArg (fun z => code (j, z)) (congrFun eq u)⟩

end HypersmoothCounterexamples.Comparisons

