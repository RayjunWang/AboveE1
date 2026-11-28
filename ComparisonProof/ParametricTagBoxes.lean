import ComparisonProof.TwoTracks
import HypersmoothProof.GalvinPrikry

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A product of copies of Cantor space with an independent embedding in each coordinate. -/
structure TagRectangle where
  embed : ℕ → Cantor → Cantor
  embedding : ∀ m, Topology.IsEmbedding (embed m)

def TagRectangle.carrier (P : TagRectangle) : Set (ℕ → Cantor) :=
  {x | ∀ m, x m ∈ Set.range (P.embed m)}

theorem TagRectangle.ext_embed {P Q : TagRectangle} (h : P.embed = Q.embed) : P = Q := by
  cases P with
  | mk f hf =>
    cases Q with
    | mk g hg =>
      dsimp only at h
      subst g
      rfl

def TagRectangle.initial : TagRectangle where
  embed _ := id
  embedding _ := Topology.IsEmbedding.id

theorem TagRectangle.nonempty (P : TagRectangle) : P.carrier.Nonempty :=
  ⟨fun m => P.embed m (fun _ => false), fun _ => Set.mem_range_self _⟩

theorem TagRectangle.compactCoordinate (P : TagRectangle) (m : ℕ) :
    IsCompact (Set.range (P.embed m)) := isCompact_range (P.embedding m).continuous

def tagPrefix (a : Cantor) (n : ℕ) (x : Cantor) (i : ℕ) : Bool :=
  if i < n then a i else x (i - n)

theorem tagPrefix_continuous (a : Cantor) (n : ℕ) : Continuous (tagPrefix a n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simpa [tagPrefix, h] using (continuous_const : Continuous (fun _ : Cantor => a i))
  · simpa [tagPrefix, h] using (continuous_apply (i - n) : Continuous (fun x : Cantor => x (i - n)))

theorem tagPrefix_injective (a : Cantor) (n : ℕ) : Function.Injective (tagPrefix a n) := by
  intro x y he
  funext i
  have h := congrFun he (n + i)
  simpa [tagPrefix] using h

theorem tagPrefix_embedding (a : Cantor) (n : ℕ) : Topology.IsEmbedding (tagPrefix a n) :=
  (Continuous.isClosedEmbedding (tagPrefix_continuous a n) (tagPrefix_injective a n)).isEmbedding

theorem tagPrefix_agrees (a x : Cantor) (n i : ℕ) (hi : i < n) : tagPrefix a n x i = a i :=
  if_pos hi

theorem continuous_cantor_finite_reading {g : Cantor → Cantor} (hg : Continuous g)
    (a : Cantor) (n : ℕ) : ∃ N, ∀ x : Cantor, (∀ j < N, x j = a j) → ∀ i < n, g x i = g a i := by
  have one (i : ℕ) : ∃ N, ∀ x : Cantor, (∀ j < N, x j = a j) → g x i = g a i := by
    let U := {x | g x i = g a i}
    have op : IsOpen U := (isOpen_discrete ({g a i} : Set Bool)).preimage ((continuous_apply i).comp hg)
    have mem : a ∈ U := rfl
    obtain ⟨s, _, hs, hsub⟩ := (isOpen_pi_iff.mp op) a mem
    refine ⟨s.sup (fun j => j + 1), fun x hx => hsub ?_⟩
    intro j hj
    rw [hx j ((Nat.lt_succ_self j).trans_le (Finset.le_sup hj))]
    exact (hs j hj).2
  choose N hN using one
  refine ⟨(Finset.range n).sup N, fun x hx i hi => hN i x fun j hj => ?_⟩
  exact hx j (hj.trans_le (Finset.le_sup (Finset.mem_range.mpr hi)))

/-- Split an embedded Cantor set into two smaller embedded sets, each in a
cylinder of the requested depth, and separate the two by one output bit. -/
theorem splitCantorEmbedding {g : Cantor → Cantor} (hg : Topology.IsEmbedding g) (n : ℕ) :
    ∃ (child : Bool → Cantor → Cantor),
      (∀ b, Topology.IsEmbedding (child b)) ∧
      (∀ b, Set.range (child b) ⊆ Set.range g) ∧
      Disjoint (Set.range (child false)) (Set.range (child true)) ∧
      ∀ b x y i, i < n → child b x i = child b y i := by
  let a (b : Bool) : Cantor := fun _ => b
  have dne : g (a false) ≠ g (a true) := by
    intro e
    exact Bool.false_ne_true (congrFun (hg.injective e) 0)
  obtain ⟨j, hj⟩ : ∃ j, g (a false) j ≠ g (a true) j := by
    by_contra! h
    exact dne (funext h)
  choose N hN using fun b => continuous_cantor_finite_reading hg.continuous (a b) (max n (j + 1))
  let child (b : Bool) := g ∘ tagPrefix (a b) (N b)
  have fixed (b : Bool) (x : Cantor) : ∀ i < max n (j + 1), child b x i = g (a b) i :=
    hN b _ (fun i hi => tagPrefix_agrees _ _ _ _ hi)
  refine ⟨child, fun b => hg.comp (tagPrefix_embedding _ _), ?_, ?_, ?_⟩
  · rintro b _ ⟨x, rfl⟩
    exact Set.mem_range_self _
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    exact hj ((fixed false x j ((Nat.lt_succ_self _).trans_le (le_max_right _ _))).symm.trans
      ((congrFun he j).symm.trans (fixed true y j ((Nat.lt_succ_self _).trans_le (le_max_right _ _)))))
  · intro b x y i hi
    exact (fixed b x i (hi.trans_le (le_max_left _ _))).trans (fixed b y i (hi.trans_le (le_max_left _ _))).symm

end HypersmoothCounterexamples.Comparisons
