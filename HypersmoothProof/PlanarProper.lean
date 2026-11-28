import HypersmoothProof.PlanarGeometry
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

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
