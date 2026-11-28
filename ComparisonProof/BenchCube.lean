import ComparisonProof.BenchCategory
import ComparisonProof.Core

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
