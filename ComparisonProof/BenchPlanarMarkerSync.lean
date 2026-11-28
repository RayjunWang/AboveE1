import ComparisonProof.BenchPlanarMarkerFusion
import ComparisonProof.BenchSchneiderCropAssembly

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter Function

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem PlanarTrajectory.pos_measurable {X : Type*}
    [MeasurableSpace X] [AddAction (Quadrant 2) X]
    (D : PlanarTrajectory X)
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hC : ∀ n, Measurable (D.palette n)) (hA : ∀ n, Measurable (D.chart n))
    (n : ℕ) : Measurable (D.pos n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hp : Measurable (D.cropStep n) := (measurable_of_countable
      (fun q : Quadrant 2 × Quadrant 2 => q.1 - q.2)).comp ((hA (n+1)).prodMk (hA n))
    have hm : Measurable (D.marked n) :=
      (selectedPlanarSite_measurable _ _ _ _ hT (hC n) _).comp
        ((D.state_measurable hT hC hA n).prodMk hp)
    exact (measurable_of_countable (fun q : Quadrant 2 × Quadrant 2 => q.1 + q.2)).comp
      (ih.prodMk ((measurable_of_countable planarSite).comp hm))

private theorem finite_range_of_synchronized_collision {A B : Type*} (f : A → B)
    (h : ∀ a : Fin 26 → A, ∃ i j, i ≠ j ∧ f (a i) = f (a j)) : (range f).Finite := by
  classical
  by_contra hf
  letI : Infinite (range f) := Set.infinite_coe_iff.mpr hf
  let e : Fin 26 ↪ range f := Fin.valEmbedding.trans (Infinite.natEmbedding (range f))
  choose a ha using fun j : Fin 26 => (e j).property
  obtain ⟨i,j,hne,heq⟩ := h a
  exact hne (e.injective (Subtype.ext ((ha i).symm.trans (heq.trans (ha j)))))

private def synchronizedRadiusSize : ℕ → ℕ
  | 0 => 0
  | n+1 => synchronizedRadiusSize n + (n + 4 * synchronizedRadiusSize n + 1)

private def synchronizedMarkerRadius (n : ℕ) : ℕ := n + 4 * synchronizedRadiusSize n + 1

/-- Finite colors on the saturated subgroup and eventual alignment in
the complementary quotient give hypersmoothness on one planar stratum. -/
theorem bench_synchronizedCrops_of_planar_alignment {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (Λ : AddSubgroup PlaneLattice)
    (proj : PlaneLattice →+ PlaneLattice) (hProj : ∀ v, v-proj v ∈ Λ)
    (hPalette : ∀ r : ℕ, ∃ m : ℕ, ∃ c : X → Fin m, Measurable c ∧
      ∀ x y a b, (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
        a +ᵥ x = b +ᵥ y → cropDifference a b ∈ Λ → a ≠ b → c x ≠ c y)
    (p : ℕ → X → PlaneLattice) (hp : ∀ n, Measurable (p n))
    (hAlign : ∀ x y a b, a +ᵥ x = b +ᵥ y →
      ∀ᶠ n in atTop, p n x-p n y = proj (cropDifference a b)) :
    ∃ C : ℕ → X → Quadrant 2, (∀ n, Measurable (C n)) ∧
      ∀ x y : X, ActionRel (d := 2) x y →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x = C n y +ᵥ y := by
  classical
  choose m c hCm hCp using fun n => hPalette (synchronizedMarkerRadius n)
  let L (n : ℕ) := n + (m n+1)*synchronizedMarkerRadius n
  obtain ⟨A,hA₀,hAm,hGrow,hAl⟩ := exists_alignedSchedule p hp L
  let D : PlanarTrajectory X := ⟨Λ,synchronizedMarkerRadius,synchronizedRadiusSize,
    fun n x => (c n x).val,m,fun n x => (c n x).isLt,A,fun n x i => by
      change A n x i ≤ A (n+1) x i
      exact (Nat.le_add_right _ _).trans (hGrow n x i)⟩
  have hADeep (n : ℕ) (x : X) (i : Fin 2) :
      n + (D.limit n+1)*D.radius n ≤ D.cropStep n x i := by
    have h := hGrow n x i
    change L n ≤ A (n+1) x i - A n x i
    omega
  have hCd (n : ℕ) : Measurable (D.palette n) := (measurable_of_countable Fin.val).comp (hCm n)
  have hProper (n : ℕ) (x y : X) (a b : Quadrant 2)
      (ha : ∀ i, a i ≤ D.radius n) (hb : ∀ i, b i ≤ D.radius n)
      (h : a +ᵥ x = b +ᵥ y) (hd : cropDifference a b ∈ D.subgroup) (hne : a ≠ b) :
      D.palette n x ≠ D.palette n y := fun he => hCp n x y a b ha hb h hd hne (Fin.ext he)
  have hP := D.related_states_coalesce hA₀ rfl (fun _ => rfl) (fun n => by
    change n + 2 * synchronizedRadiusSize n ≤ n + 4 * synchronizedRadiusSize n + 1
    omega) hADeep hProper proj hProj
    (fun x y a b h => eventually_atTop.mpr (hAl x y _ (eventually_atTop.mp (hAlign x y a b h))))
  obtain ⟨code,hcode,hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (x : X) (n : ℕ) := code (D.state n x)
  have hg : Measurable g :=
    measurable_pi_lambda _ fun n => hcode.comp (D.state_measurable hT hCd hAm n)
  apply exists_cofinalCrops_of_finite_orbit_refinement hT D.pos (D.pos_measurable hT hCd hAm)
  intro x
  let F : Setoid X := ⟨fun a b => E1 (g a) (g b), bench_eventualEq_equivalence.comap g⟩
  let name (a : Quadrant 2) : Quotient F := Quotient.mk F (a +ᵥ x)
  have hFin := finite_range_of_synchronized_collision name (fun s => by
    obtain ⟨i,j,hij,n,hn⟩ := hP x (fun j => s j +ᵥ x)
      (fun j => bench_actionRel_translate (s j) x)
    exact ⟨i,j,hij,Quotient.sound ⟨n,fun k hk => congrArg code (hn k hk)⟩⟩)
  let q (r : range name) : Quadrant 2 := r.property.choose
  letI : Fintype (range name) := hFin.fintype
  let S := Finset.univ.image q
  refine ⟨S,fun a => ?_⟩
  let r : range name := ⟨name a,mem_range_self a⟩
  have hb : q r ∈ S := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  have h : E1 (g (a +ᵥ x)) (g (q r +ᵥ x)) := Quotient.exact (r.property.choose_spec.symm)
  obtain ⟨n,hn⟩ := h
  exact ⟨q r,hb,n,fun l hl => hinj (hn l hl)⟩

theorem synchronizedCropsOn_of_planarBoundedPalettes {A : Type u}
    [MeasurableSpace A] [StandardBorelSpace A]
    (S : Set (FreeArray 2 A)) (hS : MeasurableSet S)
    (hInv : ∀ x y, FreeShiftRel 2 A x y → (x ∈ S ↔ y ∈ S))
    (hPalette : HasPlanarBoundedPalettes S) :
    SynchronizedCropsOn S := by
  let X := FreeArray 2 A
  let hForward (a : Quadrant 2) (x : Quadrant 2 → A) (hx : HasFreeTranslates x) :=
    freeTranslates_forward a hx
  letI : AddAction (Quadrant 2) X :=
    bench_subtypeShiftAction HasFreeTranslates hForward (AddMonoidHom.id _)
  have hT (a : Quadrant 2) : Measurable (fun x : X => a +ᵥ x) :=
    bench_subtypeShift_measurable HasFreeTranslates hForward (AddMonoidHom.id _) a
  letI : StandardBorelSpace X := (measurableSet_hasFreeTranslates (A := A)).standardBorel
  letI : StandardBorelSpace S := hS.standardBorel
  have hClosed (a : Quadrant 2) (x : S) : a +ᵥ x.val ∈ S :=
    (hInv x.val (a +ᵥ x.val) (quadrantFuture_shift x.val.val a)).mp x.property
  letI : AddAction (Quadrant 2) S := {
    vadd a x := ⟨a +ᵥ x.val,hClosed a x⟩
    zero_vadd x := Subtype.ext (zero_vadd _ _)
    add_vadd a b x := Subtype.ext (add_vadd _ _ _) }
  have hTS (a : Quadrant 2) : Measurable (fun x : S => a +ᵥ x) :=
    ((hT a).comp measurable_subtype_coe).subtype_mk
  have palette (r : ℕ) : ∃ k : ℕ, ∃ c : S → Fin k, Measurable c ∧
      ∀ x y a b, (∀ i, a i ≤ r) → (∀ i, b i ≤ r) → a +ᵥ x = b +ᵥ y →
        cropDifference a b ∈ (⊤ : AddSubgroup PlaneLattice) → a ≠ b → c x ≠ c y := by
    obtain ⟨k,c,hc,h⟩ := hPalette r
    refine ⟨k,c,hc,fun x y a b ha hb e _ hne => h x y a b ha hb hne ?_⟩
    exact congrArg (fun z : S => z.val.val) e
  obtain ⟨C,hC,hSync⟩ := bench_synchronizedCrops_of_planar_alignment hTS ⊤ 0
    (fun _ => AddSubgroup.mem_top _) palette (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ _ _ _ _ => Filter.Eventually.of_forall fun _ => by simp)
  refine ⟨C,hC,?_⟩
  intro x y e
  obtain ⟨a,b,he⟩ := e
  obtain ⟨N,hN⟩ := hSync x y ⟨a,b,Subtype.ext (Subtype.ext he)⟩
  exact ⟨N,fun n hn => congrArg (fun z : S => z.val.val) (hN n hn)⟩

theorem synchronizedCropsOn_univ_of_unitDirectionCropDichotomies
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] [Finite A]
    (hBase : ∀ (B : Type u) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionCropDichotomy B p q) :
    SynchronizedCropsOn (Set.univ : Set (FreeArray 2 A)) := by
  obtain ⟨S,hS,hInv,hPalette,hFinish⟩ := assemble_unitDirectionCropDichotomies A hBase
  exact hFinish (synchronizedCropsOn_of_planarBoundedPalettes S hS hInv hPalette)

end HypersmoothCounterexamples.Comparisons
