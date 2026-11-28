import ComparisonProof.BenchPlanarChartTransfer
import ComparisonProof.BenchPlanarMarkerPacking
import ComparisonProof.BenchAlignedSchedule

set_option autoImplicit false

open Set Filter Function

namespace HypersmoothCounterexamples.Comparisons

namespace PlanarTrajectory

variable {X : Type*} [AddAction (Quadrant 2) X] (D : PlanarTrajectory X)

private theorem centre_diff {v : PlaneLattice} {x y : X} {a b : Quadrant 2} (n : ℕ)
    (h : cropDifference (D.chart (n+1) x) (D.chart (n+1) y) = v) :
    D.translatedCenter n y (cropDifference a b) - D.translatedCenter n x 0 =
      (D.offset n y - D.offset n x) + (cropDifference a b-v) := by
  simp only [D.translatedCenter_eq, add_zero]
  change integralSite (D.chart (n+1) x) - integralSite (D.chart (n+1) y) = v at h
  rw [← h]
  abel

private theorem cropStep_eq_of_aligned {w : PlaneLattice} {x y : X} (n : ℕ)
    (h₀ : cropDifference (D.chart n x) (D.chart n y) = w)
    (h₁ : cropDifference (D.chart (n+1) x) (D.chart (n+1) y) = w) :
    D.cropStep n x = D.cropStep n y := by
  funext i
  have ha := congrFun h₀ i
  have hb := congrFun h₁ i
  have hc := congrFun (D.cropStep_add n x) i
  have hd := congrFun (D.cropStep_add n y) i
  change (D.chart n x i : ℤ) - D.chart n y i = w i at ha
  change (D.chart (n+1) x i : ℤ) - D.chart (n+1) y i = w i at hb
  change D.cropStep n x i + D.chart n x i = D.chart (n+1) x i at hc
  change D.cropStep n y i + D.chart n y i = D.chart (n+1) y i at hd
  omega

theorem related_states_coalesce
    (hA₀ : ∀ x, D.chart 0 x = 0)
    (hSize₀ : D.size 0 = 0)
    (hSize : ∀ n, D.size (n+1) = D.size n + D.radius n)
    (hRadius : ∀ n, n + 2 * D.size n ≤ D.radius n)
    (hGrow : ∀ n x i, n + (D.limit n+1)*D.radius n ≤ D.cropStep n x i)
    (hProper : ∀ n x y a b,
      (∀ i, a i ≤ D.radius n) → (∀ i, b i ≤ D.radius n) →
      a +ᵥ x = b +ᵥ y → cropDifference a b ∈ D.subgroup → a ≠ b →
      D.palette n x ≠ D.palette n y)
    (proj : PlaneLattice →+ PlaneLattice) (hProj : ∀ v, v-proj v ∈ D.subgroup)
    (hAlign : ∀ x y a b, a +ᵥ x = b +ᵥ y →
      ∀ᶠ n in atTop, cropDifference (D.chart n x) (D.chart n y) = proj (cropDifference a b))
    (x : X) (y : Fin 26 → X) (hy : ∀ j, ActionRel (d := 2) x (y j)) :
    ∃ i j, i ≠ j ∧ EventualEq (fun n => D.state n (y i)) (fun n => D.state n (y j)) := by
  classical
  choose a b hab using hy
  have hAl (j : Fin 26) := eventually_atTop.mp (hAlign x (y j) (a j) (b j) (hab j))
  choose L hL using hAl
  let bound (j : Fin 26) :=
    max (L j) (max (Finset.univ.sup (b j))
      (rectDist 0 (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j)))))
  let N := Finset.univ.sup bound
  have hN (j : Fin 26) : max (L j) (max (Finset.univ.sup (b j))
      (rectDist 0 (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j))))) ≤ N :=
    Finset.le_sup (f := bound) (Finset.mem_univ j)
  have hLN (j : Fin 26) : L j ≤ N := (le_max_left _ _).trans (hN j)
  have hBN (j : Fin 26) (i : Fin 2) : b j i ≤ N :=
    (Finset.le_sup (f := b j) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hN j)))
  have hDN (j : Fin 26) :
      rectDist 0 (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j))) ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hN j))
  let C := D.translatedCenter N x 0
  let Cj (j : Fin 26) := D.translatedCenter N (y j) (cropDifference (a j) (b j))
  let W (j : Fin 26) := D.translatedMarker N (y j) (cropDifference (a j) (b j))
  have hDiff (j : Fin 26) : Cj j - C =
      (D.offset N (y j) - D.offset N x) +
        (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j))) :=
    D.centre_diff N (hL j _ ((hLN j).trans (Nat.le_succ N)))
  have hNear (j : Fin 26) : rectDist C (Cj j) ≤ D.radius N := by
    rw [← rectDist_sub_origin, hDiff]
    refine (rectDist_add_bound _ _).trans ?_
    rw [rectDist_sub_origin]
    have hx := D.offset_bound hA₀ hSize₀ hSize N x
    have hy' := D.offset_bound hA₀ hSize₀ hSize N (y j)
    have hd : rectDist (D.offset N x) (D.offset N (y j)) ≤ D.size N + D.size N := by
      exact (rectDist_triangle _ 0 _).trans
        (add_le_add (rectDist_symm 0 _ ▸ hx) hy')
    have hR := hRadius N
    have hD := hDN j
    omega
  have hMarked (j : Fin 26) :
      HasPlanarMarker D.subgroup (D.palette N) (D.radius N) (D.limit N) x C (W j) ∧
      D.state (N+1) (y j) = planarSite (W j) +ᵥ x := by
    have hDeep (i : Fin 2) : b j i + (D.limit N+1)*D.radius N ≤ D.cropStep N (y j) i :=
      (Nat.add_le_add_right (hBN j i) _).trans (hGrow N (y j) i)
    have hpair := D.transfer_chart N (hab j) hDeep
    have hMem : Cj j-C ∈ D.subgroup := by
      rw [hDiff]
      exact D.subgroup.add_mem
        (D.subgroup.sub_mem (D.offset_mem hA₀ _ _) (D.offset_mem hA₀ _ _)) (hProj _)
    exact ⟨(D.marker_change_center hMem).mpr hpair.1,hpair.2⟩
  have hWNear (j : Fin 26) : rectDist C (W j) ≤ 2 * D.radius N := by
    have h := (rectDist_triangle C (Cj j) (W j)).trans
      (add_le_add (hNear j) (D.translatedMarker_near N (y j) (cropDifference (a j) (b j))))
    omega
  obtain ⟨i,j,hij,hW⟩ := bench_pack_rect (D.radius N) C W hWNear
  have hSame : W i = W j := by
    by_contra hne
    have hfar := planarMarker_separation _ _ _ _ (hProper N) (hMarked i).1 (hMarked j).1 hne
    exact (not_lt_of_ge hW) hfar
  have hFirst : D.state (N+1) (y i) = D.state (N+1) (y j) :=
    (hMarked i).2.trans (hSame.symm ▸ (hMarked j).2.symm)
  have hSucc (n : ℕ) (hn : N ≤ n) : D.cropStep n (y i) = D.cropStep n (y j) := by
    have hi := D.cropStep_eq_of_aligned n (hL i _ ((hLN i).trans hn))
      (hL i _ ((hLN i).trans (hn.trans (Nat.le_succ _))))
    have hj := D.cropStep_eq_of_aligned n (hL j _ ((hLN j).trans hn))
      (hL j _ ((hLN j).trans (hn.trans (Nat.le_succ _))))
    exact hi.symm.trans hj
  refine ⟨i,j,hij,N+1,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => exact hFirst
  | succ n hn ih =>
    change D.state n (y i) = D.state n (y j) at ih
    change D.state (n+1) (y i) = D.state (n+1) (y j)
    rw [D.state_succ n (y i), D.state_succ n (y j)]
    simp only [marked, ih, hSucc n (by omega)]

end PlanarTrajectory

private theorem finite_range_of_collision {A B : Type*} (f : A → B)
    (h : ∀ a : Fin 26 → A, ∃ i j, i ≠ j ∧ f (a i) = f (a j)) : (range f).Finite := by
  classical
  by_contra hf
  letI : Infinite (range f) := Set.infinite_coe_iff.mpr hf
  let e : Fin 26 ↪ range f := Fin.valEmbedding.trans (Infinite.natEmbedding (range f))
  choose a ha using fun j : Fin 26 => (e j).property
  obtain ⟨i,j,hne,heq⟩ := h a
  exact hne (e.injective (Subtype.ext ((ha i).symm.trans (heq.trans (ha j)))))

private def radiusSize : ℕ → ℕ
  | 0 => 0
  | n+1 => radiusSize n + (n + 4 * radiusSize n + 1)

private def markerRadius (n : ℕ) : ℕ := n + 4 * radiusSize n + 1

/-- Finite colors on the saturated subgroup and eventual alignment in
the complementary quotient give hypersmoothness on one planar stratum. -/
theorem bench_hypersmooth_of_planar_alignment {X : Type*}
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
    Hypersmooth (ActionRel (d := 2) (X := X)) := by
  classical
  choose m c hCm hCp using fun n => hPalette (markerRadius n)
  let L (n : ℕ) := n + (m n+1)*markerRadius n
  obtain ⟨A,hA₀,hAm,hGrow,hAl⟩ := exists_alignedSchedule p hp L
  let D : PlanarTrajectory X := ⟨Λ,markerRadius,radiusSize,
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
    change n + 2 * radiusSize n ≤ n + 4 * radiusSize n + 1
    omega) hADeep hProper proj hProj
    (fun x y a b h => eventually_atTop.mpr (hAl x y _ (eventually_atTop.mp (hAlign x y a b h))))
  obtain ⟨code,hcode,hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (x : X) (n : ℕ) := code (D.state n x)
  have hg : Measurable g :=
    measurable_pi_lambda _ fun n => hcode.comp (D.state_measurable hT hCd hAm n)
  have hRefine (x y : X) (h : E1 (g x) (g y)) : ActionRel (d := 2) x y := by
    obtain ⟨n,hn⟩ := h
    exact ⟨D.pos n x,D.pos n y,hinj (hn n le_rfl)⟩
  apply bench_commonFuture_of_finite_orbit_refinement hT g hg hRefine
  intro x
  let F : Setoid X := ⟨fun a b => E1 (g a) (g b), bench_eventualEq_equivalence.comap g⟩
  let name (a : Quadrant 2) : Quotient F := Quotient.mk F (a +ᵥ x)
  have hFin := finite_range_of_collision name (fun s => by
    obtain ⟨i,j,hij,n,hn⟩ := hP x (fun j => s j +ᵥ x)
      (fun j => bench_actionRel_translate (s j) x)
    exact ⟨i,j,hij,Quotient.sound ⟨n,fun k hk => congrArg code (hn k hk)⟩⟩)
  let q (r : range name) : Quadrant 2 := r.property.choose
  letI : Fintype (range name) := hFin.fintype
  let S := Finset.univ.image q
  refine ⟨S,fun a => ?_⟩
  let r : range name := ⟨name a,mem_range_self a⟩
  have hb : q r ∈ S := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  exact ⟨q r,hb,Quotient.exact (r.property.choose_spec.symm)⟩

end HypersmoothCounterexamples.Comparisons
