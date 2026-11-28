import ComparisonProof.BenchPowerReading
import ComparisonProof.SlidesTransport
import ComparisonProof.SlidesBudgets
import ComparisonProof.SlidesShellPaths

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem singleSlide_crops {x y : TesterSpace 1} (h : positiveSlide 1 0 x y) :
    increasingShift (1, 1) (x 0) = increasingShift (2, 0) (y 0) := by
  apply planarLabel_injective
  funext v
  rw [planarLabel_increasingShift, planarLabel_increasingShift]
  let n := v.1 + v.2 + 2
  let q : Fin n := ⟨v.2, by dsimp [n]; omega⟩
  have e := h.2.2 n (by dsimp [n]; omega) q
  change planarLabel (x 0) (n - (v.2 + 1), v.2 + 1) =
    planarLabel (y 0) (n - v.2, v.2) at e
  rw [show n - (v.2 + 1) = v.1 + 1 by dsimp [n]; omega,
    show n - v.2 = v.1 + 2 by dsimp [n]; omega] at e
  simpa only [Prod.mk_add_mk, add_zero] using e

theorem singleTesterRelation_of_increasing {I : SlideAlphabets 1} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {x y : TesterSpace 1}
    (hx : x ∈ slideBox I) (hy : y ∈ slideBox I)
    (h : IncreasingRelation (x 0) (y 0)) : TesterRel 1 x y := by
  obtain ⟨a, b, h⟩ := h
  let ea : Quadrant 2 := Fin.cons a.1 (fun _ => a.2)
  let eb : Quadrant 2 := Fin.cons b.1 (fun _ => b.2)
  have gr (t : ℕ × ℕ) : slideGrade (Fin.cons t.1 (fun _ : Fin 1 => t.2)) = t.1 + t.2 := by
    simp [slideGrade, Fin.sum_univ_succ]
  have origins : planarLabel (x 0) a = planarLabel (y 0) b := by simpa only [zero_add] using h 0
  have ma : planarLabel (x 0) a ∈ I (a.1 + a.2) 0 := by
    rw [← shellWord_eq_at (x := x 0) a.1 a.2]
    exact hx _ _ _
  have mb : planarLabel (y 0) b ∈ I (b.1 + b.2) 0 := by
    rw [← shellWord_eq_at (x := y 0) b.1 b.2]
    exact hy _ _ _
  refine ⟨ea, eb, ?_, ?_⟩
  · rw [gr, gr]
    rcases lt_trichotomy (a.1 + a.2) (b.1 + b.2) with hl | he | hl
    · exact (lt_irrefl _ (origins ▸ hI.2 _ _ 0 0 (Or.inl hl) _ ma _ mb)).elim
    · exact he
    · exact (lt_irrefl _ (origins.symm ▸ hI.2 _ _ 0 0 (Or.inl hl) _ mb _ ma)).elim
  · funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have ha : slideCoordinate (0 : Fin 1) ea = a := by simp [slideCoordinate, ea, gr]
    have hb : slideCoordinate (0 : Fin 1) eb = b := by simp [slideCoordinate, eb, gr]
    change increasingShift (slideCoordinate (0 : Fin 1) ea) (x 0) =
      increasingShift (slideCoordinate (0 : Fin 1) eb) (y 0)
    rw [ha, hb]
    apply planarLabel_injective
    funext v
    simpa only [planarLabel_increasingShift] using h v

theorem increasing_not_borelReducible_E1Power :
    ¬ BorelReducible IncreasingRelation (PowerRel (ι := ℕ) E1) := by
  classical
  rintro ⟨f, hf, hRed⟩
  obtain ⟨M, cut, hM, cutSpec, cutContinuous, bitContinuous⟩ :=
    read_E1Power_cuts f hf (fun x y => (hRed x y).mp)
  obtain ⟨b, K, hb, hr, _⟩ := exists_nonnegativeSlideChoices 1 1
  obtain ⟨I, hI, subM, _⟩ := selectSlideAlphabets (k := 1) hM b (fun _ _ _ => True)
    (fun _ s => ⟨s.pool, Set.Subset.rfl, s.infinite_pool, True.intro⟩)
  let head := assembleWords hI (chosenHeadWords hI hr)
  have headMem : head ∈ slideBox I := assembleWords_mem _ _
  obtain ⟨x, y, hPair⟩ := exists_corridorPair hI hb headMem 1 0 false
  have notRel : ¬ IncreasingRelation (x 0) (y 0) := fun he =>
    corridorPair_not_testerRel hPair (singleTesterRelation_of_increasing hI hPair.1 hPair.2.1 he)
  have cone (w : slideBox I) : w.val 0 ∈ RamseyCone M := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨v, rfl⟩ := siteIndex_surjective n
    apply subM (v.1 + v.2) 0
    change planarLabel (w.val 0) (v.1,v.2) ∈ I (v.1 + v.2) 0
    rw [← shellWord_eq_at (x := w.val 0) v.1 v.2]
    exact w.property _ _ _
  let toCone (w : slideBox I) : RamseyCone M := ⟨w.val 0, cone w⟩
  have coneContinuous : Continuous toCone :=
    ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).subtype_mk _
  letI : CompactSpace (slideBox I) := isCompact_iff_compactSpace.mp (isCompact_slideBox hI)
  have bound (a : ℕ × ℕ) (i : ℕ) : ∃ B, ∀ w ∈ slideBox I, cut a i (w 0) ≤ B := by
    have hc := (cutContinuous a i).comp coneContinuous
    obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
    exact ⟨B, fun w hw => hB ⟨⟨w, hw⟩, rfl⟩⟩
  apply notRel ((hRed _ _).mpr ?_)
  intro i
  obtain ⟨B₁, h₁⟩ := bound (1, 1) i
  obtain ⟨B₂, h₂⟩ := bound (2, 0) i
  refine ⟨max B₁ B₂, fun j hj => funext fun k => ?_⟩
  let bit (w : TesterSpace 1) := f (w 0) i j k
  have bitCont : ContinuousOn bit (slideBox I) := continuousOn_iff_continuous_restrict.mpr
    ((bitContinuous i j k).comp coneContinuous)
  obtain ⟨l, hl⟩ := slideBox_uniform_prefix hI bitCont
  let out (w : TesterSpace 1) (_ : Quadrant 1) : ℕ := if bit w then 1 else 0
  let shifts : Fin 1 → Quadrant 1 := 0
  have stab : SlideStabilization out (fun _ _ => false) b (fun _ => 0) I head 1 shifts shifts := by
    refine ⟨hI, headMem, le_rfl, fun _ _ => continuousOn_const, ?_, fun _ _ => by simp [shifts], ?_⟩
    · intro hfinite
      letI : Finite ℕ := hfinite
      exact (not_finite ℕ).elim
    · intro c u w _ he
      have hc : c = 0 := Subsingleton.elim _ _
      subst c
      have shift := singleSlide_crops he.2.2.1
      have e₁ := cutSpec (1,1) i (u 0) j ((h₁ u he.1).trans ((le_max_left _ _).trans hj))
      have e₂ := cutSpec (2,0) i (w 0) j ((h₂ w he.2.1).trans ((le_max_right _ _).trans hj))
      have e := e₁.trans ((congrArg (fun z => f z i j) shift).trans e₂.symm)
      funext q
      change (if f (u 0) i j k then 1 else 0) = (if f (w 0) i j k then 1 else 0)
      rw [congrFun e k]
  let c : IntSite 1 := fun _ => 1
  have hK := (hb.2.2.1 1 le_rfl)
  have cz : slideMatInt (slideMatrix shifts shifts) c = 0 := by
    funext m
    simp [slideMatInt, slideMatrix]
  have fit : coefficientWithin (slideMatrix shifts shifts) 1 (K 1) c := by
    simp [coefficientWithin, coefficientNorm, c, cz, hK.1, hK.2]
  obtain ⟨u, w, hu, hw, agree, transport⟩ := corridorTransport_of_stabilization stab hb c fit
    0 (by decide) false x y hPair (max 1 l) (le_max_left _ _)
  let v : IntSite 1 := fun _ => 2 * K 1
  have he := transport v (fun m t => by simp [siteShiftBy, cz, v])
  have mid := hl u w hu hw (agreeBefore_of_le agree (le_max_right _ _))
  change bit x = bit y
  have e₁ : (if bit x then (1 : ℕ) else 0) = (if bit u then 1 else 0) := he.1
  have e₂ : (if bit y then (1 : ℕ) else 0) = (if bit w then 1 else 0) := he.2
  rw [mid] at e₁
  have equal := e₁.trans e₂.symm
  cases b₁ : bit x <;> cases b₂ : bit y <;> simp_all

end HypersmoothCounterexamples.Comparisons
