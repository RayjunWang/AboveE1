import ComparisonProof.SlidesCropMeasurable

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

structure SlideReading {k D : ℕ} {A : Type*} (hk : 0 < k)
    (f : TesterSpace k → Quadrant D → A) (code : A → Cantor) (b Q : ℕ → ℕ)
    (I : SlideAlphabets k) where
  ordered : orderedSlideAlphabets I b
  bitContinuous : ∀ v : Quadrant D, ∀ p : ℕ,
    ContinuousOn (fun x => code (f x v) p) (slideBox I)
  finitePatterns : Finite A → ∀ (l : ℕ) (x y : TesterSpace k), x ∈ slideBox I → y ∈ slideBox I →
    agreeBefore l x y → ∀ v : Quadrant D, (∀ i, v i ≤ Q l) → f x v = f y v
  N : ℕ
  positive : 1 ≤ N
  selectedCrops : ∀ j : Fin k, PackedSlideBox I (some j) → Quadrant D × Quadrant D
  cropsWitness : ∀ (j : Fin k) (w : PackedSlideBox I (some j)),
    forward (selectedCrops j w).1
        (f (readPackedTester hk (some j) false (streamOfPackedBox hk ordered (some j) w))) =
      forward (selectedCrops j w).2
        (f (readPackedTester hk (some j) true (streamOfPackedBox hk ordered (some j) w)))
  cropsBound : ∀ (j : Fin k) (w : PackedSlideBox I (some j)) (i : Fin D),
    (selectedCrops j w).1 i ≤ N ∧ (selectedCrops j w).2 i ≤ N
  cropsUniform : ∀ (j : Fin k) (w u : PackedSlideBox I (some j)),
    (∀ n < N, w n = u n) → selectedCrops j w = selectedCrops j u

theorem exists_slideReading {k D : ℕ} {A : Type*} [MeasurableSpace A]
    (hk : 0 < k) (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hHom : ∀ x y, TesterRel k x y → ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hc : Measurable code) (hci : Function.Injective code)
    (b Q : ℕ → ℕ) :
    ∃ I : SlideAlphabets k, Nonempty (SlideReading hk f code b Q I) := by
  classical
  have select (j : Fin k) := borel_choose_cropWitness
    (fun s => f (readPackedTester hk (some j) false s))
    (fun s => f (readPackedTester hk (some j) true s))
    (hf.comp (measurable_readPackedTester hk (some j) false))
    (hf.comp (measurable_readPackedTester hk (some j) true))
    code hc hci (fun s => hHom _ _ (positiveSlide_testerRel (readPackedTester_slide hk j s)))
  choose enum chooseIx hIx hGood using select
  let J := (Quadrant D × ℕ) ⊕ Fin k
  let bit (v : Quadrant D) (p : ℕ) (s : Increasing) : ℕ :=
    (code (f (readPackedTester hk none false s) v) p).toNat
  let g : J → Increasing → ℕ := Sum.elim (fun (vp : Quadrant D × ℕ) => bit vp.1 vp.2) chooseIx
  have hg (j : J) : Measurable (g j) := by
    cases j with
    | inl vp =>
        exact measurable_of_countable Bool.toNat |>.comp
          ((measurable_pi_apply vp.2).comp
            (hc.comp ((measurable_pi_apply vp.1).comp
              (hf.comp (measurable_readPackedTester hk none false)))))
    | inr j => exact hIx j
  obtain ⟨M,hM,hCont⟩ := ramsey_read_nat_functions g hg
  letI : MeasurableSingletonClass A := ⟨fun x => by
    have he : ({x} : Set A) = code ⁻¹' ({code x} : Set Cantor) := by
      ext y
      simp [hci.eq_iff]
    rw [he]
    exact hc (measurableSet_singleton _)⟩
  obtain ⟨I,hI,hIM,hFin⟩ := stable_finite_output_patterns hk f hf b Q hM
  let toCone (m : Option (Fin k)) (w : PackedSlideBox I m) : RamseyCone M :=
    ⟨streamOfPackedBox hk hI m w,streamOfPackedBox_mem hk hI m w hIM⟩
  have hToCone (m : Option (Fin k)) : Continuous (toCone m) :=
    (continuous_streamOfPackedBox hk hI m).subtype_mk _
  have hBit (v : Quadrant D) (p : ℕ) :
      ContinuousOn (fun x => code (f x v) p) (slideBox I) := by
    rw [continuousOn_iff_continuous_restrict]
    have hc₀ := (hCont (.inl (v,p))).comp
      ((hToCone none).comp (continuous_unmarkedWords (I := I)))
    let decode : ℕ → Bool := fun n => decide (n = 1)
    have hd : Continuous decode := continuous_of_discreteTopology
    convert hd.comp hc₀ using 1
    funext x
    change code (f x.val v) p =
      decode (code (f (readPackedTester hk none false
        (streamOfPackedBox hk hI none (unmarkedWords x.property))) v) p).toNat
    rw [read_unmarkedWords]
    cases code (f x.val v) p <;> rfl
  letI instFiniteWord (j : Fin k) (n : ℕ) (i : Fin k) :
      Finite (IncreasingWord (I n i) (markedWidth (some j) n i)) :=
    increasingWord_finite _ _
  let wIx (j : Fin k) (w : PackedSlideBox I (some j)) :=
    chooseIx j (streamOfPackedBox hk hI (some j) w)
  have hwIx (j : Fin k) : Continuous (wIx j) :=
    (hCont (.inr j)).comp (hToCone (some j))
  have uniform_ix (j : Fin k) : ∃ l : ℕ, ∀ w u : PackedSlideBox I (some j),
      (∀ n < l, w n = u n) → wIx j w = wIx j u :=
    exists_uniform_prefix_of_continuous (hwIx j)
  choose depth hDepth using uniform_ix
  let eval (j : Fin k) (i : Fin D) (side : Bool) (q : ℕ) : ℕ :=
    if side then (enum j q).2 i else (enum j q).1 i
  have bound_ix (w : Fin k × Fin D × Bool) : ∃ B, ∀ x : PackedSlideBox I (some w.1),
      eval w.1 w.2.1 w.2.2 (wIx w.1 x) ≤ B :=
    bounded_continuous_nat_range
      ((continuous_of_discreteTopology : Continuous (eval w.1 w.2.1 w.2.2)).comp (hwIx w.1))
  choose size hSize using bound_ix
  let N := Finset.univ.sup depth + Finset.univ.sup size + 1
  have hDepthN (j : Fin k) : depth j ≤ N := by
    have := Finset.le_sup (f := depth) (Finset.mem_univ j)
    omega
  have hSizeN (j : Fin k) (i : Fin D) (side : Bool) (x : PackedSlideBox I (some j)) :
      eval j i side (wIx j x) ≤ N := by
    have h := hSize (j,i,side) x
    have hle := Finset.le_sup (f := size) (Finset.mem_univ (j,i,side))
    exact h.trans (hle.trans (by dsimp [N]; omega))
  let transport (j : Fin k) (x : PackedSlideBox I (some j)) := enum j (wIx j x)
  refine ⟨I,⟨{
    ordered := hI
    bitContinuous := hBit
    finitePatterns := hFin
    N := N
    positive := by dsimp [N]; omega
    selectedCrops := transport
    cropsWitness := fun j x => hGood j _
    cropsBound := fun j x i => ⟨hSizeN j i false x,hSizeN j i true x⟩
    cropsUniform := fun j x y h => congrArg (enum j) (hDepth j x y
      (fun n hn => h n (hn.trans_le (hDepthN j))))
  }⟩⟩

end HypersmoothCounterexamples.Comparisons

