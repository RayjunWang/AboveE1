import ComparisonProof.SlidesTransportMacro

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def CorridorTransport {k D : ℕ} {A : Type*}
    (f : TesterSpace k → Quadrant D → A) (b K : ℕ → ℕ)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D) :
    Prop :=
  ∀ c : IntSite k, coefficientWithin (slideMatrix a a') N (K N) c →
    ∀ (j₀ : Fin k), c j₀ ≠ 0 → ∀ useSlide : Bool,
    ∀ x y : TesterSpace k, corridorPair I head b N j₀ useSlide x y →
    ∀ l ≥ N, ∃ p q : TesterSpace k, p ∈ slideBox I ∧ q ∈ slideBox I ∧ agreeBefore l p q ∧
      (let t := slideMatInt (slideMatrix a a') c
      ∀ v : IntSite D, (∀ m i, (2 * K N : ℤ) ≤ siteShiftBy v t (total ((slideSigns N l).take m)) i) →
        f x (quadrantOfIntSite v) = f p (quadrantOfIntSite (v+t)) ∧
        f y (quadrantOfIntSite v) = f q (quadrantOfIntSite (v+t)))

theorem corridorTransport_of_stabilization {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a') (hBounds : slideBounds b K) :
    CorridorTransport f b K I head N a a' := by
  classical
  intro c hC j₀ hj₀ useSlide x y hPair l hl
  let X (side : Bool) := canonicalCorridorTail hStab.1 hBounds N j₀ useSlide side
  let F := corridorTester (N := N) hStab.1 hStab.2.1
  have hCoeff (j : Fin k) {n : ℕ} (hn : N ≤ n) : -(K n : ℤ) ≤ c j ∧ c j ≤ K n := by
    have h₁ : (c j).natAbs ≤ coefficientNorm c :=
      Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h := h₁.trans (hC.1.trans (hBounds.1 hn))
    omega
  have hex (side : Bool) (j : Fin k) (n : {n : ℕ // N ≤ n}) :
      ∃ z : PaddedSlideWord (I n.val j) (n.val+1) (slideLength N),
        Walk (paddedMove (c j)) (slideSigns N l) (X side j n) z ∧
        (n.val < l → z = X false j n) := by
    let flag := decide (side = true ∧ j = j₀)
    have hFlag (h : flag = true) : c j ≠ 0 := by
      have hEq := (of_decide_eq_true h).2
      simpa [hEq] using hj₀
    obtain ⟨z,hWalk,hSame⟩ := corridorWord_walk hBounds n.property (I n.val j)
      (hStab.1.1 n.val j) useSlide flag (c j) (hCoeff j n.property) hFlag l hl
    exact ⟨z,hWalk,fun hn => by simpa [X,canonicalCorridorTail] using hSame hn⟩
  choose Z hWalk hSame using hex
  have hPath (side : Bool) : Walk (corridorMacro c) (slideSigns N l) (X side) (Z side) := by
    exact Walk.pi (fun j => Walk.pi (hWalk side j))
  have hag : agreeBefore l (F (Z false)) (F (Z true)) := by
    intro n hn j
    by_cases hN : N ≤ n
    · change shellWord (F (Z false) j) n = shellWord (F (Z true) j) n
      unfold F
      rw [corridorTester_tail_word hStab.1 hStab.2.1 (Z false) j n hN,
        corridorTester_tail_word hStab.1 hStab.2.1 (Z true) j n hN,
        hSame false j ⟨n,hN⟩ hn,hSame true j ⟨n,hN⟩ hn]
    · exact (corridorTester_head_word hStab.1 hStab.2.1 (Z false) n (by omega) j).trans
        (corridorTester_head_word hStab.1 hStab.2.1 (Z true) n (by omega) j).symm
  refine ⟨F (Z false),F (Z true),corridorTester_mem hStab.1 hStab.2.1 _,
    corridorTester_mem hStab.1 hStab.2.1 _,hag,?_⟩
  dsimp only
  intro v hv
  have hPairEq := canonicalCorridorTail_tester_pair hPair hStab.1 hBounds hStab.2.1
  have hEnd : siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (slideSigns N l)) =
      v + slideMatInt (slideMatrix a a') c := by
    funext i
    simp [siteShiftBy,total_slideSigns]
  have hx := corridorMacro_walk_transport hStab hBounds c hC (hPath false) v hv
  have hy := corridorMacro_walk_transport hStab hBounds c hC (hPath true) v hv
  rw [hEnd] at hx hy
  constructor
  · simpa [X,F,hPairEq.1] using hx
  · simpa [X,F,hPairEq.2] using hy

theorem positiveCorridorTransport_of_corridorTransport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A}
    {b K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (h : CorridorTransport f b K I head N a a') :
    PositiveCorridorTransport f b K I head N a a' := by
  intro c hC ht j hj x y hPair v hv l hl
  let t := slideMatInt (slideMatrix a a') c
  let w : IntSite D := fun i => v i
  obtain ⟨p,q,hp,hq,hag,hTrans⟩ := h c hC j hj false x y hPair l hl
  have hDeep (m : ℕ) (i : Fin D) :
      (2 * K N : ℤ) ≤ siteShiftBy w t (total ((slideSigns N l).take m)) i := by
    have hvi : (2 * K N : ℤ) ≤ v i := by exact_mod_cast hv i
    have hNon := mul_nonneg (prefix_slideSigns hl m).1 (ht i)
    exact hvi.trans (le_add_of_nonneg_right hNon)
  have h₁ : quadrantOfIntSite w = v := by funext i; simp [quadrantOfIntSite,w]
  have h₂ : quadrantOfIntSite (w+t) = fun i => v i+(t i).toNat := by
    funext i
    change ((v i : ℤ)+t i).toNat = v i+(t i).toNat
    have hn : 0 ≤ t i := ht i
    omega
  have hh := hTrans w hDeep
  rw [h₁,h₂] at hh
  exact ⟨p,q,hp,hq,hag,hh⟩

theorem stabilized_displacements_rank_proof (k D : ℕ) (hk : 1 ≤ k)
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (_hf : Measurable f)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (_hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧ k ≤ D - 1 := by
  exact stabilized_displacements_rank_of_positive_transport hk f hReduces code hInjective b Q K
    hBounds hChoices I head N a a' hStabilized
    (positiveCorridorTransport_of_corridorTransport (corridorTransport_of_stabilization hStabilized hBounds))

end HypersmoothCounterexamples.Comparisons
