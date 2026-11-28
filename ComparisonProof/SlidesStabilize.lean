import ComparisonProof.SlidesShellPaths

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev SignedShellPath {k N : ℕ} {I : SlideAlphabets k} (j : Fin k)
    (p : ℕ → WholeWordProduct I) :=
  ∀ (m : ℕ) (hm : m < slideLength N) (n : ℕ),
    oriented (shellSlide j) (slideSigns 0 N)[m] (p m n) (p (m+1) n)

def directedShellStep {k N : ℕ} {I : SlideAlphabets k} {j : Fin k}
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (hm : m < slideLength N) :
    PackedSlideBox I (some j) :=
  fun n => joinShell j (w := (if (slideSigns 0 N)[m] then p m else p (m+1)) n)
    (u := (if (slideSigns 0 N)[m] then p (m+1) else p m) n) (by
      have he := h m hm n
      cases hx : (slideSigns 0 N)[m] <;> simpa [oriented,hx] using he)

def shellStepCrops {k D : ℕ} {A : Type*} {hk : 0 < k}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor} {b Q : ℕ → ℕ}
    {I : SlideAlphabets k} (reading : SlideReading hk f code b Q I) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := reading.N) j p)
    (m : ℕ) : Quadrant D × Quadrant D :=
  if hm : m < slideLength reading.N then
    let crops := reading.selectedCrops j (directedShellStep p h m hm)
    if (slideSigns 0 reading.N)[m] then crops else crops.swap
  else (0,0)

theorem shellStepCrops_spec {k D : ℕ} {A : Type*} {hk : 0 < k}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor} {b Q : ℕ → ℕ}
    {I : SlideAlphabets k} (reading : SlideReading hk f code b Q I) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := reading.N) j p)
    (m : ℕ) (hm : m < slideLength reading.N) :
    forward (shellStepCrops reading j p h m).1 (f (assembleWords reading.ordered (p m))) =
      forward (shellStepCrops reading j p h m).2 (f (assembleWords reading.ordered (p (m+1)))) := by
  let a := (if (slideSigns 0 reading.N)[m] then p m else p (m+1))
  let z := (if (slideSigns 0 reading.N)[m] then p (m+1) else p m)
  have hh (n : ℕ) : shellSlide j (a n) (z n) := by
    dsimp [a,z]
    have ev := h m hm n
    cases hs : (slideSigns 0 reading.N)[m] <;> simpa [hs,oriented] using ev
  have he := reading.cropsWitness j (directedShellStep p h m hm)
  have hRead (side : Bool) : readPackedTester hk (some j) side
      (streamOfPackedBox hk reading.ordered (some j) (directedShellStep p h m hm)) =
      assembleWords reading.ordered (if side then z else a) :=
    read_joinedShells hk reading.ordered j hh side
  rw [hRead false,hRead true] at he
  simp only [Bool.false_eq_true,if_false,if_true,a,z] at he
  unfold shellStepCrops
  simp only [dif_pos hm]
  cases hs : (slideSigns 0 reading.N)[m]
  · simpa [hs] using he.symm
  · simpa [hs] using he

theorem shellStepCrops_bound {k D : ℕ} {A : Type*} {hk : 0 < k}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor} {b Q : ℕ → ℕ}
    {I : SlideAlphabets k} (reading : SlideReading hk f code b Q I) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := reading.N) j p)
    (m : ℕ) (i : Fin D) :
    (shellStepCrops reading j p h m).1 i ≤ reading.N ∧
      (shellStepCrops reading j p h m).2 i ≤ reading.N := by
  by_cases hm : m < slideLength reading.N
  · have hBound := reading.cropsBound j (directedShellStep p h m hm) i
    cases hs : (slideSigns 0 reading.N)[m]
    · simpa [shellStepCrops,hm,hs] using hBound.symm
    · simpa [shellStepCrops,hm,hs] using hBound
  · simp [shellStepCrops,hm]

theorem shellStepCrops_unchanged {k D : ℕ} {A : Type*} {hk : 0 < k}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor} {b Q : ℕ → ℕ}
    {I : SlideAlphabets k} (reading : SlideReading hk f code b Q I) (j : Fin k)
    {p q : ℕ → WholeWordProduct I} (hp : SignedShellPath (N := reading.N) j p)
    (hq : SignedShellPath (N := reading.N) j q)
    (he : ∀ m n, n < reading.N → p m n = q m n) (m : ℕ) :
    shellStepCrops reading j p hp m = shellStepCrops reading j q hq m := by
  unfold shellStepCrops
  by_cases hm : m < slideLength reading.N
  · simp only [dif_pos hm]
    have hSame := reading.cropsUniform j (directedShellStep p hp m hm)
      (directedShellStep q hq m hm) (fun n hn => by
        unfold directedShellStep
        apply joinShell_congr j
        · cases hs : (slideSigns 0 reading.N)[m] <;> simp [hs,he _ _ hn]
        · cases hs : (slideSigns 0 reading.N)[m] <;> simp [hs,he _ _ hn])
    rw [hSame]
  · simp [hm]

theorem forward_forward_concat {U A : Type*} [AddCommMonoid U]
    (a b : U) (x : U → A) : forward a (forward b x) = forward (a+b) x := by
  funext v
  unfold forward
  rw [add_assoc]

theorem forward_pair_concat {U A : Type*} [AddCommMonoid U]
    {x y z : U → A} {a a' b b' : U}
    (ha : forward a x = forward a' y) (hb : forward b y = forward b' z) :
    forward (a+b) x = forward (a'+b') z := by
  calc
    forward (a+b) x = forward b (forward a x) := by rw [forward_forward_concat, add_comm]
    _ = forward b (forward a' y) := congrArg (forward b) ha
    _ = forward a' (forward b y) := by simp [forward_forward_concat, add_comm]
    _ = forward a' (forward b' z) := congrArg (forward a') hb
    _ = forward (a'+b') z := forward_forward_concat _ _ _

theorem compose_shellPath_crops {k D : ℕ} {A : Type*} {hk : 0 < k}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor} {b Q : ℕ → ℕ}
    {I : SlideAlphabets k} (reading : SlideReading hk f code b Q I) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := reading.N) j p)
    (m : ℕ) (hm : m ≤ slideLength reading.N) :
    forward (∑ i ∈ Finset.range m,(shellStepCrops reading j p h i).1)
        (f (assembleWords reading.ordered (p 0))) =
      forward (∑ i ∈ Finset.range m,(shellStepCrops reading j p h i).2)
        (f (assembleWords reading.ordered (p m))) := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact forward_pair_concat (ih (Nat.le_of_succ_le hm))
        (shellStepCrops_spec reading j p h n (Nat.lt_of_succ_le hm))

theorem uniform_crops_of_slideReading {k D : ℕ} {A : Type*} {hk : 0 < k}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor} {b Q : ℕ → ℕ}
    {I : SlideAlphabets k} (reading : SlideReading hk f code b Q I)
    (hRanks : enoughRanksForClosedWalks b) (j : Fin k) :
    ∃ (a a' : Quadrant D),
      (∀ i, a i ≤ cropBound reading.N ∧ a' i ≤ cropBound reading.N) ∧
      ∀ x y : TesterSpace k,
        agreeBefore reading.N x (assembleWords reading.ordered (chosenHeadWords reading.ordered hRanks)) →
        paddedSlide I reading.N j x y → forward a (f x) = forward a' (f y) := by
  classical
  let w := chosenHeadWords reading.ordered hRanks
  have head_walk (n : {n : ℕ // n<reading.N}) := chosen_headPaths reading.ordered hRanks n j
  choose headPath h0 hEnd hStep using fun n => walk_sequence (head_walk n)
  have trajectories {x y : TesterSpace k}
      (hx : agreeBefore reading.N x (assembleWords reading.ordered w)) (hxy : paddedSlide I reading.N j x y) :=
    lift_paddedSlide_to_shellPath reading.ordered w j headPath h0 hEnd hStep hx reading.positive hxy
  by_cases ex : ∃ x y : TesterSpace k, agreeBefore reading.N x (assembleWords reading.ordered w) ∧
      paddedSlide I reading.N j x y
  · obtain ⟨x₀,y₀,hx₀,hxy₀⟩ := ex
    obtain ⟨p₀,hp₀,hp₁,hp,hcommon⟩ := trajectories hx₀ hxy₀
    let S := Finset.range (slideLength reading.N)
    let a := ∑ i ∈ S,(shellStepCrops reading j p₀ hp i).1
    let a' := ∑ i ∈ S,(shellStepCrops reading j p₀ hp i).2
    refine ⟨a,a',fun i => ?_,fun x y hx hxy => ?_⟩
    · constructor
      · have hb : a i ≤ (slideLength reading.N) * reading.N := by
          simp only [a,Finset.sum_apply]
          calc
            (∑ m ∈ S, (shellStepCrops reading j p₀ hp m).1 i) ≤ ∑ _ ∈ S, reading.N :=
              Finset.sum_le_sum fun m _ => (shellStepCrops_bound reading j p₀ hp m i).1
            _ = _ := by simp [S,Nat.mul_comm]
        exact hb.trans <| by
          unfold cropBound
          rw [Nat.mul_comm (slideLength _)]
          exact Nat.mul_le_mul_right _ (by omega)
      · have hb : a' i ≤ (slideLength reading.N) * reading.N := by
          simp only [a',Finset.sum_apply]
          calc
            (∑ m ∈ S, (shellStepCrops reading j p₀ hp m).2 i) ≤ ∑ _ ∈ S, reading.N :=
              Finset.sum_le_sum fun m _ => (shellStepCrops_bound reading j p₀ hp m i).2
            _ = _ := by simp [S,Nat.mul_comm]
        exact hb.trans <| by
          unfold cropBound
          rw [Nat.mul_comm (slideLength _)]
          exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨p,hpStart,hpEnd,hpSteps,hpHead⟩ := trajectories hx hxy
      have headEq (m n : ℕ) (hn : n<reading.N) : p m n = p₀ m n := by
        funext i
        apply Subtype.ext
        exact (hpHead m ⟨n,hn⟩ i).trans (hcommon m ⟨n,hn⟩ i).symm
      have hCrop (m : ℕ) := shellStepCrops_unchanged reading j hpSteps hp headEq m
      have all := compose_shellPath_crops reading j p hpSteps _ le_rfl
      simp only [hCrop,hpStart,hpEnd,assemble_wordsOfTester] at all
      exact all
  · refine ⟨0,0,fun _ => by simp,fun x y hx hxy => ?_⟩
    exact (ex ⟨x,y,hx,hxy⟩).elim

theorem stabilize_displacements_proof (k D : ℕ) (hk : 1 ≤ k)
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hHom : ∀ x y, TesterRel k x y → ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q : ℕ → ℕ) (hRanks : enoughRanksForClosedWalks b) :
    ∃ (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D),
      SlideStabilization f code b Q I head N a a' := by
  obtain ⟨I,⟨reading⟩⟩ := exists_slideReading hk f hf hHom code hCode hInjective b Q
  choose a a' hBound hStable using uniform_crops_of_slideReading reading hRanks
  refine ⟨I,assembleWords reading.ordered (chosenHeadWords reading.ordered hRanks),reading.N,a,a',?_⟩
  exact ⟨reading.ordered,assembleWords_mem _ _,reading.positive,reading.bitContinuous,
    reading.finitePatterns,hBound,hStable⟩

end HypersmoothCounterexamples.Comparisons

