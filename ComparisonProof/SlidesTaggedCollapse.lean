import ComparisonProof.SlidesTaggedTransport
import ComparisonProof.SlidesBoundary

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def taggedReferenceTail {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (τ : ℕ → Cantor) :
    TaggedCorridorTailProduct I N := fun j n =>
  tagPaddedWord τ (corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) false false)

def TaggedFiniteReading {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    (f : TaggedCorridorTailProduct I N → Quadrant D → A) (Q depth : ℕ → ℕ) : Prop :=
  ∀ l (X Y : TaggedCorridorTailProduct I N),
    (∀ j n, (X j n).1 = (Y j n).1) →
    (∀ j n q p, p < depth l → (X j n).2 q p = (Y j n).2 q p) →
    ∀ v : Quadrant D, (∀ h, v h ≤ Q l) → f X v = f Y v

def TailTagsAgree {k N : ℕ} (I : SlideAlphabets k) (b depth : ℕ → ℕ)
    (j₀ : Fin k) (τ δ : ℕ → Cantor) : Prop :=
  (∀ n ≥ N, ∀ j m, m ∈ I n j →
    (j ≠ j₀ ∨ alphabetRank (I n j) m ≠ b n+4*(n/2)) → τ m = δ m) ∧
  ∀ n ≥ N, ∀ j m, m ∈ I n j → ∀ p < depth n, τ m p = δ m p

theorem exists_boundaryCoefficients {k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N)
    {K : ℕ → ℕ} (hChoices : nonnegativeChoicesFit (k+1) k K)
    (hSigned : signedIdentityChoicesFit hk K)
    (T : SlideMatrix (k+1) k) (hT : ∀ i j, (T i j).natAbs ≤ cropBound N) :
    ∃ j : Fin k, ∀ i : Fin (k+1), ∃ c : IntSite k, c j ≠ 0 ∧
      coefficientWithin T N (K N) c ∧
      ((∀ h, 0 ≤ slideMatInt T c h) ∨ ∀ h, h ≠ i → 0 < slideMatInt T c h) := by
  classical
  by_cases hbad : badSlideMatrix T
  · obtain ⟨c,hc,hpos,hfit⟩ := hChoices N hN T hT hbad
    have hex : ∃ j, c j ≠ 0 := by
      by_contra! hn
      apply hc
      funext j
      exact hn j
    obtain ⟨j,hj⟩ := hex
    exact ⟨j,fun _ => ⟨c,hj,hfit,Or.inl hpos⟩⟩
  · have hGood : goodSlideMatrix T := by
      refine ⟨not_not.mp (fun h => hbad (Or.inl h)),?_⟩
      intro x hx hpos
      by_contra h
      exact hbad (Or.inr ⟨x,hx,h,hpos⟩)
    exact ⟨⟨0,hk⟩,fun i => by
      obtain ⟨c,hc,_hi,hh,hfit⟩ := hSigned N hN T hT hGood i
      exact ⟨c,hc,hfit,Or.inr hh⟩⟩

theorem taggedCorridor_agreeingEnd {k N l : ℕ} {I : SlideAlphabets k} {b K depth : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hDepth : Monotone depth) (hl : N ≤ l) (c : IntSite k)
    (hc : coefficientNorm c ≤ K N) (j₀ : Fin k) (hj₀ : c j₀ ≠ 0)
    (τ δ : ℕ → Cantor) (hAgree : TailTagsAgree (N := N) I b depth j₀ τ δ) :
    ∃ X Y : TaggedCorridorTailProduct I N,
      Walk (taggedCorridorMacro c) (slideSigns N l) (taggedReferenceTail hI hBounds δ) X ∧
      Walk (taggedCorridorMacro c) (slideSigns N l) (taggedReferenceTail hI hBounds τ) Y ∧
      (∀ j n, (X j n).1 = (Y j n).1) ∧
      (∀ j n q p, p < depth l → (X j n).2 q p = (Y j n).2 q p) := by
  classical
  have absCoeff (j : Fin k) (n : {n : ℕ // N ≤ n}) :
      -(K n.val:ℤ) ≤ c j ∧ c j ≤ K n.val := by
    have hj : (c j).natAbs ≤ coefficientNorm c := Finset.single_le_sum
      (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have := hj.trans (hc.trans (hBounds.1 n.property))
    omega
  choose W hW using fun (j : Fin k) (n : {n : ℕ // N ≤ n}) =>
    taggedCorridor_shell hBounds n.property (I n.val j) (hI.1 n.val j)
      (c j) (absCoeff j n) l hl
  let X : TaggedCorridorTailProduct I N := fun j n => tagPaddedWord δ (W j n)
  let Y : TaggedCorridorTailProduct I N := fun j n =>
    tagPaddedWord (if n.val<l then δ else τ) (W j n)
  refine ⟨X,Y,Walk.pi (fun j => Walk.pi fun n => ?_),
    Walk.pi (fun j => Walk.pi fun n => ?_),fun _ _ => rfl,?_⟩
  · have h := hW j n δ δ (by simp) (by simp)
    have he : (if n.val<l then δ else δ) = δ := by split <;> rfl
    simpa only [he] using h
  · exact hW j n τ δ
      (fun m hm hrank => hAgree.1 n.val n.property j m hm (Or.inr hrank))
      (fun h0 m hm => hAgree.1 n.val n.property j m hm
        (Or.inl (fun he => hj₀ (he ▸ h0))))
  · intro j n q p hp
    by_cases hn : n.val<l
    · simp [X,Y,hn]
    · simp only [X,Y,if_neg hn,tagPaddedWord,Function.comp_apply]
      exact (hAgree.2 n.val n.property j _ ((W j n).val.property.2 q) _
        (hp.trans_le (hDepth (Nat.le_of_not_gt hn)))).symm

theorem tagged_reference_collapse {k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N)
    {A : Type*} {I : SlideAlphabets k} {b K depth : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hChoices : nonnegativeChoicesFit (k+1) k K)
    (hSigned : signedIdentityChoicesFit hk K)
    {f : TaggedCorridorTailProduct I N → Quadrant (k+1) → A} {a a' : Fin k → Quadrant (k+1)}
    (hCrops : TaggedCropWitnesses f a a') (hRead : TaggedFiniteReading f (slideHeight K) depth)
    (hDepth : Monotone depth) :
    ∃ j₀ : Fin k, ∃ crop : Quadrant (k+1), ∀ τ δ : ℕ → Cantor,
      TailTagsAgree (N := N) I b depth j₀ τ δ →
        forward crop (f (taggedReferenceTail hI hBounds τ)) =
          forward crop (f (taggedReferenceTail hI hBounds δ)) := by
  classical
  let T := slideMatrix a a'
  obtain ⟨j₀,hSelection⟩ := exists_boundaryCoefficients hk hN hChoices hSigned T
    (slideMatrix_columns_bound hCrops.1)
  let Q := slideHeight K
  let threshold := 2*K N+Q N+1
  refine ⟨j₀,fun _ => threshold,fun τ δ hAgree => ?_⟩
  have hEq (v : Quadrant (k+1)) (hv : ∀ h, threshold ≤ v h) :
      f (taggedReferenceTail hI hBounds τ) v = f (taggedReferenceTail hI hBounds δ) v := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v
      ⟨(0 : Fin (k+1)),Finset.mem_univ _⟩
    have hvi : Q N < v i := by have := hv i; unfold threshold at this; omega
    obtain ⟨l,hl,hSmall,hLarge⟩ := boundary_shell_for_site hBounds.1 v i
      (fun h => hi h (Finset.mem_univ _)) hvi
    obtain ⟨c,hcj,hcFit,hSigns⟩ := hSelection i
    let t := slideMatInt T c
    let vZ : IntSite (k+1) := fun h => v h
    let w := quadrantOfIntSite (vZ+t)
    have hAll (h : Fin (k+1)) : 2*K N ≤ v h := by
      have := hv h
      unfold threshold at this
      omega
    have hZ : ∀ m h, (2*K N:ℤ) ≤ siteShiftBy vZ t (total ((slideSigns N l).take m)) h := by
      rcases hSigns with hPos | hOther
      · intro m h
        have ht : 0 ≤ t h := hPos h
        have hvZ : (2*K N:ℤ) ≤ v h := by exact_mod_cast hAll h
        exact hvZ.trans (le_add_of_nonneg_right (mul_nonneg (prefix_slideSigns hl.le m).1 ht))
      · exact boundaryCorridor_deep hl.le v i t hAll hLarge hcFit.2.1 hOther
    obtain ⟨X,Y,hX,hY,hWord,hTag⟩ := taggedCorridor_agreeingEnd
      hI hBounds hDepth hl.le c hcFit.1 j₀ hcj τ δ hAgree
    have hx := taggedCorridorMacro_walk_transport hCrops hN hBounds c hcFit hX vZ hZ
    have hy := taggedCorridorMacro_walk_transport hCrops hN hBounds c hcFit hY vZ hZ
    have hEnd : siteShiftBy vZ t (total (slideSigns N l)) = vZ+t := by
      funext h
      simp [siteShiftBy,total_slideSigns]
    have hId : quadrantOfIntSite vZ = v := by
      funext h
      simp [quadrantOfIntSite,vZ]
    rw [hId,hEnd] at hx hy
    have hBound (h : Fin (k+1)) : w h ≤ Q l := by
      change ((v h:ℤ)+t h).toNat ≤ Q l
      have hb : (t h).natAbs ≤ K N := hcFit.2.1 h
      have hs : v h + K N ≤ Q l := hSmall h
      omega
    exact hy.trans ((hRead l X Y hWord hTag w hBound).symm.trans hx.symm)
  funext v
  exact hEq _ (fun i => by change threshold ≤ v i+threshold; omega)

end HypersmoothCounterexamples.Comparisons
