import ComparisonProof.SlidesBoundary
import ComparisonProof.SlidesStabilize
import ComparisonProof.Core

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem tester_not_borelReducible_finite {k : ℕ} (hk : 0 < k) (A : Type u)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A] :
    ¬ BorelReducible (TesterRel k) (ShiftRel (k+1) A) := by
  classical
  intro h
  obtain ⟨f,hf,hRed⟩ := h
  obtain ⟨e,he⟩ := exists_injective_nat A
  let code (a : A) : Cantor := fun n => decide (n=e a)
  have hCode : Measurable code := measurable_of_countable code
  have hCodeInj : Function.Injective code := by
    intro a a' hh
    apply he
    have heq := congrFun hh (e a)
    simpa [code] using heq
  obtain ⟨b,K,hBounds,hRanks,hChoices,hSigned⟩ := exists_signedIdentityChoices hk
  let Q := slideHeight K
  obtain ⟨I,head,N,a,a',hStab⟩ :=
    stabilize_displacements_proof k (k+1) hk A f hf (fun x y => (hRed x y).mp)
      code hCode hCodeInj b Q hRanks
  have hRank := stabilized_displacements_rank_proof k (k+1) hk A f hf hRed
    code hCode hCodeInj b Q K hBounds hChoices I head N a a' hStab
  let T := slideMatrix a a'
  have hg : goodSlideMatrix T := ⟨hRank.1,hRank.2.1⟩
  let j : Fin k := ⟨0,hk⟩
  obtain ⟨x,y,hPair⟩ := exists_corridorPair hStab.1 hBounds hStab.2.1 N j false
  have hNot := corridorPair_not_testerRel hPair
  let threshold := 2*K N + Q N + 1
  have hEq (v : Quadrant (k+1)) (hDeep : ∀ h, threshold ≤ v h) : f x v = f y v := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v
      ⟨(0 : Fin (k+1)),Finset.mem_univ _⟩
    have hvi : Q N < v i := by have := hDeep i; unfold threshold at this; omega
    obtain ⟨l,hl,hSmall,hLarge⟩ := boundary_shell_for_site hBounds.1 v i
      (fun h => hi h (Finset.mem_univ _)) hvi
    obtain ⟨c,hcj,_hci,hcOther,hcFit⟩ := hSigned N hStab.2.2.1 T
      (slideMatrix_columns_bound hStab.2.2.2.2.2.1) hg i
    let t := slideMatInt T c
    let vZ : IntSite (k+1) := fun h => v h
    let w := quadrantOfIntSite (vZ+t)
    have hAll (h : Fin (k+1)) : 2*K N ≤ v h := by
      have := hDeep h
      unfold threshold at this
      omega
    have hZ := boundaryCorridor_deep hl.le v i t hAll hLarge hcFit.2.1 hcOther
    obtain ⟨p,q,hp,hq,hagree,hTransport⟩ :=
      corridorTransport_of_stabilization hStab hBounds c hcFit j hcj false x y hPair l hl.le
    have hId : quadrantOfIntSite vZ = v := by
      funext h
      simp [quadrantOfIntSite,vZ]
    have hSym : f x v = f p w ∧ f y v = f q w := by
      have h := hTransport vZ hZ
      rwa [hId] at h
    have hBound (h : Fin (k+1)) : w h ≤ Q l := by
      change ((v h:ℤ)+t h).toNat ≤ Q l
      have hb : (t h).natAbs ≤ K N := hcFit.2.1 h
      have hs : v h + K N ≤ Q l := hSmall h
      omega
    rw [hSym.1,hSym.2]
    exact hStab.2.2.2.2.1 (inferInstance : Finite A) l p q hp hq hagree w hBound
  have hCommon : ShiftRel (k+1) A (f x) (f y) := by
    refine ⟨fun _ => threshold,fun _ => threshold,?_⟩
    funext v
    exact hEq _ (fun i => by change threshold ≤ v i + threshold; omega)
  exact hNot ((hRed x y).mpr hCommon)

theorem tester_not_borelReducible_small (k D : ℕ) (hk : 0 < k) (hSmall : D ≤ k)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (code : A → Cantor) (hCode : Measurable code) (hCodeInj : Function.Injective code) :
    ¬ BorelReducible (TesterRel k) (ShiftRel D A) := by
  rintro ⟨f,hf,hRed⟩
  obtain ⟨b,K,hBounds,hRanks,hChoices⟩ := exists_nonnegativeSlideChoices D k
  let Q : ℕ → ℕ := fun _ => 0
  obtain ⟨I,head,N,a,a',hStab⟩ :=
    stabilize_displacements_proof k D hk A f hf (fun x y => (hRed x y).mp)
      code hCode hCodeInj b Q hRanks
  have hRank := stabilized_displacements_rank_proof k D hk A f hf hRed
    code hCode hCodeInj b Q K hBounds hChoices I head N a a' hStab
  have hle := hRank.2.2
  omega

theorem shiftRel_nat_not_borelReducible_finite (d : ℕ) (A : Type u)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A] (hd : 2 ≤ d) :
    ¬ BorelReducible (ShiftRel d ℕ) (ShiftRel d A) := by
  intro h
  let k := d-1
  have hk : 0 < k := by unfold k; omega
  have hd' : k+1=d := by unfold k; omega
  have h' : BorelReducible (ShiftRel (k+1) ℕ) (ShiftRel (k+1) A) := by
    rw [hd']
    exact h
  exact tester_not_borelReducible_finite hk A ((tester_borelReduction k).trans h')

theorem finite_alphabet_separation_proof :
    (∀ (d : ℕ) (A : Type u) [MeasurableSpace A] [DiscreteMeasurableSpace A]
      [Finite A] [Nonempty A], 2 ≤ d → ¬ BorelReducible (ShiftRel d ℕ) (ShiftRel d A)) ∧
    (∀ d : ℕ, 2 ≤ d → BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ)) ∧
    (∀ d : ℕ, 1 ≤ d → ¬ BorelReducible (ShiftRel (d + 1) ℕ) (ShiftRel d Cantor)) := by
  refine ⟨?_,?_,?_⟩
  · intro d A _ _ _ _ hd
    exact shiftRel_nat_not_borelReducible_finite d A hd
  · intro d hd
    exact ⟨shiftRel_bool_to_nat d,shiftRel_nat_not_borelReducible_finite d Bool hd⟩
  · intro d hd h
    exact tester_not_borelReducible_small d d hd le_rfl Cantor id measurable_id
      Function.injective_id ((tester_borelReduction d).trans h)

end HypersmoothCounterexamples.Comparisons
