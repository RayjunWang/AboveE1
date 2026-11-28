import ComparisonProof.ParametricTagLimit

set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

def TagRectangle.refines (Q P : TagRectangle) : Prop :=
  ∀ m, Set.range (Q.embed m) ⊆ Set.range (P.embed m)

theorem TagRectangle.refines_carrier {P Q : TagRectangle} (h : Q.refines P) : Q.carrier ⊆ P.carrier :=
  fun _ hq m => h m (hq m)

def ProductRamseyDecision (C : Set (Increasing × (ℕ → Cantor)))
    (s : Finset ℕ) (L : Set ℕ) (P : TagRectangle) : Prop :=
  ramseyNeighborhood s L ×ˢ P.carrier ⊆ C ∨ ramseyNeighborhood s L ×ˢ P.carrier ⊆ Cᶜ

theorem ProductRamseyDecision.mono {C : Set (Increasing × (ℕ → Cantor))} {s : Finset ℕ}
    {L M : Set ℕ} {P Q : TagRectangle} (h : ProductRamseyDecision C s L P)
    (hL : M ⊆ L) (hP : Q.refines P) : ProductRamseyDecision C s M Q := by
  have sub : ramseyNeighborhood s M ×ˢ Q.carrier ⊆ ramseyNeighborhood s L ×ˢ P.carrier :=
    Set.prod_mono (ramseyNeighborhood_mono s hL) (TagRectangle.refines_carrier hP)
  exact h.imp (fun he => sub.trans he) (fun he => sub.trans he)

def ParametricHomogeneity : Prop :=
  ∀ (C : Set (Increasing × (ℕ → Cantor))), MeasurableSet C →
  ∀ (s : Finset ℕ) (L : Set ℕ), L.Infinite → Above s L → ∀ P : TagRectangle,
    ∃ (M : Set ℕ) (Q : TagRectangle), M ⊆ L ∧ M.Infinite ∧ Q.refines P ∧ ProductRamseyDecision C s M Q

theorem finiteProductRamseyDecisions {n : ℕ} {C : Set (Increasing × (ℕ → Cantor))}
    (regular : ParametricHomogeneity) (hC : MeasurableSet C) (P : TagGrid n)
    (L : Set ℕ) (hL : L.Infinite) (tasks : Finset (Finset ℕ × TagGridAddress n))
    (hTasks : ∀ s ∈ tasks, Above s.1 L) :
    ∃ (M : Set ℕ) (Q : TagGrid n), M ⊆ L ∧ M.Infinite ∧ Q.coordinateRefines P ∧
      ∀ p ∈ tasks, ProductRamseyDecision C p.1 M (Q.box p.2) := by
  classical
  induction tasks using Finset.induction_on generalizing P L with
  | empty => exact ⟨L, P, subset_rfl, hL, fun _ _ => subset_rfl, by simp⟩
  | @insert p tasks hp ih =>
    obtain ⟨M, Q, hML, hM, hQP, hQ⟩ := ih P L hL (fun s hs => hTasks s (Finset.mem_insert_of_mem hs))
    obtain ⟨R, T, hRM, hR, hT, hResult⟩ := regular C hC p.1 M hM
      ((hTasks p (Finset.mem_insert_self _ _)).mono hML) (Q.box p.2)
    let S := Q.replace p.2 T hT
    have hSQ : S.coordinateRefines Q := Q.replace_refines p.2 T hT
    refine ⟨R, S, hRM.trans hML, hR, fun a m => (hSQ a m).trans (hQP a m), ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with e | he
    · subst a
      simpa only [S, Q.replace_box p.2 T hT] using hResult
    · exact (hQ a he).mono hRM (hSQ a.2)

end HypersmoothCounterexamples.Comparisons
