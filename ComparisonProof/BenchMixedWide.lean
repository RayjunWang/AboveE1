import ComparisonProof.BenchInvariantCover
import ComparisonProof.BenchOneMap

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Filter

universe u

abbrev MixedArray (A : Type u) := Quadrant 2 → A

def mixedEast : Quadrant 2 := ![1, 0]
def mixedNorth : Quadrant 2 := ![0, 1]

def mixedDefect {A : Type u} (x : MixedArray A) (p : Quadrant 2) : Prop :=
  x (p + mixedEast) ≠ x (p + mixedNorth)

/-- Beyond any fixed depth, defects eventually lie outside every bounded diagonal band. -/
def MixedWide {A : Type u} (x : MixedArray A) : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ p : Quadrant 2, K ≤ p 0 → K ≤ p 1 →
    p 0 ≤ p 1 + M → p 1 ≤ p 0 + M → ¬ mixedDefect x p

def mixedSide {A : Type u} (i : Fin 2) (x : MixedArray A) (p : Quadrant 2) : Prop :=
  p i ≤ p i.rev ∧ mixedDefect x p

def MixedCofinalSide {A : Type u} (i : Fin 2) (x : MixedArray A) : Prop :=
  ∀ N : ℕ, ∃ p : Quadrant 2, N ≤ p i ∧ mixedSide i x p

theorem measurableSet_mixedDefect {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (p : Quadrant 2) : MeasurableSet {x : MixedArray A | mixedDefect x p} := by
  change MeasurableSet ({x : MixedArray A | x (p+mixedEast) = x (p+mixedNorth)}ᶜ)
  exact (measurableSet_eq_fun
    (measurable_pi_apply (p+mixedEast) : Measurable (fun x : MixedArray A => x (p+mixedEast)))
    (measurable_pi_apply (p+mixedNorth))).compl

theorem measurableSet_mixedWide {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : MixedArray A | MixedWide x} := by
  have h : {x : MixedArray A | MixedWide x} =
      ⋂ M : ℕ, ⋃ K : ℕ, ⋂ (p : Quadrant 2), ⋂ (_ : K ≤ p 0), ⋂ (_ : K ≤ p 1),
      ⋂ (_ : p 0 ≤ p 1 + M), ⋂ (_ : p 1 ≤ p 0 + M), {x | ¬ mixedDefect x p} := by
    ext x
    simp [MixedWide]
  rw [h]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_mixedDefect _).compl

theorem measurableSet_mixedSide {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (p : Quadrant 2) : MeasurableSet {x : MixedArray A | mixedSide i x p} := by
  by_cases h : p i ≤ p i.rev
  · simpa [mixedSide, h] using measurableSet_mixedDefect (A := A) p
  · simp [mixedSide, h]

theorem measurableSet_mixedCofinalSide {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) : MeasurableSet {x : MixedArray A | MixedCofinalSide i x} := by
  have h : {x : MixedArray A | MixedCofinalSide i x} =
      ⋂ N : ℕ, ⋃ p : Quadrant 2, ⋃ (_ : N ≤ p i), {x | mixedSide i x p} := by
    ext x
    simp [MixedCofinalSide]
  rw [h]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_mixedSide i _

theorem mixedDefect_transport {A : Type u} {x y : MixedArray A} {a b : Quadrant 2}
    (h : forward a x = forward b y) (t : Quadrant 2) :
    mixedDefect x (a+t) ↔ mixedDefect y (b+t) := by
  unfold mixedDefect
  have he := congrFun h (t+mixedEast)
  have hn := congrFun h (t+mixedNorth)
  change x ((t+mixedEast)+a) = y ((t+mixedEast)+b) at he
  change x ((t+mixedNorth)+a) = y ((t+mixedNorth)+b) at hn
  rw [show a+t+mixedEast = t+mixedEast+a by abel,
    show a+t+mixedNorth = t+mixedNorth+a by abel, he, hn,
    show b+t+mixedEast = t+mixedEast+b by abel,
    show b+t+mixedNorth = t+mixedNorth+b by abel]

theorem mixedCoord_cases (i j : Fin 2) : j = i ∨ j = i.rev := by
  fin_cases i <;> fin_cases j <;> decide

theorem mixedSide_min {A : Type u} {x : MixedArray A} {p : Quadrant 2} {i : Fin 2}
    (h : mixedSide i x p) (j : Fin 2) : p i ≤ p j := by
  rcases mixedCoord_cases i j with rfl|rfl
  · rfl
  · exact h.1

theorem mixedCoord_le_sum (p : Quadrant 2) (i : Fin 2) : p i ≤ p 0 + p 1 := by
  rcases mixedCoord_cases 0 i with h|h
  · rw [h]
    omega
  · have hi : i = 1 := h
    rw [hi]
    omega

private theorem quad_le_coord (p q : Quadrant 2) (h₀ : p 0 ≤ q 0) (h₁ : p 1 ≤ q 1) :
    p ≤ q := by
  intro i
  fin_cases i <;> assumption

theorem mixedWide_invariant {A : Type u} {x y : MixedArray A} (h : CommonFuture x y) :
    MixedWide x ↔ MixedWide y := by
  obtain ⟨a,b,hab⟩ := h
  have preserve {x y : MixedArray A} (a b : Quadrant 2) (h : forward a x = forward b y)
      (hx : MixedWide x) : MixedWide y := by
    intro M
    let L := a 0 + a 1 + b 0 + b 1
    obtain ⟨K,hK⟩ := hx (M+L)
    refine ⟨K+L,fun p hp₀ hp₁ hband₀ hband₁ hDy => ?_⟩
    let t := p-b
    have hb : b ≤ p := quad_le_coord b p (by dsimp [L] at hp₀; omega) (by dsimp [L] at hp₁; omega)
    have hpt : b+t = p := by
      funext i
      change b i + (p i - b i) = p i
      exact Nat.add_sub_of_le (hb i)
    have h := (mixedDefect_transport h t).mpr (hpt ▸ hDy)
    apply hK (a+t) _ _ _ _ h
    all_goals
      first | change K ≤ a 0 + (p 0 - b 0) | change K ≤ a 1 + (p 1 - b 1) |
        change a 0 + (p 0 - b 0) ≤ a 1 + (p 1 - b 1) + (M+L) |
        change a 1 + (p 1 - b 1) ≤ a 0 + (p 0 - b 0) + (M+L)
      dsimp [L] at *
      omega
  exact ⟨preserve a b hab, preserve b a hab.symm⟩

theorem mixedSide_transport_eventually {A : Type u} {x y : MixedArray A} {a b : Quadrant 2}
    (h : forward a x = forward b y) (hx : MixedWide x) (i : Fin 2) :
    ∃ K : ℕ, ∀ t : Quadrant 2, (∀ j, K ≤ t j) →
      (mixedSide i x (a+t) ↔ mixedSide i y (b+t)) := by
  let L := a 0 + a 1 + b 0 + b 1
  obtain ⟨K,hK⟩ := hx L
  refine ⟨K,fun t ht => ?_⟩
  have hdef := mixedDefect_transport h t
  have h₀ : K ≤ (a+t) 0 := by have := ht 0; change K ≤ a 0+t 0; omega
  have h₁ : K ≤ (a+t) 1 := by have := ht 1; change K ≤ a 1+t 1; omega
  have hdir : mixedDefect x (a+t) → ((a+t) i ≤ (a+t) i.rev ↔ (b+t) i ≤ (b+t) i.rev) := by
    intro hd
    have hb := not_and_or.mp (fun he : (a+t) 0 ≤ (a+t) 1 + L ∧ (a+t) 1 ≤ (a+t) 0 + L =>
      hK (a+t) h₀ h₁ he.1 he.2 hd)
    change (¬ (a 0+t 0 ≤ a 1+t 1+L)) ∨ (¬ (a 1+t 1 ≤ a 0+t 0+L)) at hb
    dsimp [L] at hb
    fin_cases i
    · change (a 0+t 0 ≤ a 1+t 1 ↔ b 0+t 0 ≤ b 1+t 1)
      omega
    · change (a 1+t 1 ≤ a 0+t 0 ↔ b 1+t 1 ≤ b 0+t 0)
      omega
  exact ⟨fun hp => ⟨(hdir hp.2).mp hp.1, hdef.mp hp.2⟩,
    fun hp => ⟨(hdir (hdef.mpr hp.2)).mpr hp.1, hdef.mpr hp.2⟩⟩

theorem mixedCofinalSide_invariant {A : Type u} {x y : MixedArray A} (h : CommonFuture x y)
    (hx : MixedWide x) (i : Fin 2) :
    MixedCofinalSide i x ↔ MixedCofinalSide i y := by
  obtain ⟨a,b,hab⟩ := h
  have preserve {x y : MixedArray A} (a b : Quadrant 2) (h : forward a x = forward b y)
      (hw : MixedWide x) (hc : MixedCofinalSide i x) : MixedCofinalSide i y := by
    intro N
    obtain ⟨K,hK⟩ := mixedSide_transport_eventually h hw i
    obtain ⟨p,hp,hps⟩ := hc (K+N+a 0+a 1)
    have hbig (j : Fin 2) : K+N+a j ≤ p j := by
      have hj := hp.trans (mixedSide_min hps j)
      have hra := mixedCoord_le_sum a j
      omega
    have ha : a ≤ p := fun j => (Nat.le_add_left _ _).trans (hbig j)
    let t := p-a
    have hpt : a+t = p := by
      funext j
      change a j + (p j - a j) = p j
      exact Nat.add_sub_of_le (ha j)
    have ht (j : Fin 2) : K+N ≤ t j := by
      change K+N ≤ p j-a j
      have := hbig j
      omega
    refine ⟨b+t,?_,(hK t (fun j => (Nat.le_add_right _ _).trans (ht j))).mp (hpt ▸ hps)⟩
    have hi := ht i
    change N ≤ b i+t i
    omega
  exact ⟨preserve a b hab hx, preserve b a hab.symm
    ((mixedWide_invariant ⟨a,b,hab⟩).mp hx)⟩

theorem exists_mixedCofinalSide_of_free {A : Type u} (x : MixedArray A)
    (hx : HasFreeTranslates x) : ∃ i, MixedCofinalSide i x := by
  by_contra he
  push Not at he
  have hx₀ := he 0
  have hx₁ := he 1
  unfold MixedCofinalSide at hx₀ hx₁
  push Not at hx₀ hx₁
  obtain ⟨N,hN⟩ := hx₀
  obtain ⟨M,hM⟩ := hx₁
  let s : Quadrant 2 := fun _ => max N M
  have hs (p : Quadrant 2) : ¬ mixedDefect x (s+p) := by
    intro hd
    by_cases h : (s+p) 0 ≤ (s+p) 1
    · exact hN _ ((le_max_left N M).trans (Nat.le_add_right _ _)) ⟨h,hd⟩
    · exact hM _ ((le_max_right N M).trans (Nat.le_add_right _ _)) ⟨by
        change (s+p) 1 ≤ (s+p) 0
        omega,hd⟩
  have heq : forward (s+mixedEast) x = forward (s+mixedNorth) x := by
    funext p
    change x (p+(s+mixedEast)) = x (p+(s+mixedNorth))
    have hh := not_ne_iff.mp (hs p)
    unfold mixedDefect at hh
    simpa [add_comm, add_left_comm] using hh
  have hcis := congrFun (hx heq) (0 : Fin 2)
  change (max N M)+1 = (max N M)+0 at hcis
  omega

end HypersmoothCounterexamples.Comparisons
