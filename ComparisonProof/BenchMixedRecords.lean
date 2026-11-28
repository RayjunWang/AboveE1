import ComparisonProof.BenchMixedWide

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Filter

universe u

/-- The first point in a half-quadrant beyond its first coordinate,
minimizing the other coordinate and maximizing the first in a tie. -/
def MixedRecord {A : Type u} (i : Fin 2) (x : MixedArray A) (p : Quadrant 2) : Prop :=
  mixedSide i x p ∧ ∀ q : Quadrant 2, p i ≤ q i → mixedSide i x q →
    p i.rev ≤ q i.rev ∧ (p i.rev = q i.rev → q i ≤ p i)

theorem measurableSet_mixedRecord {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (p : Quadrant 2) : MeasurableSet {x : MixedArray A | MixedRecord i x p} := by
  have hE : {x : MixedArray A | MixedRecord i x p} =
      {x | mixedSide i x p} ∩ ⋂ (q : Quadrant 2) (_ : p i ≤ q i),
        {x | mixedSide i x q → p i.rev ≤ q i.rev ∧ (p i.rev = q i.rev → q i ≤ p i)} := by
    ext x
    simp [MixedRecord]
  rw [hE]
  apply (measurableSet_mixedSide i p).inter
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  by_cases h : p i.rev ≤ q i.rev ∧ (p i.rev = q i.rev → q i ≤ p i)
  · convert (MeasurableSet.univ : MeasurableSet (univ : Set (MixedArray A))) using 1
    ext x
    exact iff_true_intro (fun _ => h)
  · convert (measurableSet_mixedSide (A := A) i q).compl using 1
    ext x
    exact ⟨fun ht hs => h (ht hs), fun ht hs => False.elim (ht hs)⟩

theorem mixedRecord_exists {A : Type u} {i : Fin 2} {x : MixedArray A}
    (h : MixedCofinalSide i x) (N : ℕ) : ∃ p, N ≤ p i ∧ MixedRecord i x p := by
  classical
  have hex : ∃ j : ℕ, ∃ p : Quadrant 2, N ≤ p i ∧ p i.rev = j ∧ mixedSide i x p := by
    obtain ⟨p,hp,hs⟩ := h N
    exact ⟨p i.rev,p,hp,rfl,hs⟩
  let J := Nat.find hex
  let candidate (r : ℕ) : Prop := ∃ p : Quadrant 2, r = p i ∧ N ≤ p i ∧
      p i.rev = J ∧ mixedSide i x p
  have hj := Nat.find_spec hex
  obtain ⟨p,hp,hpJ,hs⟩ := hj
  have hbound (r : ℕ) (hr : candidate r) : r ≤ J := by
    obtain ⟨z,rfl,_,hz,hsz⟩ := hr
    rw [← hz]
    exact hsz.1
  let k := Nat.findGreatest candidate J
  have hk : candidate k :=
    Nat.findGreatest_spec (hbound (p i) ⟨p,rfl,hp,hpJ,hs⟩) ⟨p,rfl,hp,hpJ,hs⟩
  obtain ⟨z,hkz,hz,hzJ,hzs⟩ := hk
  refine ⟨z,hz,hzs,fun q hq hqs => ?_⟩
  have hJ : J ≤ q i.rev := Nat.find_min' hex ⟨q,hz.trans hq,rfl,hqs⟩
  refine ⟨by simpa only [hzJ] using hJ,fun he => ?_⟩
  have hc : candidate (q i) := ⟨q,rfl,hz.trans hq,he.symm.trans hzJ,hqs⟩
  have hmax : q i ≤ k := Nat.le_findGreatest (hbound _ hc) hc
  simpa only [hkz] using hmax

theorem mixedRecord_eq_of_eq {A : Type u} {i : Fin 2} {x : MixedArray A}
    {p q : Quadrant 2} (hp : MixedRecord i x p) (hq : MixedRecord i x q) (hi : p i = q i) : p = q := by
  have h₂ := le_antisymm (hp.2 q hi.le hq.1).1 (hq.2 p hi.ge hp.1).1
  funext j
  rcases mixedCoord_cases i j with rfl|rfl
  · exact hi
  · exact h₂

theorem mixedRecord_step_of_lt {A : Type u} {i : Fin 2} {x : MixedArray A}
    {p q : Quadrant 2} (hp : MixedRecord i x p) (hq : MixedRecord i x q) (hi : p i < q i) :
    p i.rev < q i.rev := by
  obtain ⟨hl,he⟩ := hp.2 q hi.le hq.1
  exact lt_of_le_of_ne hl (fun heq => (not_le_of_gt hi) (he heq))

private theorem natSite_add_sub {a p : Quadrant 2} (h : a ≤ p) : a+(p-a) = p := by
  funext j
  change a j + (p j - a j) = p j
  exact Nat.add_sub_of_le (h j)

theorem mixedRecord_transport_eventually {A : Type u} {x y : MixedArray A} {a b : Quadrant 2}
    (h : forward a x = forward b y) (hx : MixedWide x) (i : Fin 2) :
    ∃ L : ℕ, ∀ t : Quadrant 2, L ≤ t i →
      (MixedRecord i x (a+t) ↔ MixedRecord i y (b+t)) := by
  obtain ⟨K,hK⟩ := mixedSide_transport_eventually h hx i
  let L := K+a 0+a 1+b 0+b 1
  have haB (j : Fin 2) : K+a j ≤ L := by
    have hj := mixedCoord_le_sum a j
    dsimp [L]
    omega
  have hbB (j : Fin 2) : K+b j ≤ L := by
    have hj := mixedCoord_le_sum b j
    dsimp [L]
    omega
  have preserve {x y : MixedArray A} {a b : Quadrant 2}
      (haB : ∀ j, K+a j ≤ L) (hbB : ∀ j, K+b j ≤ L)
      (hSide : ∀ t : Quadrant 2, (∀ j, K ≤ t j) →
        (mixedSide i x (a+t) ↔ mixedSide i y (b+t)))
      (t : Quadrant 2) (ht : L ≤ t i) (hr : MixedRecord i x (a+t)) :
      MixedRecord i y (b+t) := by
    have htK (j : Fin 2) : K ≤ t j := by
      have hmin := mixedSide_min hr.1 j
      change a i+t i ≤ a j+t j at hmin
      have := haB j
      omega
    refine ⟨(hSide t htK).mp hr.1,fun q hq hqSide => ?_⟩
    have hcut (j : Fin 2) : K+b j ≤ q j := by
      have hmin := mixedSide_min hqSide j
      have hb := hbB j
      change b i+t i ≤ q i at hq
      omega
    let u := q-b
    have heq : b+u = q := natSite_add_sub (fun j => (Nat.le_add_left _ _).trans (hcut j))
    have huK (j : Fin 2) : K ≤ u j := by
      change K ≤ q j-b j
      have := hcut j
      omega
    have hs := (hSide u huK).mpr (heq ▸ hqSide)
    rw [← heq] at hq ⊢
    have ht' : t i ≤ u i := by
      change b i+t i ≤ b i+u i at hq
      omega
    have hre := hr.2 (a+u) (by change a i+t i ≤ a i+u i; omega) hs
    change (a i.rev+t i.rev ≤ a i.rev+u i.rev) ∧
      (a i.rev+t i.rev = a i.rev+u i.rev → a i+u i ≤ a i+t i) at hre
    change (b i.rev+t i.rev ≤ b i.rev+u i.rev) ∧
      (b i.rev+t i.rev = b i.rev+u i.rev → b i+u i ≤ b i+t i)
    obtain ⟨hre₁,hre₂⟩ := hre
    exact ⟨by omega, fun he => by have := hre₂ (by omega); omega⟩
  refine ⟨L, fun t ht => ⟨?_,?_⟩⟩
  · exact preserve haB hbB hK t ht
  · exact preserve hbB haB (fun r hr => (hK r hr).symm) t ht

end HypersmoothCounterexamples.Comparisons
