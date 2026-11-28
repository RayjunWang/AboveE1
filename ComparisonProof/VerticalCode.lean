import ComparisonProof.VerticalLevels
import ComparisonProof.InfiniteProduct
import ComparisonProof.FiniteTail
import ComparisonProof.PeriodsMarks

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def binaryVerticalTracks {d : ℕ} (word : ℕ → Bool) (x : Quadrant d → Bool)
    (u : Quadrant (d + 1)) : Bool × Bool := (x (frontSite u), word (lastSite u))

theorem binaryVerticalTracks_crops {d : ℕ} {word : ℕ → Bool} (hw : SeparatingWord word)
    {x y : Quadrant d → Bool} {a b : Quadrant (d + 1)}
    (h : forward a (binaryVerticalTracks word x) = forward b (binaryVerticalTracks word y)) :
    lastSite a = lastSite b ∧ forward (frontSite a) x = forward (frontSite b) y := by
  have lastSame : lastSite a = lastSite b := by
    by_contra hn
    obtain ⟨n, _, nh⟩ := hw _ _ 1 hn (by simp) 0
    have e := congrArg Prod.snd (congrFun h (joinSite 0 n))
    apply nh
    simpa [forward, binaryVerticalTracks, Nat.add_comm] using e
  refine ⟨lastSame, funext fun u => ?_⟩
  have e := congrArg Prod.fst (congrFun h (joinSite u 0))
  simpa only [forward, binaryVerticalTracks, frontSite_add, frontSite_joinSite] using e

theorem binaryVerticalTracks_strong {d : ℕ} (hd : 2 ≤ d) {word : ℕ → Bool}
    (hw : SeparatingWord word) {x : Quadrant d → Bool} (hx : HasStrongResidualDisagreements x) :
    HasStrongResidualDisagreements (binaryVerticalTracks word x) := by
  intro L hL h hh
  let a := positivePart h
  let b := positivePart (-h)
  by_cases last : h (Fin.last d) = 0
  · let v := frontNormal h
    have hne : v ≠ 0 := by
      intro hz
      apply hh
      funext i
      induction i using Fin.lastCases with
      | last => exact last
      | cast i => exact congrFun hz i
    obtain ⟨m, hm⟩ := tiltedLevel_lifts hd hx L hL v hne
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, lvl, diseq⟩ := hm N
    refine ⟨u, hu, lvl, ?_⟩
    change binaryVerticalTracks word x (u + a) ≠ binaryVerticalTracks word x (u + b)
    intro eq
    have he := congrArg Prod.fst eq
    exact diseq he
  · have hn : lastSite a ≠ lastSite b := by
      intro he
      have diff := congrFun (positivePart_sub_negativePart h) (Fin.last d)
      apply last
      change a (Fin.last d) = b (Fin.last d) at he
      change (a (Fin.last d) : ℤ) - (b (Fin.last d) : ℤ) = h (Fin.last d) at diff
      omega
    obtain ⟨p, hp, hp0⟩ := twoSidedNormal_positive_ray hL
    have hp' : 0 < lastSite p := hp (Fin.last d)
    refine ⟨0, fun N => ?_⟩
    obtain ⟨n, hn', hdifferent⟩ := hw (lastSite a) (lastSite b) (lastSite p) hn hp' N
    refine ⟨n • p, fun i => ?_, normalValue_rayZero L hp0 n, ?_⟩
    · simpa only [zero_add] using rayDepth hp hn' (0 : Quadrant (d + 1)) i
    · change binaryVerticalTracks word x (n • p + a) ≠ binaryVerticalTracks word x (n • p + b)
      intro eq
      have e := congrArg Prod.snd eq
      exact hdifferent (by simpa [binaryVerticalTracks, lastSite, add_comm] using e)

theorem strongBinary_hasInfiniteTail {d : ℕ} (hd : 2 ≤ d) (x : StrongResidualArray d) :
    (tailOrbitLimit x.val).Infinite := by
  intro hfin
  let i : Fin d := ⟨0, by omega⟩
  let v := axisSite i ((tailOrbitLimit x.val).ncard.factorial)
  let U := {z : Quadrant d → Bool | z 0 ≠ z v}
  have changeU : U =
      ({z : Quadrant d → Bool | z 0 = true} ∩ {z | z v = false}) ∪
      ({z : Quadrant d → Bool | z 0 = false} ∩ {z | z v = true}) := by
    ext z
    change (z 0 ≠ z v) ↔ _
    cases e₁ : z 0 <;> cases e₂ : z v <;> simp [e₁, e₂]
  have hU : IsClopen U := by
    rw [changeU]
    exact ((probeEq_isClopen (continuous_apply 0) true).inter
      (probeEq_isClopen (continuous_apply v) false)).union
      ((probeEq_isClopen (continuous_apply 0) false).inter
        (probeEq_isClopen (continuous_apply v) true))
  have empty : ¬ (tailOrbitLimit x.val ∩ U).Nonempty := by
    rintro ⟨z, hz, hbad⟩
    have eq := congrFun (forward_axis_factorial_fixes_tailOrbit x.val hfin i hz) 0
    exact hbad (by simpa [forward, v] using eq.symm)
  have missing := mt (tailOrbitLimit_hits_iff_cofinal x.val hU).mpr empty
  have free := strongResidual_free hd x.property
  apply missing
  have hn : natLattice v ≠ 0 := by
    intro he
    exact axisSite_ne_zero i (Nat.factorial_ne_zero _) (natLattice_injective d he)
  intro N
  obtain ⟨u, hu, he⟩ := isCofinal_disagrees_of_free free hn N
  refine ⟨u, hu, ?_⟩
  change x.val (u + positivePart (natLattice v)) ≠ x.val (u + positivePart (-natLattice v)) at he
  have plus : positivePart (natLattice v) = v := by funext i; simp [positivePart, natLattice]
  have minus : positivePart (-natLattice v) = 0 := by funext i; simp [positivePart, natLattice]
  rw [plus, minus, add_zero] at he
  change x.val (0 + u) ≠ x.val (v + u)
  simpa only [zero_add, add_comm v u] using he.symm

end HypersmoothCounterexamples.Comparisons
