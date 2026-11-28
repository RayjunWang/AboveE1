import ComparisonProof.MarkerPack
import ComparisonProof.LatticeBasics

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def scaleNormal {d : ℕ} (axis : Fin d) (P : ℕ) (L : Fin d → ℤ) : Fin d → ℤ :=
  fun i => if i = axis then L i * (P : ℤ) else L i

theorem scaleNormal_twoSided {d : ℕ} (axis : Fin d) {P : ℕ} (hP : 0 < P)
    {L : Fin d → ℤ} (hL : TwoSidedNormal L) : TwoSidedNormal (scaleNormal axis P L) := by
  have hP' : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hL
  refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · by_cases h : i = axis
    · simpa [scaleNormal, h] using mul_pos hi hP'
    · simpa [scaleNormal, h] using hi
  · by_cases h : j = axis
    · simpa [scaleNormal, h] using mul_neg_of_neg_of_pos hj hP'
    · simpa [scaleNormal, h] using hj

theorem normalValue_blockSite {d : ℕ} (axis : Fin d) (P : ℕ) (L : Fin d → ℤ)
    (u : Quadrant d) (r : ℕ) :
    NormalValue L (natLattice (blockSite axis P u r)) =
      NormalValue (scaleNormal axis P L) (natLattice u) + L axis * (r : ℤ) := by
  classical
  unfold NormalValue
  have mark : (∑ i : Fin d, if i = axis then L axis * (r : ℤ) else 0) =
      L axis * (r : ℤ) := by simp
  rw [← mark, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = axis
  · subst i
    simp [blockSite, scaleNormal, natLattice, Nat.cast_add, Nat.cast_mul]
    ring
  · simp [blockSite, scaleNormal, natLattice, hi]

private theorem markerPack_detects_incompatible {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A)
    {L h : Fin d → ℤ} (hL : TwoSidedNormal L)
    (hphase : (positivePart h) axis % markerPeriod m ≠ (positivePart (-h)) axis % markerPeriod m) :
    HasCofinalLevelDisagreements (markerPack axis code x) L h := by
  classical
  let P := markerPeriod m
  let a := positivePart h
  let b := positivePart (-h)
  obtain ⟨t, _, phase⟩ := marker_phase_separation m (a axis) (b axis) hphase
  obtain ⟨p, hp, hlevel⟩ := twoSidedNormal_positive_ray hL
  let start : Quadrant d := fun i => if i = axis then t else 0
  refine ⟨NormalValue L (natLattice start), ?_⟩
  intro n
  let u : Quadrant d := start + fun i => (n * P) * p i
  have hstep (i : Fin d) : n ≤ (n * P) * p i := by
    have first : n ≤ n * P := Nat.le_mul_of_pos_right n (markerPeriod_pos m)
    exact first.trans (Nat.le_mul_of_pos_right _ (hp i))
  refine ⟨u, fun i => ?_, ?_, ?_⟩
  · change n ≤ start i + (n * P) * p i
    exact (hstep i).trans (Nat.le_add_left _ _)
  · change NormalValue L (natLattice u) = _
    unfold u
    rw [natLattice_add, normalValue_add]
    have he : natLattice (d := d) (fun i => (n * P) * p i) =
        fun i => ((n * P : ℕ) : ℤ) * natLattice p i := by
      funext i
      simp [natLattice]
    rw [he, normalValue_mul, hlevel, mul_zero, add_zero]
  · change markerPack axis code x (u + a) ≠ markerPack axis code x (u + b)
    have eq (z : Quadrant d) : (u + z) axis % P = (t + z axis) % P := by
      have e : (u + z) axis = P * (n * p axis) + (t + z axis) := by
        simp [u, start]
        ring
      rw [e, Nat.mul_add_mod]
    unfold markerPack
    rw [eq a, eq b]
    rcases phase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [markerWord_ones _ ha, hb, markerWord_separator]
      decide
    · rw [ha, markerWord_separator, markerWord_ones _ hb]
      decide

private theorem parts_at_most_one {d : ℕ} (h : Fin d → ℤ) (i : Fin d) :
    positivePart h i = 0 ∨ positivePart (-h) i = 0 := by
  change (h i).toNat = 0 ∨ (-h i).toNat = 0
  omega

private theorem markerPack_detects_compatible {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code)
    {x : Quadrant d → A} (hx : HasStrongResidualDisagreements x)
    {L h : Fin d → ℤ} (hL : TwoSidedNormal L) (hh : h ≠ 0)
    (same : (positivePart h) axis % markerPeriod m = (positivePart (-h)) axis % markerPeriod m) :
    HasCofinalLevelDisagreements (markerPack axis code x) L h := by
  classical
  let P := markerPeriod m
  let pa := positivePart h
  let pb := positivePart (-h)
  let a := blockBase axis P pa
  let b := blockBase axis P pb
  have same0 : pa axis % P = 0 ∧ pb axis % P = 0 := by
    rcases parts_at_most_one h axis with ha | hb
    · have he : pa axis % P = 0 := by simp [pa, ha]
      exact ⟨he, same.symm.trans he⟩
    · have he : pb axis % P = 0 := by simp [pb, hb]
      exact ⟨same.trans he, he⟩
  have ea : blockSite axis P a 0 = pa := by
    simpa only [same0.1] using blockSite_decompose axis P pa
  have eb : blockSite axis P b 0 = pb := by
    simpa only [same0.2] using blockSite_decompose axis P pb
  have nab : a ≠ b := by
    intro he
    have eq := ea.symm.trans (congrArg (fun z => blockSite axis P z 0) he) |>.trans eb
    apply hh
    rw [← positivePart_sub_negativePart h]
    change natLattice pa - natLattice pb = 0
    rw [eq, sub_self]
  let h' := cropDifference a b
  have hpart (i : Fin d) : a i = 0 ∨ b i = 0 := by
    rcases parts_at_most_one h i with ha | hb
    · exact Or.inl (by simp [a, blockBase, pa, ha])
    · exact Or.inr (by simp [b, blockBase, pb, hb])
  have ha' : positivePart h' = a := by
    funext i
    change ((a i : ℤ) - (b i : ℤ)).toNat = a i
    rcases hpart i with ha | hb <;> omega
  have hb' : positivePart (-h') = b := by
    funext i
    change (-((a i : ℤ) - (b i : ℤ))).toNat = b i
    rcases hpart i with ha | hb <;> omega
  obtain ⟨z, hz⟩ := hx (scaleNormal axis P L)
    (scaleNormal_twoSided axis (markerPeriod_pos m) hL) h' (cropDifference_ne_zero nab)
  let good (j : Fin m) (v : Quadrant d) : Prop :=
    NormalValue (scaleNormal axis P L) (natLattice v) = z ∧
      code (x (v + a)) j ≠ code (x (v + b)) j
  have hg : IsCofinal fun v => ∃ j, good j v := by
    intro n
    obtain ⟨v, hv, level, hd⟩ := hz n
    refine ⟨v, hv, ?_⟩
    change x (v + positivePart h') ≠ x (v + positivePart (-h')) at hd
    rw [ha', hb'] at hd
    have bit : ∃ j, code (x (v + a)) j ≠ code (x (v + b)) j := by
      by_contra! h
      exact hd (hcode (funext h))
    obtain ⟨j, hj⟩ := bit
    exact ⟨j, level, hj⟩
  obtain ⟨j, hj⟩ := cofinal_finite_disjunction hg
  refine ⟨z + L axis * (markerPayload j : ℤ), ?_⟩
  intro n
  obtain ⟨v, hv, lvl, bit⟩ := hj n
  refine ⟨blockSite axis P v (markerPayload j), fun i => ?_, ?_, ?_⟩
  · by_cases hi : i = axis
    · subst i
      rw [blockSite_axis]
      exact (hv axis).trans ((Nat.le_mul_of_pos_left _ (markerPeriod_pos m)).trans
        (Nat.le_add_right _ _))
    · simpa [blockSite, hi] using hv i
  · change NormalValue L (natLattice (blockSite axis P v (markerPayload j))) = _
    rw [normalValue_blockSite, lvl]
  · change markerPack axis code x (blockSite axis P v (markerPayload j) + pa) ≠
      markerPack axis code x (blockSite axis P v (markerPayload j) + pb)
    rw [← ea, ← eb, blockSite_add, blockSite_add, add_zero]
    rw [markerPack_site _ _ _ _ (markerPayload_lt j), markerPack_site _ _ _ _ (markerPayload_lt j),
      markerWord_payload, markerWord_payload]
    exact bit

theorem markerPack_preserves_strongResidual {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) {x : Quadrant d → A}
    (hx : HasStrongResidualDisagreements x) :
    HasStrongResidualDisagreements (markerPack axis code x) := by
  intro L hL h hh
  by_cases hphase :
      (positivePart h) axis % markerPeriod m = (positivePart (-h)) axis % markerPeriod m
  · exact markerPack_detects_compatible axis hcode hx hL hh hphase
  · exact markerPack_detects_incompatible axis code x hL hphase

end HypersmoothCounterexamples.Comparisons

