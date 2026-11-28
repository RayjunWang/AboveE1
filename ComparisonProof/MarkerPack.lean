import ComparisonProof.Core
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def markerHalf (m : ℕ) : ℕ := 2 * m + 1

def markerPeriod (m : ℕ) : ℕ := 2 * markerHalf m

def markerPayload {m : ℕ} (j : Fin m) : ℕ := markerHalf m + 1 + 2 * j.val

theorem markerPeriod_pos (m : ℕ) : 0 < markerPeriod m := by
  simp [markerPeriod, markerHalf]

theorem markerPayload_lt {m : ℕ} (j : Fin m) : markerPayload j < markerPeriod m := by
  have := j.isLt
  unfold markerPayload markerPeriod markerHalf
  omega

theorem markerPayload_injective (m : ℕ) : Function.Injective (@markerPayload m) := by
  intro i j h
  apply Fin.ext
  unfold markerPayload at h
  omega

/-- A run of ones, one mandatory zero, then isolated payload bits. -/
noncomputable def markerWord {m : ℕ} (word : Fin m → Bool) (r : ℕ) : Bool :=
  if r < markerHalf m then true
  else if h : ∃ j, r = markerPayload j then word (Classical.choose h)
  else false

theorem markerWord_ones {m : ℕ} (word : Fin m → Bool) {r : ℕ} (hr : r < markerHalf m) :
    markerWord word r = true := by
  simp [markerWord, hr]

theorem markerWord_separator {m : ℕ} (word : Fin m → Bool) :
    markerWord word (markerHalf m) = false := by
  have h : ¬ ∃ j : Fin m, markerHalf m = markerPayload j := by
    rintro ⟨j, hj⟩
    unfold markerPayload at hj
    omega
  simp [markerWord, h]

theorem markerWord_payload {m : ℕ} (word : Fin m → Bool) (j : Fin m) :
    markerWord word (markerPayload j) = word j := by
  have hnot : ¬ markerPayload j < markerHalf m := by
    unfold markerPayload
    omega
  have h : ∃ i : Fin m, markerPayload j = markerPayload i := ⟨j, rfl⟩
  rw [markerWord, if_neg hnot, dif_pos h]
  rw [← markerPayload_injective m (Classical.choose_spec h)]

theorem exists_phase_shift {P : ℕ} (hP : 0 < P) (a r : ℕ) (hr : r < P) :
    ∃ t : ℕ, t < P ∧ (t + a) % P = r := by
  let ar := a % P
  have ha : ar < P := Nat.mod_lt _ hP
  by_cases h : ar ≤ r
  · refine ⟨r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r - ar < P by omega)]
    change (r - ar + ar) % P = r
    rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
  · refine ⟨P + r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show P + r - ar < P by omega)]
    change (P + r - ar + ar) % P = r
    have he : P + r - ar + ar = P + r := by omega
    rw [he, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hr]

private theorem marker_phase_separation_ordered (m a b : ℕ)
    (hab : a % markerPeriod m < b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  let P := markerPeriod m
  let L := markerHalf m
  let δ := b % P - a % P
  have hP : 0 < P := markerPeriod_pos m
  have eP : P = 2 * L := rfl
  have ha := Nat.mod_lt a hP
  have hb := Nat.mod_lt b hP
  have hδ : 0 < δ := Nat.sub_pos_of_lt hab
  have hδP : δ < P := lt_of_le_of_lt (Nat.sub_le ..) hb
  have eδ : a % P + δ = b % P := by
    dsimp [δ]
    omega
  have mod_translate (t : ℕ) : (t + b) % P = ((t + a) % P + δ) % P := by
    calc
      (t + b) % P = (t + b % P) % P := (Nat.add_mod_mod t b P).symm
      _ = (t + (a % P + δ)) % P := by rw [eδ]
      _ = (t + a + δ) % P := by rw [← add_assoc, Nat.add_mod_eq_add_mod_right δ (Nat.add_mod_mod t a P)]
      _ = ((t + a) % P + δ) % P := (Nat.mod_add_mod (t + a) P δ).symm
  by_cases hle : δ ≤ L
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a (L - δ) (by omega)
    refine ⟨t, ht, Or.inl ⟨by change (t + a) % P < L; rw [hta]; omega, ?_⟩⟩
    change (t + b) % P = L
    rw [mod_translate, hta, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a L (by omega)
    refine ⟨t, ht, Or.inr ⟨hta, ?_⟩⟩
    change (t + b) % P < L
    rw [mod_translate, hta, Nat.add_mod_eq_ite]
    rw [Nat.mod_eq_of_lt (show L < P by omega), Nat.mod_eq_of_lt hδP]
    rw [if_pos (show P ≤ L + δ by omega)]
    omega

/-- Different phases force opposite bits at some common offset. -/
theorem marker_phase_separation (m a b : ℕ) (hab : a % markerPeriod m ≠ b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact marker_phase_separation_ordered m a b h
  · obtain ⟨t, ht, hh⟩ := marker_phase_separation_ordered m b a h
    exact ⟨t, ht, hh.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

def blockSite {d : ℕ} (axis : Fin d) (period : ℕ) (u : Quadrant d) (r : ℕ) : Quadrant d :=
  fun i => if i = axis then period * u i + r else u i

def blockBase {d : ℕ} (axis : Fin d) (period : ℕ) (a : Quadrant d) : Quadrant d :=
  fun i => if i = axis then a i / period else a i

theorem blockSite_axis {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r axis = P * u axis + r := by simp [blockSite]

theorem blockSite_other {d : ℕ} {axis i : Fin d} (hi : i ≠ axis) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r i = u i := by simp [blockSite, hi]

theorem blockSite_add {d : ℕ} (axis : Fin d) (P : ℕ) (u v : Quadrant d) (r s : ℕ) :
    blockSite axis P u r + blockSite axis P v s = blockSite axis P (u + v) (r + s) := by
  funext i
  change blockSite axis P u r i + blockSite axis P v s i = blockSite axis P (u + v) (r + s) i
  by_cases hi : i = axis
  · subst i
    simp only [blockSite_axis, Pi.add_apply, Nat.mul_add]
    omega
  · simp [blockSite, hi]

theorem blockBase_site {d : ℕ} (axis : Fin d) {P : ℕ} (hP : 0 < P)
    (u : Quadrant d) {r : ℕ} (hr : r < P) :
    blockBase axis P (blockSite axis P u r) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simp [blockBase, blockSite_axis, Nat.mul_add_div hP, Nat.div_eq_of_lt hr]
  · simp [blockBase, blockSite, hi]

theorem blockSite_decompose {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) :
    blockSite axis P (blockBase axis P u) (u axis % P) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simpa [blockSite_axis, blockBase, add_comm] using Nat.mod_add_div (u axis) P
  · simp [blockSite, blockBase, hi]

/-- Scale along one axis and pack a finite alphabet into binary markers. -/
noncomputable def markerPack {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d) : Bool :=
  markerWord (code (x (blockBase axis (markerPeriod m) u))) (u axis % markerPeriod m)

theorem markerPack_site {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d)
    {r : ℕ} (hr : r < markerPeriod m) :
    markerPack axis code x (blockSite axis (markerPeriod m) u r) = markerWord (code (x u)) r := by
  simp only [markerPack, blockSite_axis, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    blockBase_site axis (markerPeriod_pos m) u hr]

theorem markerPack_continuous {d m : ℕ} {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (axis : Fin d) (code : A → Fin m → Bool) : Continuous (markerPack axis code) :=
  continuous_pi fun u => (continuous_of_discreteTopology
    (f := fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (continuous_apply _)

theorem markerPack_measurable {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) (code : A → Fin m → Bool) :
    Measurable (markerPack axis code) :=
  measurable_pi_lambda _ fun u => (measurable_of_countable
    (fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (measurable_pi_apply _)

theorem markerPack_injective {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) :
    Function.Injective (markerPack axis code) := by
  intro x y h
  funext u
  apply hcode
  funext j
  have h' := congrFun h (blockSite axis (markerPeriod m) u (markerPayload j))
  simpa only [markerPack_site _ _ _ _ (markerPayload_lt j), markerWord_payload] using h'

theorem markerPack_forward {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    (x : Quadrant d → A) (a : Quadrant d) :
    forward (blockSite axis (markerPeriod m) a 0) (markerPack axis code x) =
      markerPack axis code (forward a x) := by
  funext u
  let P := markerPeriod m
  have hr := Nat.mod_lt (u axis) (markerPeriod_pos m)
  let b := blockBase axis P u
  let r := u axis % P
  have h : blockSite axis P b r = u := blockSite_decompose axis P u
  calc
    forward (blockSite axis P a 0) (markerPack axis code x) u =
      markerPack axis code x (blockSite axis P (b + a) r) := by
        change markerPack axis code x (u + blockSite axis P a 0) = _
        rw [← h, blockSite_add, add_zero]
    _ = markerWord (code (x (b + a))) r := markerPack_site axis code x (b + a) hr
    _ = markerPack axis code (forward a x) u := by
      exact (markerPack_site axis code (forward a x) b hr).symm.trans (congrArg _ h)

theorem markerPack_equal_phase {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    {x y : Quadrant d → A} {a b : Quadrant d}
    (h : forward a (markerPack axis code x) = forward b (markerPack axis code y)) :
    a axis % markerPeriod m = b axis % markerPeriod m := by
  classical
  by_contra hne
  obtain ⟨t, _, hphase⟩ := marker_phase_separation m (a axis) (b axis) hne
  let v : Quadrant d := fun i => if i = axis then t else 0
  have he := congrFun h v
  change markerPack axis code x (v + a) = markerPack axis code y (v + b) at he
  have ha : (v + a) axis = t + a axis := by simp [v]
  have hb : (v + b) axis = t + b axis := by simp [v]
  unfold markerPack at he
  rw [ha, hb] at he
  rcases hphase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [markerWord_ones _ h1, h2, markerWord_separator] at he
    contradiction
  · rw [h1, markerWord_separator, markerWord_ones _ h2] at he
    contradiction

theorem markerPack_commonFuture_iff {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) (x y : Quadrant d → A) :
    CommonFuture (markerPack axis code x) (markerPack axis code y) ↔ CommonFuture x y := by
  classical
  constructor
  · rintro ⟨a, b, h⟩
    have same := markerPack_equal_phase axis code h
    let P := markerPeriod m
    obtain ⟨t, _, ht⟩ := exists_phase_shift (markerPeriod_pos m) (a axis) 0 (markerPeriod_pos m)
    let v : Quadrant d := fun i => if i = axis then t else 0
    have av : (a + v) axis % P = 0 := by simpa [v, add_comm] using ht
    have bv : (b + v) axis % P = 0 := by
      exact (Nat.add_mod_eq_add_mod_right (v axis) same.symm).trans av
    have hp := commonFuture_pad h v
    have ea := blockSite_decompose axis P (a + v)
    have eb := blockSite_decompose axis P (b + v)
    rw [av] at ea
    rw [bv] at eb
    rw [← ea, ← eb, markerPack_forward, markerPack_forward] at hp
    exact ⟨blockBase axis P (a + v), blockBase axis P (b + v), markerPack_injective axis hcode hp⟩
  · rintro ⟨a, b, h⟩
    exact ⟨blockSite axis (markerPeriod m) a 0, blockSite axis (markerPeriod m) b 0,
      by rw [markerPack_forward, markerPack_forward, h]⟩

theorem markerPack_reduces {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) {code : A → Fin m → Bool}
    (hcode : Function.Injective code) :
    BorelReducible (ShiftRel d A) (ShiftRel d Bool) :=
  ⟨markerPack axis code, markerPack_measurable axis code,
    fun x y => (markerPack_commonFuture_iff axis hcode x y).symm⟩

end HypersmoothCounterexamples.Comparisons

