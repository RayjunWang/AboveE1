import ComparisonProof.PeriodsBasic
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function

universe u v w

/-- Keep the initial coordinates of a site. -/
def periodHead {r s : ℕ} (hrs : r ≤ s) (q : Quadrant s) : Quadrant r :=
  fun i => q (i.castLE hrs)

/-- Zero the initial coordinates, retaining the rest. -/
def periodTail {s : ℕ} (r : ℕ) (q : Quadrant s) : Quadrant s :=
  fun i => if r ≤ i.val then q i else 0

/-- Embed a site in the initial coordinates, filling the rest with zeros. -/
def periodExtend {r s : ℕ} (q : Quadrant r) : Quadrant s :=
  fun i => if h : i.val < r then q ⟨i.val, h⟩ else 0

@[simp] theorem periodHead_add {r s : ℕ} (hrs : r ≤ s) (a b : Quadrant s) :
    periodHead hrs (a + b) = periodHead hrs a + periodHead hrs b := rfl

@[simp] theorem periodTail_add {s : ℕ} (r : ℕ) (a b : Quadrant s) :
    periodTail r (a + b) = periodTail r a + periodTail r b := by
  funext i
  simp only [periodTail, Pi.add_apply]
  split <;> simp_all

@[simp] theorem periodHead_zero {r s : ℕ} (hrs : r ≤ s) :
    periodHead hrs (0 : Quadrant s) = 0 := rfl

@[simp] theorem periodTail_zero {s : ℕ} (r : ℕ) :
    periodTail r (0 : Quadrant s) = 0 := by
  funext i
  simp [periodTail]

@[simp] theorem periodHead_extend {r s : ℕ} (hrs : r ≤ s) (q : Quadrant r) :
    periodHead hrs (periodExtend (s := s) q) = q := by
  funext i
  simp [periodHead, periodExtend, i.isLt]

@[simp] theorem periodTail_extend {r s : ℕ} (q : Quadrant r) :
    periodTail r (periodExtend (s := s) q) = 0 := by
  funext i
  by_cases hi : r ≤ i.val
  · simp [periodTail, periodExtend, hi, not_lt.mpr hi]
  · simp [periodTail, hi]

theorem periodHead_tail_injective {r s : ℕ} (hrs : r ≤ s) {a b : Quadrant s}
    (h₁ : periodHead hrs a = periodHead hrs b) (h₂ : periodTail r a = periodTail r b) :
    a = b := by
  funext i
  by_cases hi : i.val < r
  · exact congrFun h₁ ⟨i.val, hi⟩
  · simpa [periodTail, Nat.le_of_not_gt hi] using congrFun h₂ i

section Padding

variable {r s : ℕ} {A : Type u} {C : Type v} {K : Type w}
variable {code : K × A × Quadrant s → C}

/-- Add a constant stratum tag and record the coordinates in the new axes. -/
def periodPad (hrs : r ≤ s) (code : K × A × Quadrant s → C) (k : K)
    (x : Quadrant r → A) (q : Quadrant s) : C :=
  code (k, x (periodHead hrs q), periodTail r q)

theorem periodPad_crop {hrs : r ≤ s} (hcode : Injective code)
    {k l : K} {x y : Quadrant r → A} {a b : Quadrant s}
    (h : forward a (periodPad hrs code k x) = forward b (periodPad hrs code l y)) :
    k = l ∧ periodTail r a = periodTail r b ∧
    forward (periodHead hrs a) x = forward (periodHead hrs b) y := by
  have h0 := hcode (congrFun h 0)
  refine ⟨congrArg Prod.fst h0, ?_, ?_⟩
  · have htail : periodTail r (0 + a) = periodTail r (0 + b) :=
      congrArg (fun t : K × A × Quadrant s => t.2.2) h0
    simpa only [zero_add] using htail
  · funext v
    have hlabel : x (periodHead hrs (periodExtend v + a)) =
        y (periodHead hrs (periodExtend v + b)) :=
      congrArg (fun t : K × A × Quadrant s => t.2.1) (hcode (congrFun h (periodExtend v)))
    simpa only [periodHead_add, periodHead_extend, forward] using hlabel

theorem periodPad_free {hrs : r ≤ s} (hcode : Injective code) (k : K)
    {x : Quadrant r → A} (hx : HasFreeTranslates x) :
    HasFreeTranslates (periodPad hrs code k x) := by
  intro a b h
  obtain ⟨_, htail, hhead⟩ := periodPad_crop hcode h
  exact periodHead_tail_injective hrs (hx hhead) htail

theorem commonFuture_periodPad_same {hrs : r ≤ s} (hcode : Injective code) (k : K)
    (x y : Quadrant r → A) :
    CommonFuture x y ↔ CommonFuture (periodPad hrs code k x) (periodPad hrs code k y) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨periodExtend a, periodExtend b, ?_⟩
    funext v
    have hlabel := congrFun h (periodHead hrs v)
    simpa only [forward, periodPad, periodHead_add, periodHead_extend, periodTail_add,
      periodTail_extend, add_zero] using
        congrArg (fun c => code (k, c, periodTail r v)) hlabel
  · rintro ⟨a, b, h⟩
    exact ⟨periodHead hrs a, periodHead hrs b, (periodPad_crop hcode h).2.2⟩

theorem periodPad_tags_of_commonFuture {r' : ℕ} {hrs : r ≤ s} {hr's : r' ≤ s}
    (hcode : Injective code) {k l : K} {x : Quadrant r → A} {y : Quadrant r' → A}
    (h : CommonFuture (periodPad hrs code k x) (periodPad hr's code l y)) : k = l := by
  obtain ⟨a, b, hab⟩ := h
  exact congrArg Prod.fst (hcode (congrFun hab 0))

theorem measurable_periodPad [MeasurableSpace K] [MeasurableSpace A] [MeasurableSpace C]
    {hrs : r ≤ s} (hcode : Measurable code) (k : K) :
    Measurable (periodPad hrs code k) := by
  apply measurable_pi_lambda
  intro q
  exact hcode.comp (measurable_const.prodMk
    ((measurable_pi_apply (periodHead hrs q)).prodMk measurable_const))

end Padding

theorem periodQuotientRank_le (d : ℕ) (P : AddSubgroup (Fin d → ℤ)) :
    periodQuotientRank d P ≤ d := by
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have h := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at h
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) ≤ d
  omega

theorem periodQuotientRank_lt_of_ne_bot (d : ℕ) (P : AddSubgroup (Fin d → ℤ))
    (hP : P ≠ ⊥) : periodQuotientRank d P < d := by
  classical
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have hw : W ≠ ⊥ := by
    intro hw
    apply hP
    apply le_antisymm _ bot_le
    intro h hh
    have hcast : (fun i : Fin d => (h i : ℚ)) ∈ W :=
      Submodule.subset_span ⟨h, hh, rfl⟩
    have hzero : (fun i : Fin d => (h i : ℚ)) = 0 := by
      simpa [hw] using hcast
    change h = 0
    funext i
    have hi : (h i : ℚ) = 0 := congrFun hzero i
    exact_mod_cast hi
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hp : 0 < Module.finrank ℚ W := Module.finrank_pos
  have he := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at he
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) < d
  omega

end HypersmoothCounterexamples.Comparisons
