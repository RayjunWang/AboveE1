import Definitions.Def_QuadrantSlides20261127
import HypersmoothProof.PlanarGeometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Encodable.Pi

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

@[simp] theorem slideGrade_zero {k : ℕ} : slideGrade (0 : Quadrant (k + 1)) = 0 := by
  simp [slideGrade]

theorem slideGrade_add {k : ℕ} (a b : Quadrant (k + 1)) :
    slideGrade (a + b) = slideGrade a + slideGrade b := by
  simp [slideGrade, Finset.sum_add_distrib]

theorem le_slideGrade {k : ℕ} (a : Quadrant (k + 1)) (i : Fin (k + 1)) :
    a i ≤ slideGrade a :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def slideCoordinate {k : ℕ} (j : Fin k) (a : Quadrant (k + 1)) : ℕ × ℕ :=
  (slideGrade a - a j.succ, a j.succ)

theorem slideCoordinate_add {k : ℕ} (j : Fin k) (a b : Quadrant (k + 1)) :
    slideCoordinate j (a + b) = slideCoordinate j a + slideCoordinate j b := by
  apply Prod.ext
  · change slideGrade (a + b) - (a j.succ + b j.succ) =
      (slideGrade a - a j.succ) + (slideGrade b - b j.succ)
    rw [slideGrade_add]
    have ha := le_slideGrade a j.succ
    have hb := le_slideGrade b j.succ
    omega
  · rfl

theorem slideCoordinate_surjective {k : ℕ} (j : Fin k) :
    Function.Surjective (slideCoordinate j) := by
  classical
  rintro ⟨i, q⟩
  let a : Quadrant (k + 1) := Fin.cons i (Pi.single j q)
  have hgrade : slideGrade a = i + q := by
    simp [a, slideGrade, Fin.sum_univ_succ]
  refine ⟨a, Prod.ext ?_ ?_⟩
  · simp [slideCoordinate, hgrade, a]
  · simp [slideCoordinate, a]

def slideName {k : ℕ} (x : TesterSpace k) (a : Quadrant (k + 1)) : ℕ × (Fin k → ℕ) :=
  (slideGrade a, fun j => planarLabel (x j) (slideCoordinate j a))

theorem slideName_observation_injective {k : ℕ} :
    Function.Injective (fun (x : TesterSpace k) (v : Quadrant (k + 1)) =>
      (slideName x v).2) := by
  intro x y h
  funext j
  apply planarLabel_injective
  funext p
  obtain ⟨v, rfl⟩ := slideCoordinate_surjective j p
  exact congrFun (congrFun h v) j

theorem slideName_observation_add {k : ℕ} (x : TesterSpace k) (a v : Quadrant (k + 1)) :
    (slideName x (v + a)).2 = (slideName (testerShift a x) v).2 := by
  funext j
  change planarLabel (x j) (slideCoordinate j (v + a)) =
    planarLabel (increasingShift (slideCoordinate j a) (x j)) (slideCoordinate j v)
  rw [planarLabel_increasingShift, slideCoordinate_add]

noncomputable def testerEncoding {k : ℕ} (x : TesterSpace k) (a : Quadrant (k + 1)) : ℕ :=
  Encodable.encode (slideName x a)

theorem continuous_testerEncoding {k : ℕ} :
    Continuous (testerEncoding (k := k)) := by
  apply continuous_pi
  intro a
  change Continuous (fun x : TesterSpace k => Encodable.encode (slideName x a))
  apply continuous_of_discreteTopology.comp
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro j
  exact ((continuous_apply (siteIndex (slideCoordinate j a))).comp continuous_subtype_val).comp
    (continuous_apply j)

theorem testerEncoding_iff {k : ℕ} (x y : TesterSpace k) :
    TesterRel k x y ↔ ShiftRel (k + 1) ℕ (testerEncoding x) (testerEncoding y) := by
  constructor
  · rintro ⟨a, b, hgrade, hshift⟩
    refine ⟨a, b, ?_⟩
    funext v
    change Encodable.encode (slideName x (v + a)) = Encodable.encode (slideName y (v + b))
    congr 1
    apply Prod.ext
    · change slideGrade (v + a) = slideGrade (v + b)
      rw [slideGrade_add, slideGrade_add, hgrade]
    · rw [slideName_observation_add, slideName_observation_add, hshift]
  · rintro ⟨a, b, h⟩
    have he (v : Quadrant (k + 1)) : slideName x (v + a) = slideName y (v + b) :=
      Encodable.encode_injective (congrFun h v)
    refine ⟨a, b, ?_, ?_⟩
    · simpa [slideName] using congrArg Prod.fst (he 0)
    · apply slideName_observation_injective
      funext v
      change (slideName (testerShift a x) v).2 = (slideName (testerShift b y) v).2
      rw [← slideName_observation_add, ← slideName_observation_add]
      exact congrArg Prod.snd (he v)

theorem shellWord_eq_at {x : Increasing} (a b : ℕ) :
    shellWord x (a + b) ⟨b, by omega⟩ = planarLabel x (a, b) := by
  simp [shellWord]

theorem shellWord_strictMono (x : Increasing) (n : ℕ) : StrictMono (shellWord x n) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply x.property
  apply siteIndex_lt_iff.mpr
  right
  exact ⟨by change n - i.val + i.val = n - j.val + j.val; omega, h⟩

theorem positiveSlide_testerRel {k N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (h : positiveSlide N j x y) : TesterRel k x y := by
  classical
  let a : Quadrant (k + 1) := Fin.cons N (Pi.single j 1)
  let b : Quadrant (k + 1) := Fin.cons (N + 1) (fun _ => 0)
  have hga : slideGrade a = N + 1 := by simp [slideGrade, a, Fin.sum_univ_succ]
  have hgb : slideGrade b = N + 1 := by simp [slideGrade, b, Fin.sum_univ_succ]
  refine ⟨a, b, hga.trans hgb.symm, ?_⟩
  funext i
  apply planarLabel_injective
  funext p
  change planarLabel (increasingShift (slideCoordinate i a) (x i)) p =
    planarLabel (increasingShift (slideCoordinate i b) (y i)) p
  rw [planarLabel_increasingShift, planarLabel_increasingShift]
  have hcb : slideCoordinate i b = (N + 1, 0) := by simp [slideCoordinate, b, hgb]
  by_cases hi : i = j
  · subst i
    have hca : slideCoordinate j a = (N, 1) := by simp [slideCoordinate, a, hga]
    rw [hca, hcb]
    obtain ⟨s, t⟩ := p
    let n := s + t + (N + 1)
    have hq : t < n := by dsimp [n]; omega
    have hn : N ≤ n := by dsimp [n]; omega
    have hh := h.2.2 n hn (⟨t, hq⟩ : Fin n)
    change planarLabel (x j) (s + N, t + 1) = planarLabel (y j) (s + (N + 1), t)
    unfold shellWord at hh
    change planarLabel (x j) (n - (t + 1), t + 1) =
      planarLabel (y j) (n - t, t) at hh
    rw [show n - (t + 1) = s + N by dsimp [n]; omega,
      show n - t = s + (N + 1) by dsimp [n]; omega] at hh
    exact hh
  · have hca : slideCoordinate i a = (N + 1, 0) := by
      simp [slideCoordinate, a, hga, Pi.single_eq_of_ne hi]
    rw [hca, hcb, h.2.1 i hi]

theorem measurable_testerEncoding {k : ℕ} :
    Measurable (testerEncoding (k := k)) := by
  apply measurable_pi_lambda
  intro a
  change Measurable (fun x : TesterSpace k => Encodable.encode (slideName x a))
  apply (measurable_of_countable (Encodable.encode : (ℕ × (Fin k → ℕ)) → ℕ)).comp
  apply Measurable.prodMk measurable_const
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply (siteIndex (slideCoordinate j a))).comp measurable_subtype_coe).comp
    (measurable_pi_apply j)

theorem tester_borelReduction (k : ℕ) : BorelReducible (TesterRel k) (ShiftRel (k + 1) ℕ) :=
  ⟨testerEncoding, measurable_testerEncoding, testerEncoding_iff⟩

theorem tester_continuous_reduction_and_slides_proof (k : ℕ) (_hk : 1 ≤ k) :
    (∃ f : TesterSpace k → Quadrant (k + 1) → ℕ, Continuous f ∧
      ∀ x y, TesterRel k x y ↔ ShiftRel (k + 1) ℕ (f x) (f y)) ∧
    (∀ (j : Fin k) (x y : TesterSpace k), positiveSlide 0 j x y → TesterRel k x y) :=
  ⟨⟨testerEncoding, continuous_testerEncoding, testerEncoding_iff⟩,
    fun _ _ _ => positiveSlide_testerRel⟩

end HypersmoothCounterexamples.Comparisons

