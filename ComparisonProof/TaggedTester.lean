import ComparisonProof.SlidesTester
import ComparisonProof.RayTables
import ComparisonProof.Core
import ComparisonProof.CountableSelection

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev TesterTags := ℕ → Cantor

def tagLetter (p : ℕ × Cantor) (n : ℕ) : Bool :=
  if n < p.1 then false else if n = p.1 then true else p.2 (n - (p.1 + 1))

theorem tagLetter_injective : Function.Injective tagLetter := by
  intro x y h
  have hm : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have he := congrFun h x.1
      simp [tagLetter, hlt] at he
    · exact heq
    · have he := congrFun h y.1
      simp [tagLetter, hgt, Nat.ne_of_gt hgt |>.symm] at he
  apply Prod.ext hm
  funext n
  have he := congrFun h (x.1 + (n + 1))
  have hlt : ¬ x.1 + (n + 1) < x.1 := by omega
  have hne : x.1 + (n + 1) ≠ x.1 := by omega
  simp only [tagLetter, ← hm, if_neg hlt, if_neg hne,
    show x.1 + (n + 1) - (x.1 + 1) = n by omega] at he
  exact he

theorem tagLetter_continuous : Continuous tagLetter := by
  letI : DiscreteTopology ℕ := inferInstance
  apply continuous_pi
  intro n
  apply continuous_prod_of_discrete_left.mpr
  intro m
  by_cases hc : n < m
  · simpa [tagLetter, hc] using (continuous_const : Continuous (fun _ : Cantor => false))
  by_cases he : n = m
  · simpa [tagLetter, hc, he] using (continuous_const : Continuous (fun _ : Cantor => true))
  simpa [tagLetter, hc, he] using (continuous_apply (n - (m + 1)) : Continuous (fun x : Cantor => x _))

def taggedName {k : ℕ} (x : TesterSpace k × TesterTags) (a : Quadrant (k + 1)) : Fin k → Cantor :=
  fun j => x.2 ((slideName x.1 a).2 j)

noncomputable def taggedTesterEncoding {k : ℕ} (combine : (Fin k → Cantor) → Cantor)
    (x : TesterSpace k × TesterTags) (a : Quadrant (k + 1)) : Cantor :=
  tagLetter (testerEncoding x.1 a, combine (taggedName x a))

theorem taggedTesterEncoding_continuous {k : ℕ} {combine : (Fin k → Cantor) → Cantor}
    (hc : Continuous combine) : Continuous (taggedTesterEncoding combine) := by
  apply continuous_pi
  intro a
  apply tagLetter_continuous.comp
  apply Continuous.prodMk ((continuous_apply a).comp (continuous_testerEncoding.comp continuous_fst))
  apply hc.comp
  apply continuous_pi
  intro j
  have ev : Continuous (fun p : ℕ × TesterTags => p.2 p.1) :=
    continuous_prod_of_discrete_left.mpr fun m => continuous_apply m
  have he : Continuous (fun p : TesterSpace k × TesterTags => (slideName p.1 a).2 j) :=
    ((continuous_apply (siteIndex (slideCoordinate j a))).comp continuous_subtype_val).comp
      ((continuous_apply j).comp continuous_fst)
  change Continuous (fun p : TesterSpace k × TesterTags => p.2 ((slideName p.1 a).2 j))
  exact ev.comp (he.prodMk continuous_snd)

theorem taggedTesterEncoding_measurable {k : ℕ} {combine : (Fin k → Cantor) → Cantor}
    (hc : Continuous combine) : Measurable (taggedTesterEncoding combine) := by
  apply measurable_pi_lambda
  intro a
  apply tagLetter_continuous.measurable.comp
  apply Measurable.prodMk ((measurable_pi_apply a).comp (measurable_testerEncoding.comp measurable_fst))
  apply hc.measurable.comp
  apply measurable_pi_lambda
  intro j
  have hLetter : Measurable (fun p : TesterSpace k × TesterTags => (slideName p.1 a).2 j) :=
    ((measurable_pi_apply (siteIndex (slideCoordinate j a))).comp measurable_subtype_coe).comp
      ((measurable_pi_apply j).comp measurable_fst)
  change Measurable (fun p : TesterSpace k × TesterTags => p.2 ((slideName p.1 a).2 j))
  exact measurable_countable_eval (f := Prod.snd) measurable_snd hLetter

def TaggedCropEq {k : ℕ} (x y : TesterSpace k × TesterTags) (a b : Quadrant (k + 1)) : Prop :=
  slideGrade a = slideGrade b ∧ testerShift a x.1 = testerShift b y.1 ∧
    ∀ v, taggedName x (v + a) = taggedName y (v + b)

def TaggedTesterRel (k : ℕ) (x y : TesterSpace k × TesterTags) : Prop := ∃ a b, TaggedCropEq x y a b

theorem taggedTesterEncoding_iff {k : ℕ} {combine : (Fin k → Cantor) → Cantor}
    (hc : Function.Injective combine) (x y : TesterSpace k × TesterTags) :
    TaggedTesterRel k x y ↔ ShiftRel (k + 1) Cantor
      (taggedTesterEncoding combine x) (taggedTesterEncoding combine y) := by
  constructor
  · rintro ⟨a, b, hg, hshift, ht⟩
    refine ⟨a, b, funext fun v => ?_⟩
    change tagLetter (testerEncoding x.1 (v + a), combine (taggedName x (v + a))) =
      tagLetter (testerEncoding y.1 (v + b), combine (taggedName y (v + b)))
    have name : slideName x.1 (v + a) = slideName y.1 (v + b) := by
      apply Prod.ext
      · change slideGrade (v + a) = slideGrade (v + b)
        simp only [slideGrade_add, hg]
      · rw [slideName_observation_add, slideName_observation_add, hshift]
    simp only [testerEncoding, name, ht]
  · rintro ⟨a, b, eq⟩
    have hpair (v : Quadrant (k + 1)) :
        (testerEncoding x.1 (v + a), combine (taggedName x (v + a))) =
        (testerEncoding y.1 (v + b), combine (taggedName y (v + b))) :=
      tagLetter_injective (congrFun eq v)
    have he (v : Quadrant (k + 1)) : slideName x.1 (v + a) = slideName y.1 (v + b) :=
      Encodable.encode_injective (congrArg Prod.fst (hpair v))
    refine ⟨a, b, ?_, ?_, fun v => hc (congrArg Prod.snd (hpair v))⟩
    · simpa [slideName] using congrArg Prod.fst (he 0)
    · apply slideName_observation_injective
      funext v
      change (slideName (testerShift a x.1) v).2 = (slideName (testerShift b y.1) v).2
      rw [← slideName_observation_add, ← slideName_observation_add]
      exact congrArg Prod.snd (he v)

theorem taggedTesterEncoding_congr {k : ℕ} (combine : (Fin k → Cantor) → Cantor)
    (x : TesterSpace k) (r s : TesterTags)
    (he : ∀ j : Fin k, ∀ n, r ((x j).val n) = s ((x j).val n)) :
    taggedTesterEncoding combine (x, r) = taggedTesterEncoding combine (x, s) := by
  funext a
  have eq : taggedName (x, r) a = taggedName (x, s) a := funext fun j => he j _
  simp only [taggedTesterEncoding, eq]

end HypersmoothCounterexamples.Comparisons
