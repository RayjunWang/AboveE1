import Definitions.Def_QuadrantShifts20261125
import Definitions.Def_QuadrantSlides20261127
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Encodable.Pi
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.PiNat

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarGeometry
section
                                             

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem diagonalStart_ge (n : ℕ) : n ≤ diagonalStart n := by
  induction n with
  | zero => omega
  | succ n ih => rw [diagonalStart_succ]; omega

theorem increasing_equal_translation_of_tail {s t : Increasing} {n : ℕ}
    (h : ∀ k, n ≤ k → s.val k = t.val k) :
    ∀ v, planarLabel s (v + (n, 0)) = planarLabel t (v + (n, 0)) := by
  intro v
  apply h
  change n ≤ diagonalStart (v.1 + n + (v.2 + 0)) + (v.2 + 0)
  have h' := diagonalStart_ge (v.1 + n + (v.2 + 0))
  omega

theorem increasing_overlap_translation {s t : Increasing}
    (h : ∀ n j : ℕ, j < n →
      s.val (diagonalStart n + j + 1) = t.val (diagonalStart n + j)) :
    ∀ v, planarLabel s (v + (0, 1)) = planarLabel t (v + (1, 0)) := by
  intro v
  change s.val (diagonalStart ((v.1+0)+(v.2+1))+(v.2+1)) =
    t.val (diagonalStart ((v.1+1)+(v.2+0))+(v.2+0))
  rw [show (v.1+0)+(v.2+1) = v.1+v.2+1 by omega,
    show (v.1+1)+(v.2+0) = v.1+v.2+1 by omega, Nat.add_zero, ← Nat.add_assoc]
  exact h (v.1+v.2+1) v.2 (by omega)

def planarPoint (s : Increasing) : PlanarArrays := ⟨planarLabel s, ⟨s, rfl⟩⟩

@[simp] theorem planarPoint_val (s : Increasing) : (planarPoint s).val = planarLabel s := rfl

theorem continuous_planarLabel : Continuous planarLabel := by
  apply continuous_pi
  intro v
  exact (continuous_apply (siteIndex v)).comp continuous_subtype_val

theorem continuous_planarPoint : Continuous planarPoint :=
  continuous_planarLabel.subtype_mk _

noncomputable def planarRead (x : PlanarArrays) : Increasing :=
  ⟨fun n => x.val (siteEquiv.symm n), by
    obtain ⟨s, hs⟩ := x.property
    have heq : (fun n => x.val (siteEquiv.symm n)) = s.val := by
      rw [← hs]
      funext n
      change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
      rw [Equiv.apply_symm_apply]
    rw [heq]
    exact s.property⟩

theorem continuous_planarRead : Continuous planarRead := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (siteEquiv.symm n)).comp continuous_subtype_val

@[simp] theorem planarRead_planarPoint (s : Increasing) : planarRead (planarPoint s) = s := by
  apply Subtype.ext
  funext n
  change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
  rw [Equiv.apply_symm_apply]

@[simp] theorem planarPoint_planarRead (x : PlanarArrays) : planarPoint (planarRead x) = x := by
  apply Subtype.ext
  funext v
  change x.val (siteEquiv.symm (siteEquiv v)) = x.val v
  rw [Equiv.symm_apply_apply]

noncomputable def planarHomeomorph : Increasing ≃ₜ PlanarArrays where
  toEquiv := ⟨planarPoint, planarRead, planarRead_planarPoint, planarPoint_planarRead⟩
  continuous_toFun := continuous_planarPoint
  continuous_invFun := continuous_planarRead

theorem increasingRelation_iff_planarRelation (s t : Increasing) :
    IncreasingRelation s t ↔ PlanarRelation (planarPoint s) (planarPoint t) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,funext h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,congrFun h⟩

theorem planarLabel_free (s : Increasing) : HasFreeTranslates (planarLabel s) := by
  intro a b hab
  apply siteIndex_injective
  apply s.property.injective
  simpa [planarLabel, forward] using congrFun hab (0 : ℕ × ℕ)

theorem continuous_planarShift (a : ℕ × ℕ) : Continuous (planarShift a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun v => (continuous_apply (v+a)).comp continuous_subtype_val

theorem planarShift_commute (a b : ℕ × ℕ) : Function.Commute (planarShift a) (planarShift b) := by
  intro x
  apply Subtype.ext
  funext v
  change x.val ((v+a)+b) = x.val ((v+b)+a)
  rw [add_right_comm]

theorem commonFuture_equivalence {I A : Type*} [AddCommMonoid I] :
    Equivalence (CommonFuture : (I → A) → (I → A) → Prop) := by
  refine ⟨fun x => ⟨0,0,rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a,b,h⟩
    exact ⟨b,a,h.symm⟩
  · rintro x y z ⟨a,b,hab⟩ ⟨c,d,hcd⟩
    refine ⟨c+a,b+d,funext fun v => ?_⟩
    have h₁ := congrFun hab (v+c)
    have h₂ := congrFun hcd (v+b)
    change x (v+(c+a)) = z (v+(b+d))
    change x ((v+c)+a) = y ((v+c)+b) at h₁
    change y ((v+b)+c) = z ((v+b)+d) at h₂
    rw [← add_assoc, ← add_assoc]
    exact h₁.trans (by simpa only [add_right_comm v b c] using h₂)

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarGeometry

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTester
section
                                             
                                      
                                       
                                 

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


end
-- END COMPLETE MODULE ComparisonProof.SlidesTester

-- BEGIN COMPLETE MODULE HypersmoothProof.RamseyBasics
section
                                             
                           
                                         
                                   

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

/-- The infinite extensions of a finite stem, with all remaining entries in a reservoir. -/
def ramseyNeighborhood (a : Finset ℕ) (L : Set ℕ) : Set Increasing :=
  {x | (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L}

def Above (a : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ i ∈ a, ∀ j ∈ L, i < j

theorem Above.mono {a : Finset ℕ} {L M : Set ℕ} (ha : Above a L) (h : M ⊆ L) :
    Above a M :=
  fun i hi j hj => ha i hi j (h hj)

theorem ramseyNeighborhood_mono (a : Finset ℕ) {L M : Set ℕ} (h : M ⊆ L) :
    ramseyNeighborhood a M ⊆ ramseyNeighborhood a L :=
  fun _ hx => ⟨hx.1, hx.2.trans (union_subset_union_right _ h)⟩

noncomputable def enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) : Increasing :=
  ⟨Nat.nth (· ∈ L), Nat.nth_strictMono hL⟩

@[simp] theorem range_enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) :
    range (enumerateIncreasing L hL).val = L := Nat.range_nth_of_infinite hL

theorem infinite_range_increasing (x : Increasing) : (range x.val).Infinite :=
  infinite_range_of_injective x.property.injective

theorem ramseyNeighborhood_nonempty (a : Finset ℕ) {L : Set ℕ} (hL : L.Infinite) :
    (ramseyNeighborhood a L).Nonempty := by
  let x := enumerateIncreasing ((a : Set ℕ) ∪ L) (hL.mono subset_union_right)
  refine ⟨x, ?_⟩
  change (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L
  simp [x, subset_union_left]

theorem tail_infinite {L : Set ℕ} (hL : L.Infinite) (n : ℕ) :
    (L ∩ Ioi n).Infinite := by
  have h := hL.diff (finite_Iic (a := n))
  convert h using 1
  ext k
  simp [not_le]

/-- Finite simultaneous thinning for properties stable under shrinking the reservoir. -/
theorem thin_finset {α : Type*} (A : Finset α) (P : α → Set ℕ → Prop)
    (hmono : ∀ a L M, M ⊆ L → P a L → P a M)
    (L : Set ℕ) (hL : L.Infinite)
    (hthin : ∀ a ∈ A, ∀ R ⊆ L, R.Infinite →
      ∃ M ⊆ R, M.Infinite ∧ P a M) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ a ∈ A, P a M := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨L, subset_rfl, hL, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨R, hRL, hR, hP⟩ := ih (fun b hb => hthin b (Finset.mem_insert_of_mem hb))
    obtain ⟨M, hMR, hM, hPa⟩ := hthin a (Finset.mem_insert_self a A) R hRL hR
    refine ⟨M, hMR.trans hRL, hM, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hPa
    · exact hmono b R M hMR (hP b hb)

structure RamseyStage (L : Set ℕ) where
  stem : Finset ℕ
  pool : Set ℕ
  subset_base : pool ⊆ L
  infinite_pool : pool.Infinite
  stem_below : Above stem pool

/-- Fusion with finitely many selected points and an infinite tail. -/
theorem ramsey_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → P n a R → P n a T)
    (hthin : ∀ n (s : RamseyStage L), ∃ R ⊆ s.pool, R.Infinite ∧ P n s.stem R) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P n ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let r (n : ℕ) (s : RamseyStage L) := (hthin n s).choose
  have hr (n : ℕ) (s : RamseyStage L) :
      r n s ⊆ s.pool ∧ (r n s).Infinite ∧ P n s.stem (r n s) :=
    (hthin n s).choose_spec
  let p (n : ℕ) (s : RamseyStage L) := (hr n s).2.1.nonempty.choose
  have hp (n : ℕ) (s : RamseyStage L) : p n s ∈ r n s :=
    (hr n s).2.1.nonempty.choose_spec
  let next (n : ℕ) (s : RamseyStage L) : RamseyStage L :=
    { stem := insert (p n s) s.stem
      pool := r n s ∩ Ioi (p n s)
      subset_base := fun _ hj => s.subset_base ((hr n s).1 hj.1)
      infinite_pool := tail_infinite (hr n s).2.1 _
      stem_below := fun i hi _ hj => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj.2
        · exact s.stem_below i hi _ ((hr n s).1 hj.1) }
  let S : ℕ → RamseyStage L := fun n => Nat.rec
    { stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
      stem_below := by simp [Above] } next n
  let m (n : ℕ) := p n (S n)
  have hpool (n : ℕ) : (S (n + 1)).pool = r n (S n) ∩ Ioi (m n) := rfl
  have hsub (n : ℕ) : (S (n + 1)).pool ⊆ (S n).pool :=
    fun _ hj => (hr n (S n)).1 hj.1
  have hanti : Antitone (fun n => (S n).pool) :=
    antitone_nat_of_succ_le hsub
  have hm (n : ℕ) : m n ∈ (S n).pool := (hr n (S n)).1 (hp n (S n))
  have hstem (n : ℕ) : (S n).stem = (Finset.range n).image m := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      change insert (m n) (S n).stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain h | h : j = n ∨ j < n := by omega
        · exact Or.inl (congrArg m h)
        · exact Or.inr ⟨j, h, rfl⟩
  refine ⟨m, ?_, ?_, fun n => ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have hh := hm (n + 1)
    rw [hpool] at hh
    exact hh.2
  · rintro _ ⟨n, rfl⟩
    exact (S n).subset_base (hm n)
  · rw [← hstem]
    apply hmono _ _ _ _ _ (hr n (S n)).2.2
    rintro _ ⟨j, hj, rfl⟩
    by_cases h : j = n
    · subst j
      exact hp n (S n)
    · have hj' : n + 1 ≤ j := by
        change n ≤ j at hj
        omega
      have hh := hanti hj' (hm j)
      change m j ∈ (S (n + 1)).pool at hh
      rw [hpool] at hh
      exact hh.1

/-- Settle a finite range of tests before each successive fusion point is chosen. -/
theorem ramsey_fusion_all_stems (L : Set ℕ) (hL : L.Infinite) (s : Finset ℕ)
    (Q : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → Q n a R → Q n a T)
    (hthin : ∀ n a R, R ⊆ L → R.Infinite → Above a R →
      ∃ T ⊆ R, T.Infinite ∧ Q n a T)
    (hs : Above s L) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n (a : Finset ℕ), a ⊆ (Finset.range n).image m → Q n (s ∪ a) (m '' Ici n) := by
  classical
  let P (n : ℕ) (a : Finset ℕ) (R : Set ℕ) := ∀ b ⊆ a, Q n (s ∪ b) R
  apply ramsey_fusion L hL P
  · intro n a R T hRT hR b hb
    exact hmono _ _ _ _ hRT (hR b hb)
  · intro n t
    obtain ⟨T, hTR, hT, hQ⟩ := thin_finset t.stem.powerset (fun b R => Q n (s ∪ b) R)
      (fun b R T h => hmono n (s ∪ b) R T h) t.pool t.infinite_pool (by
        intro b hb R hR hRi
        apply hthin n (s ∪ b) R (hR.trans t.subset_base) hRi
        intro i hi j hj
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hs i hi j (t.subset_base (hR hj))
        · exact t.stem_below i ((Finset.mem_powerset.mp hb) hi) j (hR hj))
    exact ⟨T, hTR, hT, fun b hb => hQ b (Finset.mem_powerset.mpr hb)⟩

theorem image_Ici_infinite {m : ℕ → ℕ} (hm : StrictMono m) (n : ℕ) :
    (m '' Ici n).Infinite := by
  apply (infinite_range_of_injective (hm.comp
    (show StrictMono (fun k : ℕ => n + k) from fun _ _ h => Nat.add_lt_add_left h _)).injective).mono
  rintro _ ⟨i, rfl⟩
  exact ⟨n + i, by simp, rfl⟩

theorem ramsey_invariant_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : Finset ℕ → Set ℕ → Prop) (hinit : P ∅ L)
    (hmono : ∀ a R T, T ⊆ R → P a R → P a T)
    (hstep : ∀ a R, R ⊆ L → R.Infinite → Above a R → P a R →
      ∃ i ∈ R, ∃ T ⊆ R ∩ Ioi i, T.Infinite ∧ P (insert i a) T) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let State := {s : RamseyStage L // P s.stem s.pool}
  let s0 : State := ⟨{ stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
                        stem_below := by simp [Above] }, hinit⟩
  have advance (s : State) := hstep _ _ s.val.subset_base s.val.infinite_pool s.val.stem_below s.prop
  let p (s : State) := (advance s).choose
  have hp (s : State) : p s ∈ s.val.pool :=
    (advance s).choose_spec.1
  let r (s : State) := (advance s).choose_spec.2.choose
  have hr (s : State) : r s ⊆ s.val.pool ∩ Ioi (p s) ∧ (r s).Infinite ∧
      P (insert (p s) s.val.stem) (r s) :=
    (advance s).choose_spec.2.choose_spec
  let next (s : State) : State :=
    ⟨{ stem := insert (p s) s.val.stem
       pool := r s
       subset_base := fun _ hj => s.val.subset_base ((hr s).1 hj).1
       infinite_pool := (hr s).2.1
       stem_below := fun i hi _ hj => by
         rcases Finset.mem_insert.mp hi with rfl | hi
         · exact ((hr s).1 hj).2
         · exact s.val.stem_below i hi _ ((hr s).1 hj).1 }, (hr s).2.2⟩
  let S (n : ℕ) := next^[n] s0
  let m (n : ℕ) := p (S n)
  have hnext (n : ℕ) : S (n + 1) = next (S n) := Function.iterate_succ_apply' _ _ _
  have hpool (n : ℕ) : (S (n + 1)).val.pool = r (S n) := by rw [hnext]
  have hsub (n : ℕ) : (S (n + 1)).val.pool ⊆ (S n).val.pool := by
    rw [hpool]
    exact fun _ hj => ((hr (S n)).1 hj).1
  have hanti : Antitone (fun n => (S n).val.pool) := antitone_nat_of_succ_le hsub
  have hstem (n : ℕ) : (S n).val.stem = (Finset.range n).image m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hnext]
      change insert (m n) (S n).val.stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases heq : j = n
        · exact Or.inl (congrArg m heq)
        · exact Or.inr ⟨j, by omega, rfl⟩
  refine ⟨m, strictMono_nat_of_lt_succ (fun n => ?_), ?_, fun n => ?_⟩
  · have hh := hp (S (n + 1))
    rw [hpool] at hh
    exact ((hr (S n)).1 hh).2
  · rintro _ ⟨n, rfl⟩
    exact (S n).val.subset_base (hp _)
  · rw [← hstem]
    apply hmono _ _ _ _ (S n).prop
    rintro _ ⟨j, hj, rfl⟩
    exact hanti hj (hp (S j))

theorem strictMono_agree_of_range_below {x y : Increasing} {B : ℕ}
    (h : ∀ i < B, i ∈ range x.val ↔ i ∈ range y.val) :
    ∀ k, x.val k < B → y.val k = x.val k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := (h (y.val k) (hlt.trans hk)).mpr (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := x.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (y.property.injective (hey.trans hj))
    · have hm := (h (x.val k) hk).mp (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := y.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (x.property.injective (hey.symm.trans hj))

/-- A finite cut of a fused reservoir fixes every selected label below that cut. -/
theorem ramsey_neighborhood_cut {s : Finset ℕ} {m : ℕ → ℕ} (hm : StrictMono m)
    {x : Increasing} (hx : x ∈ ramseyNeighborhood s (range m)) (n : ℕ) :
    ∃ a ⊆ (Finset.range n).image m,
      x ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n) ∧
      ∀ y ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n),
        ∀ k, x.val k < m n → y.val k = x.val k := by
  classical
  let a := ((Finset.range n).image m).filter (· ∈ range x.val)
  refine ⟨a, Finset.filter_subset _ _, ?_, ?_⟩
  · constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hx.1 hi
      · exact (Finset.mem_filter.mp hi).2
    · intro i hi
      rcases hx.2 hi with hi | ⟨j, rfl⟩
      · exact Or.inl (Finset.mem_union_left _ hi)
      · by_cases hj : j < n
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hi⟩))
        · exact Or.inr ⟨j, Nat.le_of_not_lt hj, rfl⟩
  · intro y hy
    apply strictMono_agree_of_range_below
    intro i hi
    constructor
    · intro hxi
      apply hy.1
      rcases hx.2 hxi with hsi | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ hsi
      · have hj := hm.lt_iff_lt.mp hi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hxi⟩)
    · intro hyi
      rcases hy.2 hyi with hui | ⟨j, hj, rfl⟩
      · rcases Finset.mem_union.mp hui with hsi | hai
        · exact hx.1 hsi
        · exact (Finset.mem_filter.mp hai).2
      · exact ((not_lt_of_ge (hm.monotone hj)) hi).elim

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.RamseyBasics

-- BEGIN COMPLETE MODULE HypersmoothProof.GalvinPrikry
section
                                    

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

def CompletelyRamsey (C : Set Increasing) : Prop :=
  ∀ (s : Finset ℕ) (L : Set ℕ), L.Infinite → Above s L →
    ∃ M ⊆ L, M.Infinite ∧
      (ramseyNeighborhood s M ⊆ C ∨ ramseyNeighborhood s M ⊆ Cᶜ)

def Rejects (C : Set Increasing) (s : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ M ⊆ L, M.Infinite → ¬ ramseyNeighborhood s M ⊆ C

theorem Rejects.mono {C : Set Increasing} {s : Finset ℕ} {L M : Set ℕ}
    (hr : Rejects C s L) (hML : M ⊆ L) : Rejects C s M :=
  fun T hTM => hr T (hTM.trans hML)

theorem resolve_accept_or_reject (C : Set Increasing) (s : Finset ℕ) (L : Set ℕ)
    (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧ (ramseyNeighborhood s M ⊆ C ∨ Rejects C s M) := by
  classical
  by_cases hr : Rejects C s L
  · exact ⟨L, subset_rfl, hL, Or.inr hr⟩
  · simp only [Rejects, not_forall, not_not, exists_prop] at hr
    obtain ⟨M, hML, hM, ha⟩ := hr
    exact ⟨M, hML, hM, Or.inl ha⟩

/-- Rejection propagates to each one-point extension on a common thinned tail. -/
theorem reject_successors {C : Set Increasing} {s : Finset ℕ} {L : Set ℕ}
    (hL : L.Infinite) (hr : Rejects C s L) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ i ∈ M, Rejects C (insert i s) (M ∩ Ioi i) := by
  classical
  let P (n : ℕ) (a : Finset ℕ) (R : Set ℕ) :=
    ∀ i ∈ a, ramseyNeighborhood (insert i s) R ⊆ C ∨ Rejects C (insert i s) R
  obtain ⟨m, hm, hmL, hp⟩ := ramsey_fusion L hL P
    (fun n a R T h hR i hi => (hR i hi).imp
      (fun ha => (ramseyNeighborhood_mono _ h).trans ha) (fun hr => hr.mono h)) (by
    intro n t
    exact thin_finset t.stem
      (fun i R => ramseyNeighborhood (insert i s) R ⊆ C ∨ Rejects C (insert i s) R)
      (fun i R T h hh => hh.imp
        (fun ha => (ramseyNeighborhood_mono _ h).trans ha) (fun hr => hr.mono h))
      t.pool t.infinite_pool (fun i _ R _ hR => resolve_accept_or_reject C (insert i s) R hR))
  have hdecision (j : ℕ) :
      ramseyNeighborhood (insert (m j) s) (m '' Ici (j + 1)) ⊆ C ∨
      Rejects C (insert (m j) s) (m '' Ici (j + 1)) :=
    hp (j + 1) (m j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
  let A := {j | ramseyNeighborhood (insert (m j) s) (m '' Ici (j + 1)) ⊆ C}
  have hA : A.Finite := by
    by_contra hA
    have hAi : A.Infinite := hA
    apply hr (m '' A) (image_subset_range _ _ |>.trans hmL) (hAi.image hm.injective.injOn)
    intro x hx
    have hex : ∃ i, i ∈ range x.val ∧ i ∉ s := by
      by_contra hh
      apply infinite_range_increasing x
      apply (s.finite_toSet).subset
      intro z hz
      by_contra hs
      exact hh ⟨z, hz, hs⟩
    let i := Nat.find hex
    have hi : i ∈ range x.val ∧ i ∉ s := Nat.find_spec hex
    obtain ⟨j, hj, hij⟩ : i ∈ m '' A := (hx.2 hi.1).resolve_left hi.2
    apply hj
    constructor
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact hij ▸ hi.1
      · exact hx.1 hvs
    · intro v hv
      by_cases hs : v ∈ s
      · exact Or.inl (Finset.mem_insert_of_mem hs)
      · obtain ⟨k, hk, rfl⟩ : v ∈ m '' A := (hx.2 hv).resolve_left hs
        have hle : i ≤ m k := Nat.find_min' hex ⟨hv, hs⟩
        rw [← hij] at hle
        by_cases hjk : j = k
        · subst k
          exact Or.inl (Finset.mem_insert_self _ _)
        · have hlt : j < k := by
            have hjle := hm.le_iff_le.mp hle
            omega
          exact Or.inr ⟨k, hlt, rfl⟩
  have hAc : Aᶜ.Infinite := by
    have he : univ \ A = Aᶜ := by ext i; simp
    rw [← he]
    exact infinite_univ.diff hA
  refine ⟨m '' Aᶜ, (image_subset_range _ _).trans hmL,
    hAc.image hm.injective.injOn, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hjr := (hdecision j).resolve_left hj
  apply hjr.mono
  rintro k ⟨⟨l, _, rfl⟩, hlt⟩
  exact ⟨l, hm.lt_iff_lt.mp hlt, rfl⟩

theorem increasing_open_prefix {C : Set Increasing} (hC : IsOpen C) {x : Increasing}
    (hx : x ∈ C) :
    ∃ n : ℕ, ∀ y : Increasing, (∀ k < n, y.val k = x.val k) → y ∈ C := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hC
  obtain ⟨W, ⟨z, n, rfl⟩, hxW, hWU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hx hU
  exact ⟨n, fun y hy => hWU (PiNat.mem_cylinder_iff.mpr (fun k hk =>
    (hy k hk).trans (PiNat.mem_cylinder_iff.mp hxW k hk)))⟩

theorem completelyRamsey_of_isOpen {C : Set Increasing} (hC : IsOpen C) :
    CompletelyRamsey C := by
  classical
  intro s L hL hsL
  obtain ⟨R, hRL, hR, hRdec⟩ := resolve_accept_or_reject C s L hL
  rcases hRdec with hacc | hrej
  · exact ⟨R, hRL, hR, Or.inl hacc⟩
  let P (a : Finset ℕ) (M : Set ℕ) := ∀ b ⊆ a, Rejects C (s ∪ b) M
  obtain ⟨m, hm, hmR, hp⟩ := ramsey_invariant_fusion R hR P
    (by simpa [P] using hrej)
    (fun a M T hM hP b hb => (hP b hb).mono hM) (by
    intro a M hMR hM _ hP
    let Q (b : Finset ℕ) (T : Set ℕ) :=
      ∀ i ∈ T, Rejects C (insert i (s ∪ b)) (T ∩ Ioi i)
    obtain ⟨T, hTM, hT, hQ⟩ := thin_finset a.powerset Q
      (fun b R T h hh i hi => (hh i (h hi)).mono (inter_subset_inter_left _ h))
      M hM (by
        intro b hb T hTM hT
        exact reject_successors hT ((hP b (Finset.mem_powerset.mp hb)).mono hTM))
    obtain ⟨i, hi⟩ := hT.nonempty
    refine ⟨i, hTM hi, T ∩ Ioi i, inter_subset_inter_left _ hTM,
      tail_infinite hT i, fun b hb => ?_⟩
    by_cases hib : i ∈ b
    · have herase : b.erase i ⊆ a := by
        intro j hj
        have hh := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (hb hh.2)).resolve_left hh.1
      have hq := hQ (b.erase i) (Finset.mem_powerset.mpr herase) i hi
      have he : insert i (s ∪ b.erase i) = s ∪ b := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        by_cases hj : j = i
        · subst j; simp [hib]
        · simp [hj]
      exact he ▸ hq
    · have hba : b ⊆ a := fun j hj =>
        (Finset.mem_insert.mp (hb hj)).resolve_left (fun he => hib (he ▸ hj))
      exact (hP b hba).mono (inter_subset_left.trans hTM))
  refine ⟨range m, hmR.trans hRL, infinite_range_of_injective hm.injective, Or.inr ?_⟩
  intro x hx hxC
  obtain ⟨n, hn⟩ := increasing_open_prefix hC hxC
  have hex : ∃ j, x.val n < m j := by
    have hge : ∀ i, i ≤ m i := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        have hlt : m i < m (i + 1) := hm (Nat.lt_succ_self i)
        change i + 1 ≤ m (i + 1)
        omega
    exact ⟨x.val n + 1, by have := hge (x.val n + 1); omega⟩
  obtain ⟨j, hj⟩ := hex
  obtain ⟨a, ha, hxa, hh⟩ := ramsey_neighborhood_cut hm hx j
  apply hp j a ha (m '' Ici j) subset_rfl (image_Ici_infinite hm j)
  intro y hy
  exact hn y (fun k hk => hh y hy k ((x.property hk).trans hj))

theorem CompletelyRamsey.compl {C : Set Increasing} (hC : CompletelyRamsey C) :
    CompletelyRamsey Cᶜ := by
  intro s L hL hsL
  obtain ⟨M, hML, hM, h⟩ := hC s L hL hsL
  exact ⟨M, hML, hM, by simpa only [compl_compl] using h.symm⟩

theorem increasing_index_le (x : Increasing) (k : ℕ) : k ≤ x.val k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : x.val k < x.val (k + 1) := x.property (Nat.lt_succ_self k)
    change k + 1 ≤ x.val (k + 1)
    omega

theorem range_below_of_prefix {x y : Increasing} {B i : ℕ}
    (h : ∀ k < B, y.val k = x.val k) (hi : i < B) :
    i ∈ range y.val ↔ i ∈ range x.val := by
  constructor
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le y k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).symm.trans hk⟩
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le x k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).trans hk⟩

theorem ramsey_cut_transfer {s a : Finset ℕ} {m : ℕ → ℕ} {n : ℕ}
    (hm : StrictMono m) (ha : a ⊆ (Finset.range n).image m)
    {x y : Increasing} (hx : x ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n))
    (hy : y ∈ ramseyNeighborhood s (range m))
    (h : ∀ k < m n, y.val k = x.val k) :
    y ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n) := by
  constructor
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hy.1 hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (ha hi)
      apply (range_below_of_prefix h (hm (Finset.mem_range.mp hj))).mpr
      exact hx.1 (Finset.mem_union_right _ hi)
  · intro i hi
    rcases hy.2 hi with hsi | ⟨j, rfl⟩
    · exact Or.inl (Finset.mem_union_left _ hsi)
    · by_cases hj : j < n
      · rcases hx.2 ((range_below_of_prefix h (hm hj)).mp hi) with hs | ⟨k, hk, he⟩
        · exact Or.inl hs
        · have hh : k = j := hm.injective he
          subst k
          exact (not_lt_of_ge hk hj).elim
      · exact Or.inr ⟨j, Nat.le_of_not_lt hj, rfl⟩

/-- One fusion makes each of countably many completely Ramsey sets depend on a finite cut. -/
theorem ramsey_read_sets (C : ℕ → Set Increasing) (hC : ∀ n, CompletelyRamsey (C n))
    (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hs : Above s L) :
    ∃ M ⊆ L, M.Infinite ∧
      ∀ n, ∃ len : ℕ, ∀ x ∈ ramseyNeighborhood s M, ∀ y ∈ ramseyNeighborhood s M,
        (∀ k < len, y.val k = x.val k) → (x ∈ C n ↔ y ∈ C n) := by
  let Q (n : ℕ) (a : Finset ℕ) (R : Set ℕ) :=
    ramseyNeighborhood a R ⊆ C n ∨ ramseyNeighborhood a R ⊆ (C n)ᶜ
  obtain ⟨m, hm, hmL, hp⟩ := ramsey_fusion_all_stems L hL s Q
    (fun n a R T h hh => hh.imp (fun hc => (ramseyNeighborhood_mono _ h).trans hc)
      (fun hc => (ramseyNeighborhood_mono _ h).trans hc))
    (fun n a R _ hR ha => hC n a R hR ha) hs
  refine ⟨range m, hmL, infinite_range_of_injective hm.injective, fun n => ⟨m n, ?_⟩⟩
  intro x hx y hy h
  obtain ⟨a, ha, hxa, _⟩ := ramsey_neighborhood_cut hm hx n
  have hya := ramsey_cut_transfer hm ha hxa hy h
  rcases hp n a ha with hpos | hneg
  · exact iff_of_true (hpos hxa) (hpos hya)
  · exact iff_of_false (hneg hxa) (hneg hya)

theorem subtype_isOpen_of_prefix {N : Set Increasing} {A : Set N}
    (h : ∀ x ∈ A, ∃ n : ℕ, ∀ y : N, (∀ k < n, y.val.val k = x.val.val k) → y ∈ A) :
    IsOpen A := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  let base : N → (ℕ → ℕ) := fun y => y.val.val
  have hb : Continuous base := continuous_subtype_val.comp continuous_subtype_val
  have ho : IsOpen (base ⁻¹' PiNat.cylinder x.val.val n) :=
    (PiNat.isOpen_cylinder (fun _ => ℕ) _ _).preimage hb
  apply Filter.mem_of_superset (ho.mem_nhds (PiNat.self_mem_cylinder _ _))
  intro y hy
  exact hn y (PiNat.mem_cylinder_iff.mp hy)

theorem completelyRamsey_iUnion (C : ℕ → Set Increasing)
    (hC : ∀ n, CompletelyRamsey (C n)) : CompletelyRamsey (⋃ n, C n) := by
  intro s L hL hs
  obtain ⟨M, hML, hM, hm⟩ := ramsey_read_sets C hC s L hL hs
  let N := ramseyNeighborhood s M
  let A : Set N := {x | x.val ∈ ⋃ n, C n}
  have hAo : IsOpen A := by
    apply subtype_isOpen_of_prefix
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := hm i
    exact ⟨n, fun y hy => Set.mem_iUnion.mpr ⟨i, (hn x x.prop y y.prop hy).mp hi⟩⟩
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp hAo
  obtain ⟨M', hM'M, hM', hdec⟩ := completelyRamsey_of_isOpen hU s M hM (hs.mono hML)
  refine ⟨M', hM'M.trans hML, hM', hdec.imp ?_ ?_⟩
  · intro hh x hx
    let y : N := ⟨x, ramseyNeighborhood_mono s hM'M hx⟩
    have hy : y ∈ Subtype.val ⁻¹' U := hh hx
    simpa only [he] using hy
  · intro hh x hx hxC
    let y : N := ⟨x, ramseyNeighborhood_mono s hM'M hx⟩
    have hy : y ∈ A := hxC
    rw [← he] at hy
    exact hh hx hy

/-- The Galvin–Prikry theorem for the space of increasing natural sequences. -/
theorem galvinPrikry {C : Set Increasing} (hC : MeasurableSet C) :
    CompletelyRamsey C := by
  rw [BorelSpace.measurable_eq (α := Increasing)] at hC
  exact MeasurableSpace.generateFrom_induction {U : Set Increasing | IsOpen U}
    (fun S _ => CompletelyRamsey S)
    (fun _ hU _ => completelyRamsey_of_isOpen hU)
    (completelyRamsey_of_isOpen isOpen_empty)
    (fun _ _ h => h.compl)
    (fun S _ h => completelyRamsey_iUnion S h) C hC

def RamseyCone (L : Set ℕ) : Set Increasing := {x | range x.val ⊆ L}

theorem isClosed_ramseyCone (L : Set ℕ) : IsClosed (RamseyCone L) := by
  have he : RamseyCone L = ⋂ k : ℕ, (fun x : Increasing => x.val k) ⁻¹' L := by
    ext x
    simp [RamseyCone, range_subset_iff]
  rw [he]
  exact isClosed_iInter fun k =>
    (isClosed_discrete _).preimage ((continuous_apply k).comp continuous_subtype_val)

theorem ramseyNeighborhood_empty (L : Set ℕ) :
    ramseyNeighborhood ∅ L = RamseyCone L := by
  ext x
  simp [RamseyCone, ramseyNeighborhood]

theorem ramsey_read_borel_sets {J : Type*} [Countable J] (C : J → Set Increasing)
    (hC : ∀ i, MeasurableSet (C i)) (L : Set ℕ) (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧
      ∀ i, ∃ len : ℕ, ∀ x ∈ RamseyCone M, ∀ y ∈ RamseyCone M,
        (∀ k < len, y.val k = x.val k) → (x ∈ C i ↔ y ∈ C i) := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨L, subset_rfl, hL, fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat J
    obtain ⟨M, hML, hM, he⟩ := ramsey_read_sets (C ∘ f)
      (fun i => galvinPrikry (hC (f i))) ∅ L hL (by simp [Above])
    rw [ramseyNeighborhood_empty] at he
    exact ⟨M, hML, hM, fun i => by obtain ⟨j, rfl⟩ := hf i; exact he j⟩

theorem continuous_of_prefix_locally {Y : Type*} [TopologicalSpace Y] {N : Set Increasing}
    (f : N → Y)
    (hf : ∀ x, ∃ n : ℕ, ∀ y : N, (∀ k < n, y.val.val k = x.val.val k) → f y = f x) :
    Continuous f := by
  apply continuous_def.mpr
  intro A _
  apply subtype_isOpen_of_prefix
  intro x hx
  obtain ⟨n, hn⟩ := hf x
  exact ⟨n, fun y hy => show f y ∈ A from hn y hy ▸ hx⟩

/-- Borel Cantor-valued maps are simultaneously continuous on a closed Ramsey cone. -/
theorem exists_continuousOn_ramseyCone (q : ℕ → Increasing → ℕ → Bool)
    (hq : ∀ n, Measurable (q n)) (L : Set ℕ) (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ n, Continuous (fun x : RamseyCone M => q n x.val) := by
  let C : ℕ × ℕ → Set Increasing := fun ik => {x | q ik.1 x ik.2 = true}
  have hc (ik : ℕ × ℕ) : MeasurableSet (C ik) :=
    ((measurable_pi_apply ik.2).comp (hq ik.1)) (measurableSet_singleton true)
  obtain ⟨M, hML, hM, hcut⟩ := ramsey_read_borel_sets C hc L hL
  refine ⟨M, hML, hM, fun n => continuous_pi fun k => ?_⟩
  apply continuous_of_prefix_locally
  intro x
  obtain ⟨len, hlen⟩ := hcut (n, k)
  refine ⟨len, fun y hy => ?_⟩
  have he : q n x.val k = true ↔ q n y.val k = true := hlen x x.prop y y.prop hy
  cases hx : q n x.val k <;> cases hy : q n y.val k <;> simp_all

theorem ramsey_read_relative_sets {J : Type*} [Countable J] (R : Set ℕ) (hR : R.Infinite)
    (C : J → Set (RamseyCone R)) (hC : ∀ i, MeasurableSet (C i)) :
    ∃ M ⊆ R, M.Infinite ∧
      ∀ i, ∃ len : ℕ, ∀ x y : RamseyCone R, x.val ∈ RamseyCone M →
        y.val ∈ RamseyCone M → (∀ k < len, y.val.val k = x.val.val k) →
        (x ∈ C i ↔ y ∈ C i) := by
  let D (i : J) : Set Increasing := Subtype.val '' C i
  have hd (i : J) : MeasurableSet (D i) :=
    (MeasurableEmbedding.subtype_coe (isClosed_ramseyCone R).measurableSet).measurableSet_image.mpr
      (hC i)
  obtain ⟨M, hMR, hM, h⟩ := ramsey_read_borel_sets D hd R hR
  refine ⟨M, hMR, hM, fun i => ?_⟩
  obtain ⟨len, hlen⟩ := h i
  refine ⟨len, fun x y hx hy hpre => ?_⟩
  have htest := hlen x hx y hy hpre
  simpa only [D, Subtype.coe_injective.mem_set_image] using htest

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.GalvinPrikry

-- BEGIN COMPLETE MODULE HypersmoothProof.Overlap
section
                              
                                
                              
                             
                                                    
                                     
                                          
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples

abbrev IncreasingWord (I : Finset ℕ) (r : ℕ) :=
  {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i ∈ I}

def Overlap {I : Finset ℕ} {r : ℕ} (u v : IncreasingWord I r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

namespace OverlapProof

def oriented {V : Type*} (R : V → V → Prop) (b : Bool) (x y : V) : Prop :=
  if b then R x y else R y x

inductive Walk {V : Type*} (R : V → V → Prop) : List Bool → V → V → Prop
  | nil (x : V) : Walk R [] x x
  | cons {b : Bool} {s : List Bool} {x y z : V} :
      oriented R b x y → Walk R s y z → Walk R (b :: s) x z

variable {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}

theorem Walk.append {s t : List Bool} {x y z : V} (h : Walk R s x y)
    (k : Walk R t y z) : Walk R (s ++ t) x z := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

def inverse (s : List Bool) : List Bool := s.reverse.map (! ·)

theorem Walk.reverse {s : List Bool} {x y : V} (h : Walk R s x y) :
    Walk R (inverse s) y x := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    simp only [inverse, List.reverse_cons, List.map_append, List.map_singleton]
    apply ih.append
    exact .cons (by cases b <;> simpa [oriented] using he) (.nil x)

theorem Walk.map {s : List Bool} {x y : V} (h : Walk R s x y) (f : V → W)
    (hf : ∀ a b, R a b → S (f a) (f b)) : Walk S s (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    apply Walk.cons _ ih
    cases b <;> exact hf _ _ he

theorem Walk.finiteSupport {s : List Bool} {x y : V} (h : Walk R s x y) :
    ∃ (P : Finset V) (hx : x ∈ P) (hy : y ∈ P),
      Walk (fun a b : P => R a.val b.val) s ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  induction h with
  | nil x =>
    exact ⟨{x},by simp,by simp,.nil _⟩
  | @cons b s x y z he h ih =>
    obtain ⟨P,hy,hz,hP⟩ := ih
    let Q := insert x P
    have incl : P ⊆ Q := Finset.subset_insert x P
    let f : P → Q := fun u => ⟨u.val,incl u.property⟩
    have hx : x ∈ Q := Finset.mem_insert_self x P
    have he' : oriented (fun a b : Q => R a.val b.val) b ⟨x,hx⟩ (f ⟨y,hy⟩) := by
      cases b <;> exact he
    exact ⟨Q,hx,incl hz,.cons he' (hP.map f (fun _ _ h => h))⟩

theorem Walk.eq_of_nil {x y : V} (h : Walk R [] x y) : x = y := by
  cases h
  rfl

theorem Walk.exists_middle {b : Bool} {s : List Bool} {x y : V}
    (h : Walk R (b :: s) x y) : ∃ z, oriented R b x z ∧ Walk R s z y := by
  cases h with
  | cons he hw => exact ⟨_,he,hw⟩

def copies (s : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => s ++ copies s n

theorem Walk.repeat {s : List Bool} {x : V} (h : Walk R s x x) (n : ℕ) :
    Walk R (copies s n) x x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact h.append ih

def step (b : Bool) : ℤ := if b then 1 else -1
def total (s : List Bool) : ℤ := (s.map step).sum

theorem total_append (s t : List Bool) : total (s ++ t) = total s + total t := by
  simp [total, List.sum_append]

theorem total_inverse (s : List Bool) : total (inverse s) = -total s := by
  induction s with
  | nil => simp [total, inverse]
  | cons b s ih =>
    have he : inverse (b :: s) = inverse s ++ [!b] := by simp [inverse]
    rw [he, total_append, ih]
    cases b <;> simp [total,step]

theorem total_copies (s : List Bool) (n : ℕ) : total (copies s n) = n * total s := by
  induction n with
  | zero => simp [copies,total]
  | succ n ih => simp [copies,total_append,ih,Int.natCast_succ,Int.add_mul,Int.add_comm]

theorem total_mod_two (s : List Bool) : total s % 2 = (s.length : ℤ) % 2 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (step b + total s) % 2 = ((s.length : ℤ) + 1) % 2
    cases b <;> simp [step] <;> omega

def extendSigns (s : List Bool) (r : ℕ) : List Bool :=
  copies s (r+1) ++ copies (inverse s) r

theorem total_extendSigns (s : List Bool) (r : ℕ) (hs : total s = 1) :
    total (extendSigns s r) = 1 := by
  simp [extendSigns,total_append,total_copies,total_inverse,hs]

def schedule (r : ℕ → ℕ) : ℕ → List Bool
  | 0 => [true]
  | n+1 => extendSigns (schedule r n) (r n)

theorem total_schedule (r : ℕ → ℕ) (n : ℕ) : total (schedule r n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact total_extendSigns _ _ ih

theorem Walk.extend {s : List Bool} {x : V} (h : Walk R s x x) (r : ℕ) :
    Walk R (extendSigns s r) x x :=
  (h.repeat (r+1)).append (h.reverse.repeat r)

theorem Walk.later (r : ℕ → ℕ) {j m : ℕ} (hjm : j ≤ m) {x : V}
    (h : Walk R (schedule r j) x x) : Walk R (schedule r m) x x := by
  induction hjm with
  | refl => exact h
  | @step n _ ih => exact ih.extend (r n)

abbrev IntWord (r : ℕ) := {u : Fin r → ℤ // StrictMono u}

def intOverlap {r : ℕ} (u v : IntWord r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

def window {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) : IntWord r :=
  ⟨fun i => L (p + i.val), fun i j hij => hL (by
    have hi : i.val < j.val := hij
    omega)⟩

theorem window_succ {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) :
    intOverlap (window (r := r) L hL p) (window L hL (p+1)) := by
  constructor
  · intro i j hij
    change L (p + j.val) = L (p + 1 + i.val)
    congr 1
    omega
  · intro i _
    apply hL
    change p + (i.val : ℤ) < p + 1 + i.val
    omega

theorem window_walk {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (s : List Bool) (p : ℤ) :
    Walk (intOverlap (r := r)) s (window L hL p) (window L hL (p + total s)) := by
  induction s generalizing p with
  | nil => simpa [total] using Walk.nil (R := intOverlap) (window (r := r) L hL p)
  | cons b s ih =>
    have he : oriented (intOverlap (r := r)) b (window L hL p) (window L hL (p+step b)) := by
      cases b
      · simpa [oriented,step] using (window_succ (r := r) L hL (p-1))
      · simpa [oriented,step] using (window_succ (r := r) L hL p)
    have hsum : p + step b + total s = p + total (b :: s) := by simp [total]; omega
    rw [← hsum]
    exact Walk.cons he (ih (p+step b))

def shiftedLetters (r : ℕ) (z : ℤ) : ℤ := if z < (r : ℤ)+1 then z-1 else z

theorem strictMono_shiftedLetters (r : ℕ) : StrictMono (shiftedLetters r) := by
  intro x y hxy
  unfold shiftedLetters
  split <;> split <;> omega

theorem new_int_walk (s : List Bool) (r : ℕ) (hs : total s = 1) :
    ∃ x : IntWord r, Walk intOverlap (extendSigns s r) x x := by
  let start : IntWord r := window id strictMono_id 0
  let L := shiftedLetters r
  let hL := strictMono_shiftedLetters r
  have hp : (0 : ℤ) + total (copies s (r+1)) = (r : ℤ)+1 := by simp [total_copies,hs]
  have hq : (r : ℤ)+1 + total (copies (inverse s) r) = 1 := by
    simp [total_copies,total_inverse,hs]
  have switch : window (r := r) id strictMono_id ((r:ℤ)+1) = window L hL ((r:ℤ)+1) := by
    apply Subtype.ext
    funext i
    change (r : ℤ)+1 + i.val = shiftedLetters r ((r : ℤ)+1+i.val)
    unfold shiftedLetters
    rw [if_neg (by omega)]
  have finish : window (r := r) L hL 1 = start := by
    apply Subtype.ext
    funext i
    change shiftedLetters r (1+i.val) = (0:ℤ)+i.val
    unfold shiftedLetters
    rw [if_pos (by have := i.isLt; omega)]
    omega
  have h₁ := window_walk (r := r) id strictMono_id (copies s (r+1)) 0
  have h₂ := window_walk (r := r) L hL (copies (inverse s) r) ((r:ℤ)+1)
  rw [hp,switch] at h₁
  rw [hq,finish] at h₂
  exact ⟨start,h₁.append h₂⟩

theorem increasing_in_reservoir (L : Set ℕ) (hL : L.Infinite) (bound : ℕ) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ n, e n ∈ L ∧ bound < e n := by
  classical
  choose next hn hlt using hL.exists_gt
  let e : ℕ → ℕ := fun n => (next^[n+1]) bound
  have estep (n : ℕ) : e (n+1) = next (e n) := by simp [e, Function.iterate_succ_apply']
  have hmono : StrictMono e := strictMono_nat_of_lt_succ (fun n => by rw [estep]; exact hlt _)
  refine ⟨e,hmono,fun n => ⟨?_,(hlt bound).trans_le (hmono.monotone (Nat.zero_le n))⟩⟩
  simpa [e, Function.iterate_succ_apply'] using hn ((next^[n]) bound)

theorem new_finite_walk (s : List Bool) (r bound : ℕ) (hs : total s = 1) (hr : 0 < r)
    (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : Finset ℕ, (∀ i ∈ I, i ∈ L ∧ bound < i) ∧
      ∃ x : IncreasingWord I r, Walk Overlap (extendSigns s r) x x := by
  classical
  obtain ⟨start,h⟩ := new_int_walk s r hs
  obtain ⟨P,hx,_,hw⟩ := h.finiteSupport
  let letters : Finset ℤ := P.biUnion (fun a => Finset.univ.image a.val)
  have in_letters (a : P) (i : Fin r) : a.val.val i ∈ letters :=
    Finset.mem_biUnion.mpr ⟨a.val,a.property,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hletters : letters.Nonempty := ⟨start.val ⟨0,hr⟩,in_letters ⟨start,hx⟩ ⟨0,hr⟩⟩
  let lo := letters.min' hletters
  obtain ⟨e,he,hE⟩ := increasing_in_reservoir L hL bound
  let φ (z : ℤ) := e (z-lo).toNat
  let I := letters.image φ
  have hφ {z w : ℤ} (hz : z ∈ letters) (hlt : z < w) : φ z < φ w := by
    have hlo : lo ≤ z := letters.min'_le z hz
    apply he
    omega
  let f (a : P) : IncreasingWord I r :=
    ⟨fun i => φ (a.val.val i),fun i j hij => hφ (in_letters a i) (a.val.property hij),
      fun i => Finset.mem_image_of_mem _ (in_letters a i)⟩
  refine ⟨I, ?_,f ⟨start,hx⟩,hw.map f ?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact hE _
  · intro a b hab
    exact ⟨fun i j hij => congrArg φ (hab.1 i j hij),
      fun i hi => hφ (in_letters a i) (hab.2 i hi)⟩

theorem exists_factor_walks (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      ∀ j, ∃ x : IncreasingWord (I j) (r j), Walk Overlap (schedule r (j+1)) x x := by
  classical
  have choices (j b : ℕ) := new_finite_walk (schedule r j) (r j) b (total_schedule r j) (hr j) L hL
  choose A hA roots walks using choices
  have ane (j b : ℕ) : (A j b).Nonempty :=
    ⟨(roots j b).val ⟨0,hr j⟩,(roots j b).property.2 ⟨0,hr j⟩⟩
  let bound : ℕ → ℕ := Nat.rec 0 (fun j b => (A j b).max' (ane j b))
  let I j := A j (bound j)
  have hupper {j i : ℕ} (h : i ∈ I j) : i ≤ bound (j+1) := (I j).le_max' i h
  have hbound (j : ℕ) : bound j < bound (j+1) :=
    (hA j (bound j) _ ((I j).max'_mem (ane j (bound j)))).2
  refine ⟨I,fun j _ hi => (hA j (bound j) _ hi).1, ?_,fun j => ⟨roots j (bound j),walks j (bound j)⟩⟩
  intro j k hjk i hi i' hi'
  exact ((hupper hi).trans ((strictMono_nat_of_lt_succ hbound).monotone hjk)).trans_lt
    (hA k (bound k) _ hi').2

theorem Walk.pi {J : Type*} {X : J → Type*} {R : ∀ j, X j → X j → Prop}
    {s : List Bool} {x y : ∀ j, X j} (h : ∀ j, Walk (R j) s (x j) (y j)) :
    Walk (fun a b => ∀ j, R j (a j) (b j)) s x y := by
  classical
  induction s generalizing x y with
  | nil =>
    have hxy : x = y := funext (fun j => (h j).eq_of_nil)
    subst y
    exact .nil _
  | cons b s ih =>
    have h' (j : J) : ∃ z : X j, oriented (R j) b (x j) z ∧ Walk (R j) s z (y j) :=
      (h j).exists_middle
    choose z he hw using h'
    apply Walk.cons ?_ (ih hw)
    cases b <;> exact he

theorem Walk.color_mod {s : List Bool} {x y : V} (walk : Walk R s x y)
    (c : V → Bool) (h : ∀ a b, R a b → c a ≠ c b) :
    ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 =
      (if c y then (1 : ℤ) else 0) % 2 := by
  induction walk with
  | nil => simp
  | @cons b s x y z he hw ih =>
    have hd : c x ≠ c y := by
      cases b
      · exact (h _ _ he).symm
      · exact h _ _ he
    change ((if c x then (1 : ℤ) else 0) + ((s.length : ℤ)+1)) % 2 = _
    change ((if c y then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at ih
    cases hx : c x <;> cases hy : c y <;> simp [hx,hy] at hd ih ⊢ <;> omega

theorem Walk.monochromatic {s : List Bool} {x : V} (walk : Walk R s x x)
    (hs : total s = 1) (c : V → Bool) : ∃ a b, R a b ∧ c a = c b := by
  classical
  by_contra! h
  have hpar := total_mod_two s
  rw [hs] at hpar
  have hh := walk.color_mod c h
  change ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at hh
  cases hx : c x <;> simp [hx] at hh <;> omega

end OverlapProof

open OverlapProof in
/-- Ordered finite alphabets with monochromatic synchronized overlap edges. -/
theorem exists_overlap_alphabets (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ)
    (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      (∀ j, Nonempty (IncreasingWord (I j) (r j))) ∧
      ∀ m : ℕ, 0 < m → ∀ c : (∀ j : Fin m, IncreasingWord (I j.val) (r j.val)) → Bool,
        ∃ u v, (∀ j, Overlap (u j) (v j)) ∧ c u = c v := by
  classical
  obtain ⟨I,hL,horder,hwalks⟩ := exists_factor_walks r hr L hL
  choose x hx using hwalks
  refine ⟨I,hL,horder,fun j => ⟨x j⟩,fun m _ c => ?_⟩
  have h (j : Fin m) := (hx j.val).later r (Nat.succ_le_of_lt j.isLt)
  exact (Walk.pi h).monochromatic (total_schedule r m) c

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.Overlap

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarBlocks
section
                                    
                               
                                      
                                           

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

theorem siteIndex_lt_diagonalStart_iff (v : ℕ × ℕ) (n : ℕ) :
    siteIndex v < diagonalStart n ↔ v.1 + v.2 < n := by
  rw [← show siteIndex (n,0) = diagonalStart n by simp [siteIndex], siteIndex_lt_iff]
  simp

theorem siteIndex_siteEquiv_symm (k : ℕ) : siteIndex (siteEquiv.symm k) = k :=
  siteEquiv.apply_symm_apply k

def dropIncreasing (n : ℕ) (x : Increasing) : Increasing :=
  ⟨fun k => x.val (n+k), fun _ _ h => x.property (Nat.add_lt_add_left h _)⟩

def prependIncreasing (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, ∀ j, x.val i < y.val j) : Increasing :=
  ⟨fun k => if k < n then x.val k else y.val (k-n), by
    intro i j hij
    by_cases hj : j < n
    · simp [if_pos (hij.trans hj), if_pos hj, x.property hij]
    · by_cases hi : i < n
      · simpa [hi, hj] using h i hi (j-n)
      · simp only [if_neg hi, if_neg hj]
        exact y.property (show i-n < j-n by omega)⟩

theorem prependIncreasing_prefix (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) (hk : k < n) : (prependIncreasing n x y h).val k = x.val k := by
  simp [prependIncreasing, hk]

theorem prependIncreasing_tail (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) : (prependIncreasing n x y h).val (n+k) = y.val k := by
  simp [prependIncreasing]

theorem prependIncreasing_continuous (n : ℕ) (x : Increasing) {L : Set ℕ}
    (h : ∀ i < n, ∀ j ∈ L, x.val i < j) :
    Continuous (fun y : RamseyCone L => prependIncreasing n x y.val
      (fun i hi j => h i hi _ (y.property (mem_range_self j)))) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  by_cases hk : k < n
  · simpa [prependIncreasing, hk] using (continuous_const : Continuous (fun _ : RamseyCone L => x.val k))
  · simpa [prependIncreasing, hk] using
      ((continuous_apply (k-n)).comp (continuous_subtype_val.comp continuous_subtype_val) :
        Continuous (fun y : RamseyCone L => y.val.val (k-n)))

theorem prependIncreasing_cone {L R : Set ℕ} (n : ℕ) (x : RamseyCone L)
    (hRL : R ⊆ L) (h : ∀ i < n, ∀ j ∈ R, x.val.val i < j) :
    ∃ f : RamseyCone R → RamseyCone L, Continuous f ∧
      ∀ y, (f y).val = prependIncreasing n x.val y.val
        (fun i hi j => h i hi _ (y.property (mem_range_self j))) := by
  let g (y : RamseyCone R) :=
    prependIncreasing n x.val y.val (fun i hi j => h i hi _ (y.property (mem_range_self j)))
  have hg (y : RamseyCone R) : g y ∈ RamseyCone L := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < n
    · simpa [g, prependIncreasing, hk] using x.property (mem_range_self k)
    · simpa [g, prependIncreasing, hk] using hRL (y.property (mem_range_self (k-n)))
  exact ⟨fun y => ⟨g y, hg y⟩, (prependIncreasing_continuous n x.val h).subtype_mk _,
    fun _ => rfl⟩

theorem prepend_drop_of_prefix (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, x.val i = y.val i) :
    prependIncreasing n x (dropIncreasing n y)
      (fun i hi j => (h i hi) ▸ y.property (show i < n+j by omega)) = y := by
  apply Subtype.ext
  funext k
  by_cases hk : k < n
  · exact (prependIncreasing_prefix _ _ _ _ _ hk).trans (h k hk)
  · have he : n + (k-n) = k := by omega
    simp [prependIncreasing, dropIncreasing, hk, he]

section BlockProduct

variable (n : ℕ) (I : ℕ → Finset ℕ)

/-- The increasing word of the jth shell after the stem. -/
abbrev BlockWord (j : ℕ) := IncreasingWord (I j) (n+j+1)

abbrev BlockProduct := ∀ j : ℕ, BlockWord n I j

instance (j : ℕ) : Finite (BlockWord n I j) := by
  let f (u : BlockWord n I j) (k : Fin (n+j+1)) : ↥(I j) :=
    ⟨u.val k, u.property.2 k⟩
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  funext k
  exact congrArg Subtype.val (congrFun huv k)

noncomputable def blockSite (k : ℕ) : ℕ × ℕ :=
  siteEquiv.symm (diagonalStart n + k)

theorem blockSite_sum_ge (k : ℕ) : n ≤ (blockSite n k).1 + (blockSite n k).2 := by
  by_contra! h
  have hh := (siteIndex_lt_diagonalStart_iff (blockSite n k) n).mpr h
  rw [blockSite, siteIndex_siteEquiv_symm] at hh
  omega

noncomputable def blockNumber (k : ℕ) : ℕ :=
  (blockSite n k).1 + (blockSite n k).2 - n

noncomputable def blockColumn (k : ℕ) : Fin (n + blockNumber n k + 1) :=
  ⟨(blockSite n k).2, by
    have h := blockSite_sum_ge n k
    unfold blockNumber
    omega⟩

noncomputable def blocksVal (w : BlockProduct n I) (k : ℕ) : ℕ :=
  (w (blockNumber n k)).val (blockColumn n k)

theorem blocksVal_mem (w : BlockProduct n I) (k : ℕ) :
    blocksVal n I w k ∈ I (blockNumber n k) :=
  (w (blockNumber n k)).property.2 _

theorem blockNumber_lt_iff (k m : ℕ) :
    blockNumber n k < m ↔ diagonalStart n + k < diagonalStart (n+m) := by
  rw [← siteIndex_siteEquiv_symm (diagonalStart n+k), siteIndex_lt_diagonalStart_iff]
  have h := blockSite_sum_ge n k
  change blockNumber n k < m ↔ (blockSite n k).1 + (blockSite n k).2 < n+m
  unfold blockNumber
  omega

theorem block_eval_eq (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val = b.val) :
    (w j).val a = (w k).val b := by
  subst k
  exact congrArg _ (Fin.ext hab)

theorem block_eval_lt (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val < b.val) :
    (w j).val a < (w k).val b := by
  subst k
  exact (w j).property.1 hab

theorem blocksVal_on_shell (w : BlockProduct n I) (j i : ℕ) (hi : i < n+j+1) :
    blocksVal n I w (diagonalStart (n+j) + i - diagonalStart n) = (w j).val ⟨i, hi⟩ := by
  let v : ℕ×ℕ := (n+j-i,i)
  have hv0 : v.1 + v.2 = n+j := by dsimp [v]; omega
  have hstart : diagonalStart n ≤ diagonalStart (n+j) + i :=
    le_trans (diagonalStart_strictMono.monotone (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hv : siteIndex v = diagonalStart (n+j)+i := by unfold siteIndex; rw [hv0]
  let k := diagonalStart (n+j) + i - diagonalStart n
  have hs : blockSite n k = v := by
    apply siteIndex_injective
    rw [blockSite, siteIndex_siteEquiv_symm, hv]
    dsimp [k]
    omega
  have hj : blockNumber n k = j := by unfold blockNumber; rw [hs, hv0]; omega
  change (w (blockNumber n k)).val (blockColumn n k) = (w j).val ⟨i, hi⟩
  exact block_eval_eq n I w hj (congrArg Prod.snd hs)

theorem blocksVal_strictMono
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    StrictMono (blocksVal n I w) := by
  intro k l hkl
  have hsite : siteIndex (blockSite n k) < siteIndex (blockSite n l) := by
    simp only [blockSite, siteIndex_siteEquiv_symm]
    omega
  rcases siteIndex_lt_iff.mp hsite with hs | ⟨hs, hcol⟩
  · have h1 := blockSite_sum_ge n k
    have h2 := blockSite_sum_ge n l
    have hl : blockNumber n k < blockNumber n l := by unfold blockNumber; omega
    exact hI _ _ hl _ (blocksVal_mem _ _ _ _) _ (blocksVal_mem _ _ _ _)
  · have he : blockNumber n k = blockNumber n l := by unfold blockNumber; rw [hs]
    exact block_eval_lt n I w he hcol

noncomputable def blockTail
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    Increasing := ⟨blocksVal n I w, blocksVal_strictMono n I hI w⟩

theorem blockTail_continuous
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) :
    Continuous (blockTail n I hI) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact ((continuous_apply (blockColumn n k)).comp continuous_subtype_val).comp (continuous_apply _)

end BlockProduct

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarBlocks

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesBoxes
section
                                   
                                    
                               

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem shellWords_injective (x y : Increasing)
    (h : ∀ n, shellWord x n = shellWord y n) : x = y := by
  apply planarLabel_injective
  funext p
  obtain ⟨i,j⟩ := p
  rw [← shellWord_eq_at (x := x) i j, ← shellWord_eq_at (x := y) i j, h]

abbrev SlideBoxProduct {k : ℕ} (I : SlideAlphabets k) :=
  ∀ (n : ℕ) (j : Fin k), BlockWord 0 (fun m => I m j) n

theorem shellOrder {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (j : Fin k) :
    ∀ n m, n < m → ∀ x ∈ I n j, ∀ y ∈ I m j, x < y :=
  fun n m h => hI.2 n m j j (Or.inl h)

noncomputable def slideBoxDecode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) : TesterSpace k :=
  fun j => blockTail 0 (fun n => I n j) (shellOrder hI j) (fun n => words n j)

theorem slideBoxDecode_shell {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) (n : ℕ)
    (j : Fin k) (q : Fin (n+1)) :
    shellWord (slideBoxDecode hI words j) n q =
      (words n j).val ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩ := by
  have hsite : siteIndex (n - q.val, q.val) = diagonalStart n + q.val := by
    unfold siteIndex
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ q.isLt)]
  change blocksVal 0 (fun m => I m j) (fun m => words m j) (siteIndex (n - q.val, q.val)) = _
  rw [hsite]
  simpa [diagonalStart] using
    (blocksVal_on_shell 0 (fun m => I m j) (fun m => words m j) n q.val
      (by simpa only [Nat.zero_add] using q.isLt))

theorem slideBoxDecode_mem {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) :
    slideBoxDecode hI words ∈ slideBox I := by
  intro n j q
  rw [slideBoxDecode_shell]
  exact (words n j).property.2 _

def slideBoxEncode {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (hx : x ∈ slideBox I) : SlideBoxProduct I :=
  fun n j => ⟨fun q => shellWord (x j) n ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩,
    fun _ _ h => shellWord_strictMono (x j) n h, fun _ => hx n j _⟩

theorem slideBoxDecode_encode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {x : TesterSpace k} (hx : x ∈ slideBox I) :
    slideBoxDecode hI (slideBoxEncode hx) = x := by
  funext j
  apply shellWords_injective
  intro n
  funext q
  rw [slideBoxDecode_shell]
  rfl

theorem continuous_slideBoxDecode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) : Continuous (slideBoxDecode hI) := by
  apply continuous_pi
  intro j
  apply (blockTail_continuous 0 (fun n => I n j) (shellOrder hI j)).comp
  exact continuous_pi fun n => (continuous_apply j).comp (continuous_apply n)

theorem isCompact_slideBox {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) : IsCompact (slideBox I) := by
  have hrange : range (slideBoxDecode hI) = slideBox I := by
    apply Subset.antisymm
    · rintro _ ⟨words, rfl⟩
      exact slideBoxDecode_mem hI words
    · intro x hx
      exact ⟨slideBoxEncode hx, slideBoxDecode_encode hI hx⟩
  rw [← hrange]
  exact isCompact_range (continuous_slideBoxDecode hI)

theorem exists_uniform_prefix_of_continuous {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    [∀ n, CompactSpace (X n)] {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {g : (∀ n, X n) → Y} (hg : Continuous g) :
    ∃ l : ℕ, ∀ x y : ∀ n, X n, (∀ n < l, x n = y n) → g x = g y := by
  classical
  have h (x : ∀ n, X n) :=
    isOpen_pi_iff.mp ((isOpen_discrete ({g x} : Set Y)).preimage hg) x (by simp)
  choose S U hU hSub using h
  let N (x : ∀ n, X n) : Set (∀ n, X n) := (S x : Set ℕ).pi (U x)
  have hopen (x : ∀ n, X n) : IsOpen (N x) :=
    isOpen_set_pi (S x).finite_toSet (fun n hn => (hU x n hn).1)
  have hcover : (univ : Set (∀ n, X n)) ⊆ ⋃ x, N x := by
    intro x _
    apply mem_iUnion.mpr
    exact ⟨x, fun n hn => (hU x n hn).2⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover N hopen hcover
  let l := J.sup (fun x => (S x).sup id) + 1
  refine ⟨l, fun x y hxy => ?_⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ (show x ∈ univ from mem_univ _))
  obtain ⟨hzJ,hxz⟩ := mem_iUnion.mp hz
  have hyz : y ∈ N z := by
    intro n hn
    have hle : n ≤ J.sup (fun x => (S x).sup id) :=
      (Finset.le_sup (f := id) hn).trans (Finset.le_sup (f := fun x => (S x).sup id) hzJ)
    rw [← hxy n (Nat.lt_succ_of_le hle)]
    exact hxz n hn
  exact (hSub z hxz).trans (hSub z hyz).symm

theorem slideBox_uniform_prefix {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {g : TesterSpace k → Y} (hg : ContinuousOn g (slideBox I)) :
    ∃ l : ℕ, ∀ x y : TesterSpace k, x ∈ slideBox I → y ∈ slideBox I →
      agreeBefore l x y → g x = g y := by
  have hc : Continuous (fun w => g (slideBoxDecode hI w)) :=
    hg.comp_continuous (continuous_slideBoxDecode hI) (slideBoxDecode_mem hI)
  obtain ⟨l,hl⟩ := exists_uniform_prefix_of_continuous hc
  refine ⟨l, fun x y hx hy hxy => ?_⟩
  have he (n : ℕ) (hn : n < l) : slideBoxEncode hx n = slideBoxEncode hy n := by
    funext j
    apply Subtype.ext
    funext q
    exact congrFun (hxy n hn j) _
  simpa only [slideBoxDecode_encode hI] using hl (slideBoxEncode hx) (slideBoxEncode hy) he

def rankLetter (I : Finset ℕ) (r : Fin I.card) : ℕ := I.orderEmbOfFin rfl r

theorem rankLetter_mem (I : Finset ℕ) (r : Fin I.card) : rankLetter I r ∈ I :=
  I.orderEmbOfFin_mem rfl r

theorem rankLetter_strictMono (I : Finset ℕ) : StrictMono (rankLetter I) :=
  (I.orderEmbOfFin rfl).strictMono

theorem rankLetter_surjOn (I : Finset ℕ) {a : ℕ} (ha : a ∈ I) :
    ∃ r, rankLetter I r = a := by
  obtain ⟨q,hq⟩ := (I.orderIsoOfFin rfl).surjective ⟨a,ha⟩
  exact ⟨q,congrArg Subtype.val hq⟩

theorem alphabetRank_rankLetter (I : Finset ℕ) (r : Fin I.card) :
    alphabetRank I (rankLetter I r) = r.val := by
  classical
  let f (q : Fin r.val) : ℕ := rankLetter I (Fin.castLE r.isLt.le q)
  have hf : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun q : Fin I.card => q.val) ((rankLetter_strictMono I).injective h))
  have he : I.filter (fun a => a < rankLetter I r) = Finset.univ.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨q,rfl⟩ := rankLetter_surjOn I (Finset.mem_filter.mp ha).1
      have hq := (rankLetter_strictMono I).lt_iff_lt.mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨⟨q.val,hq⟩,Finset.mem_univ _,rfl⟩
    · intro ha
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨rankLetter_mem _ _, (rankLetter_strictMono I) q.isLt⟩
  rw [alphabetRank, he, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

theorem rankLetter_alphabetRank (I : Finset ℕ) {a : ℕ} (ha : a ∈ I) :
    ∃ h : alphabetRank I a < I.card, rankLetter I ⟨alphabetRank I a,h⟩ = a := by
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I ha
  simpa only [alphabetRank_rankLetter] using (show ∃ h : r.val < I.card,
    rankLetter I ⟨r.val,h⟩ = rankLetter I r from ⟨r.isLt,rfl⟩)

theorem alphabetRank_injectiveOn (I : Finset ℕ) : InjOn (alphabetRank I) (I : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I hx
  obtain ⟨s,rfl⟩ := rankLetter_surjOn I hy
  rw [alphabetRank_rankLetter,alphabetRank_rankLetter] at hxy
  exact congrArg (rankLetter I) (Fin.ext hxy)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesBoxes

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesWords
section
                                  

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem copies_eq_replicate_flatten (s : List Bool) (n : ℕ) :
    copies s n = (List.replicate n s).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies, List.replicate_succ, ih]

theorem slideSignsFrom_succ (p n : ℕ) :
    slideSignsFrom p (n + 1) = extendSigns (slideSignsFrom p n) (p+n+2) := by
  simp only [slideSignsFrom, extendSigns, copies_eq_replicate_flatten]
  rfl

theorem slideSigns_eq_start (p : ℕ) : slideSigns p p = [true] := by
  simp [slideSigns, slideSignsFrom]

theorem slideSigns_succ {p l : ℕ} (h : p ≤ l) :
    slideSigns p (l + 1) = extendSigns (slideSigns p l) (l + 2) := by
  unfold slideSigns
  rw [show l+1-p = (l-p)+1 by omega, slideSignsFrom_succ]
  rw [show p+(l-p)+2 = l+2 by omega]

theorem total_slideSignsFrom (p n : ℕ) : total (slideSignsFrom p n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slideSignsFrom_succ, total_extendSigns _ _ ih]

theorem total_slideSigns (p l : ℕ) : total (slideSigns p l) = 1 :=
  total_slideSignsFrom p (l-p)

theorem signedSum_eq_total (s : List Bool) : signedSum s = total s := rfl

theorem slidePeak_zero : slidePeak 0 = 1 := by simp [slidePeak]

theorem slidePeak_succ (n : ℕ) : slidePeak (n+1) = slidePeak n + (n+2) := by
  simp [slidePeak, Fin.sum_univ_castSucc, Nat.add_assoc]

theorem slidePeak_monotone : Monotone slidePeak :=
  monotone_nat_of_le_succ fun n => by rw [slidePeak_succ]; omega

theorem length_copies (s : List Bool) (n : ℕ) : (copies s n).length = n * s.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem slideLength_monotone : Monotone slideLength := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [slideLength, slideSigns_succ (Nat.zero_le n), extendSigns,
    List.length_append, length_copies, inverse, List.length_map, List.length_reverse]
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)

theorem total_take_append_add (s t : List Bool) {m : ℕ} (h : s.length ≤ m) :
    total ((s ++ t).take m) = total s + total (t.take (m - s.length)) := by
  rw [List.take_append, List.take_of_length_le h, total_append]

theorem prefix_inverse_control (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (m : ℕ) :
    -1 ≤ total ((inverse s).take m) ∧ total ((inverse s).take m) ≤ H - 1 := by
  have he : (inverse s).take m = inverse (s.drop (s.length - m)) := by
    simp only [inverse]
    rw [← List.map_take, List.take_reverse]
  rw [he,total_inverse]
  have hsplit := total_append (s.take (s.length-m)) (s.drop (s.length-m))
  rw [List.take_append_drop, hs] at hsplit
  obtain ⟨hlo,hhi⟩ := hbound (s.length-m)
  omega

theorem prefix_copies_forward (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 ≤ total ((copies s n).take m) ∧ total ((copies s n).take m) ≤ H + n - 1 := by
  have hH : 1 ≤ H := by simpa [hs] using (hbound s.length).2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n generalizing m with
  | zero =>
      simpa [copies] using hbound m
  | succ n ih =>
      change 0 ≤ total ((s ++ copies s (n+1)).take m) ∧
        total ((s ++ copies s (n+1)).take m) ≤ _
      by_cases hm : m ≤ s.length
      · rw [List.take_append_of_le_length hm]
        obtain ⟨hlo,hhi⟩ := hbound m
        simp only [Nat.cast_succ]
        omega
      · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm),hs]
        obtain ⟨hlo,hhi⟩ := ih (m - s.length) (Nat.succ_pos _)
        change 0 ≤ 1 + total ((copies s n.succ).take (m-s.length)) ∧
          1 + total ((copies s n.succ).take (m-s.length)) ≤ _
        simp only [Nat.cast_succ] at *
        omega

theorem prefix_copies_inverse (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (n m : ℕ) :
    -(n : ℤ) ≤ total ((copies (inverse s) n).take m) ∧
      total ((copies (inverse s) n).take m) ≤ H - 1 := by
  have hH : 1 ≤ H := by simpa [hs] using (hbound s.length).2
  induction n generalizing m with
  | zero => simp [copies, total]; omega
  | succ n ih =>
      change _ ≤ total ((inverse s ++ copies (inverse s) n).take m) ∧
        total ((inverse s ++ copies (inverse s) n).take m) ≤ _
      by_cases hm : m ≤ (inverse s).length
      · rw [List.take_append_of_le_length hm]
        obtain ⟨hlo,hhi⟩ := prefix_inverse_control s hs hbound m
        simp only [Nat.cast_succ]
        omega
      · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm), total_inverse, hs]
        obtain ⟨hlo,hhi⟩ := ih (m - (inverse s).length)
        simp only [Nat.cast_succ]
        omega

theorem prefix_extendSigns (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (r m : ℕ) :
    0 ≤ total ((extendSigns s r).take m) ∧
      total ((extendSigns s r).take m) ≤ H + r := by
  unfold extendSigns
  by_cases hm : m ≤ (copies s (r+1)).length
  · rw [List.take_append_of_le_length hm]
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hbound (Nat.succ_pos r) m
    refine ⟨hlo,?_⟩
    change total ((copies s r.succ).take m) ≤ H + (r : ℤ)
    push_cast at hhi
    omega
  · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm), total_copies, hs, mul_one]
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hbound r
      (m - (copies s (r+1)).length)
    push_cast
    omega

theorem prefix_slideSigns {p l : ℕ} (h : p ≤ l) (m : ℕ) :
    0 ≤ total ((slideSigns p l).take m) ∧
      total ((slideSigns p l).take m) ≤ (slidePeak l : ℤ) := by
  induction l, h using Nat.le_induction generalizing m with
  | base =>
      rw [slideSigns_eq_start p]
      cases m with
      | zero => simp [total]
      | succ m =>
          have hp := slidePeak_monotone (Nat.zero_le p)
          rw [slidePeak_zero] at hp
          simp [total, step]
          exact_mod_cast hp
  | succ l hlo ih =>
      rw [slideSigns_succ hlo, slidePeak_succ]
      push_cast
      exact prefix_extendSigns _ (total_slideSigns p l) ih (l+2) m

theorem total_take_abs_le_length (s : List Bool) (m : ℕ) :
    (total (s.take m)).natAbs ≤ s.length := by
  have hSum (t : List Bool) : (total t).natAbs ≤ t.length := by
    induction t with
    | nil => rfl
    | cons b t ih =>
        have htriangle := Int.natAbs_add_le (step b) (total t)
        have hstep : (step b).natAbs = 1 := by cases b <;> rfl
        change (step b + total t).natAbs ≤ t.length+1
        omega
  exact (hSum _).trans (by simp [List.length_take])

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesWords

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesRankWindow
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

/-- A window in an integer-indexed rank labelling fits inside the alphabet. -/
def RankWindowBounds (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ i : Fin r, 0 ≤ F (p + i.val) ∧ (F (p + i.val)).toNat < I.card

def rankWindow (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) : IncreasingWord I r :=
  ⟨fun i => rankLetter I ⟨(F (p + i.val)).toNat,(hI i).2⟩,
    fun i j hij => rankLetter_strictMono I <| by
      change (F (p + i.val)).toNat < (F (p + j.val)).toNat
      have hlt := hF (show p + (i.val : ℤ) < p + (j.val : ℤ) from by
        have hi : i.val < j.val := hij
        omega)
      have hi := (hI i).1
      omega,
    fun i => rankLetter_mem _ _⟩

theorem rankWindow_rank (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (q : Fin r) :
    alphabetRank I (rankWindow I r F hF p hI |>.val q) = (F (p + q.val)).toNat := by
  exact alphabetRank_rankLetter _ _

theorem rankWindow_ext {I : Finset ℕ} {r : ℕ} {F G : ℤ → ℤ} {hF : StrictMono F}
    {hG : StrictMono G} {p q : ℤ} {hI : RankWindowBounds I r F p}
    {hJ : RankWindowBounds I r G q}
    (h : ∀ a : Fin r, F (p + a.val) = G (q + a.val)) :
    rankWindow I r F hF p hI = rankWindow I r G hG q hJ := by
  apply Subtype.ext
  funext a
  apply congrArg (rankLetter I)
  apply Fin.ext
  exact congrArg Int.toNat (h a)

theorem rankWindow_overlap {I : Finset ℕ} {r : ℕ} {F : ℤ → ℤ} (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (hJ : RankWindowBounds I r F (p+1)) :
    Overlap (rankWindow I r F hF p hI) (rankWindow I r F hF (p+1) hJ) := by
  constructor
  · intro i j hij
    apply congrArg (rankLetter I)
    apply Fin.ext
    exact congrArg (fun x : ℤ => (F x).toNat) (by omega)
  · intro i _
    apply rankLetter_strictMono I
    change (F (p + i.val)).toNat < (F (p + 1 + i.val)).toNat
    have hlt := hF (show p + (i.val : ℤ) < p+1+i.val from by omega)
    have hi := (hI i).1
    omega

theorem rankWindowWalk (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F)
    (s : List Bool) (p : ℤ) (h : ∀ n, RankWindowBounds I r F (p + total (s.take n))) :
    Walk Overlap s
      (rankWindow I r F hF p (by simpa [total] using h 0))
      (rankWindow I r F hF (p+total s) (by simpa using h s.length)) := by
  induction s generalizing p with
  | nil =>
      simpa [total] using Walk.nil (R := Overlap) (rankWindow I r F hF p (by simpa [total] using h 0))
  | cons b s ih =>
      let q := p + step b
      have hq (n : ℕ) : RankWindowBounds I r F (q + total (s.take n)) := by
        simpa [q,total,Int.add_assoc] using h (n+1)
      have heq : q + total s = p + total (b :: s) := by simp [q,total,Int.add_assoc]
      have he := ih q hq
      have hStart : RankWindowBounds I r F p := by simpa [total] using h 0
      have hMiddle : RankWindowBounds I r F q := by simpa [total] using hq 0
      have hEnds : oriented Overlap b (rankWindow I r F hF p hStart)
          (rankWindow I r F hF q hMiddle) := by
        cases b
        · have hd : q + 1 = p := by simp [q,step]
          have hp : RankWindowBounds I r F (q+1) := hd.symm ▸ hStart
          have ht := rankWindow_overlap hF q hMiddle hp
          simpa only [hd,oriented, Bool.false_eq_true, ↓reduceIte] using ht
        · simpa [oriented, q,step] using rankWindow_overlap hF p hStart (show RankWindowBounds I r F (p+1) from hMiddle)
      have hwalk := Walk.cons hEnds he
      simpa only [heq] using hwalk

theorem headRankBounds (I : Finset ℕ) (r : ℕ) (hI : r ≤ I.card) :
    RankWindowBounds I r id 0 := by
  intro i
  simpa using i.isLt.trans_le hI

/-- At each shell the chosen head word is based at rank zero. This closed
walk persists at all later stages without requiring new ranks. -/
theorem headWord_base_loop (I : Finset ℕ) (n : ℕ)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 (n+1))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  let s := slideSigns 0 n
  let p := n+2
  let r := n+1
  let t : ℤ := n+3
  have hs : total s = 1 := total_slideSigns 0 n
  have hPrefix := prefix_slideSigns (p := 0) (l := n) (Nat.zero_le _)
  have hleft (m : ℕ) : RankWindowBounds I r id (0 + total ((copies s (p+1)).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    intro i
    simp only [zero_add,id_eq]
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [p,r] at *
    push_cast at hhi
    omega
  let G := shiftedLetters r
  have hG : StrictMono G := strictMono_shiftedLetters r
  have hright (m : ℕ) : RankWindowBounds I r G (t + total ((copies (inverse s) p).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    intro i
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [G,t,p,r] at *
    unfold shiftedLetters
    split <;> push_cast at * <;> omega
  have hLeftTot : 0 + total (copies s (p+1)) = t := by
    simp [t,p,total_copies,hs]
    omega
  have hRightTot : t + total (copies (inverse s) p) = 1 := by
    simp [total_copies,total_inverse,hs,t,p]
    omega
  have hwL := rankWindowWalk I r id strictMono_id _ 0 hleft
  have hwR := rankWindowWalk I r G hG _ t hright
  have he := rankWindow_ext (hF := strictMono_id) (hG := hG)
    (hI := (show RankWindowBounds I r id (0+total (copies s (p+1))) from by
      simpa using hleft (copies s (p+1)).length))
    (hJ := (show RankWindowBounds I r G t from by simpa [total] using hright 0))
    (fun i => by
      rw [hLeftTot]
      change t + i.val = shiftedLetters r (t + i.val)
      unfold shiftedLetters
      rw [if_neg (by dsimp [r,t]; push_cast; omega)])
  rw [he] at hwL
  have hf := rankWindow_ext (hF := hG) (hG := strictMono_id)
    (hI := (show RankWindowBounds I r G (t + total (copies (inverse s) p)) from by
      simpa using hright (copies (inverse s) p).length))
    (hJ := headRankBounds I r (by dsimp [r]; omega))
    (fun i => by
      rw [hRightTot]
      change shiftedLetters r (1+i.val) = 0+i.val
      unfold shiftedLetters
      have hi := i.isLt
      rw [if_pos (by dsimp [r] at *; omega)]
      omega)
  rw [hf] at hwR
  rw [slideSigns_succ (Nat.zero_le n)]
  exact hwL.append hwR

theorem headWord_closed_walk (I : Finset ℕ) (n N : ℕ) (hn : n < N)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 N)
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  induction N, (Nat.succ_le_of_lt hn) using Nat.le_induction with
  | base => exact headWord_base_loop I n hI
  | succ N hN ih =>
      rw [slideSigns_succ (Nat.zero_le N)]
      exact (ih (by omega)).extend (N+2)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesRankWindow

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesPaddedWalk
section
                                       

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem walk_of_sequence {V : Type*} (R : V → V → Prop) (s : List Bool)
    (p : ℕ → V) (h : ∀ m (hm : m < s.length), oriented R s[m] (p m) (p (m+1))) :
    Walk R s (p 0) (p s.length) := by
  induction s generalizing p with
  | nil => exact .nil _
  | cons b s ih =>
      have hstep : oriented R b (p 0) (p 1) := h 0 (by simp)
      have htail : Walk R s (p 1) (p (s.length+1)) := by
        apply ih (p := fun n => p (n+1))
        intro m hm
        exact h (m+1) (by simpa using hm)
      exact .cons hstep htail

theorem walk_sequence {V : Type*} {R : V → V → Prop} {s : List Bool} {x y : V}
    (h : Walk R s x y) :
    ∃ p : ℕ → V, p 0 = x ∧ p s.length = y ∧
      (∀ m (hm : m < s.length), oriented R s[m] (p m) (p (m+1))) := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,fun _ h => by simp at h⟩
  | @cons b s x y z e h ih =>
      obtain ⟨p,hp0,hpEnd,hp⟩ := ih
      let q : ℕ → V := fun n => Nat.casesOn n x p
      refine ⟨q,rfl,hpEnd,fun m hm => ?_⟩
      cases m with
      | zero =>
          change oriented R b x (p 0)
          simpa only [hp0] using e
      | succ m =>
          have hm' : m < s.length := by simpa using hm
          exact hp m hm'

theorem prefix_total_succ (s : List Bool) {m : ℕ} (hm : m < s.length) :
    total (s.take (m+1)) = total (s.take m) + step s[m] := by
  induction s generalizing m with
  | nil => simp at hm
  | cons a s ih =>
      cases m with
      | zero => simp [total]
      | succ m =>
          have hms : m < s.length := by simpa using hm
          change step a + total (s.take (m+1)) =
            (step a + total (s.take m)) + step s[m]
          rw [ih hms, Int.add_assoc]

abbrev PaddedSlideWord (I : Finset ℕ) (r L : ℕ) :=
  {w : IncreasingWord I r // ∀ i, paddedLetter I L (w.val i)}

def paddedOverlap {I : Finset ℕ} {r L : ℕ} (v w : PaddedSlideWord I r L) : Prop :=
  Overlap v.val w.val

def RankPadding (I : Finset ℕ) (r L : ℕ) (F : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ i : Fin r, (L : ℤ) ≤ F (p + i.val) ∧ F (p + i.val) + (L : ℤ) < I.card

theorem RankPadding.bounds {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ} {p : ℤ}
    (h : RankPadding I r L F p) : RankWindowBounds I r F p := by
  intro i
  obtain ⟨hlo,hhi⟩ := h i
  omega

def paddedRankWindow (I : Finset ℕ) (r L : ℕ) (F : ℤ → ℤ) (hF : StrictMono F)
    (p : ℤ) (h : RankPadding I r L F p) : PaddedSlideWord I r L :=
  ⟨rankWindow I r F hF p h.bounds, fun i => by
    refine ⟨rankLetter_mem I _, ?_, ?_⟩
    · rw [rankWindow_rank]
      have := (h i).1
      omega
    · rw [rankWindow_rank]
      obtain ⟨hlo,hhi⟩ := h i
      omega⟩

theorem paddedRankWindow_ext {I : Finset ℕ} {r L : ℕ} {F G : ℤ → ℤ} {hF : StrictMono F}
    {hG : StrictMono G} {p q : ℤ} {hI : RankPadding I r L F p}
    {hJ : RankPadding I r L G q}
    (h : ∀ a : Fin r, F (p + a.val) = G (q + a.val)) :
    paddedRankWindow I r L F hF p hI = paddedRankWindow I r L G hG q hJ := by
  exact Subtype.ext (rankWindow_ext (hF := hF) (hG := hG)
    (hI := hI.bounds) (hJ := hJ.bounds) h)

theorem paddedRankWindow_overlap {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (p : ℤ) (hI : RankPadding I r L F p) (hJ : RankPadding I r L F (p+1)) :
    paddedOverlap (paddedRankWindow I r L F hF p hI)
      (paddedRankWindow I r L F hF (p+1) hJ) :=
  rankWindow_overlap hF p hI.bounds hJ.bounds

def unitSlideSigns (e : ℤ) : List Bool :=
  List.replicate e.natAbs (decide (0 < e))

def paddedMove {I : Finset ℕ} {r L : ℕ} (e : ℤ) (v w : PaddedSlideWord I r L) : Prop :=
  Walk paddedOverlap (unitSlideSigns e) v w

theorem total_unitSlideSigns (e : ℤ) : total (unitSlideSigns e) = e := by
  rw [show unitSlideSigns e = copies [decide (0<e)] e.natAbs by
      rw [copies_eq_replicate_flatten]
      simp [unitSlideSigns]]
  rw [total_copies]
  by_cases he : 0 < e
  · simp [total,step,he]
    omega
  · simp [total,step,he]
    rw [abs_of_nonpos (le_of_not_gt he)]
    omega

theorem inverse_unitSlideSigns (e : ℤ) : inverse (unitSlideSigns e) = unitSlideSigns (-e) := by
  by_cases he : e = 0
  · simp [he,unitSlideSigns,inverse]
  · by_cases h : 0 < e
    · simp [unitSlideSigns,inverse,h,le_of_lt h]
    · simp [unitSlideSigns,inverse,h,show e < 0 by omega]

theorem prefix_total_unitSlideSigns (e : ℤ) (m : ℕ) :
    min 0 e ≤ total ((unitSlideSigns e).take m) ∧
      total ((unitSlideSigns e).take m) ≤ max 0 e := by
  have htake :
      (unitSlideSigns e).take m = copies [decide (0<e)] (min m e.natAbs) := by
    rw [copies_eq_replicate_flatten]
    simp [unitSlideSigns,List.take_replicate]
  rw [htake,total_copies]
  by_cases he : 0 < e
  · simp only [he, decide_true, total, List.map_singleton, List.sum_singleton,step,
      if_true,mul_one]
    omega
  · simp only [he, decide_false, total, List.map_singleton, List.sum_singleton,step,
      Bool.false_eq_true, if_false, Int.mul_neg, mul_one]
    omega

theorem paddedRankWindow_unitMove {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (a e : ℤ) (hlo hhi : ℤ)
    (ha : hlo ≤ a ∧ a ≤ hhi) (hb : hlo ≤ a+e ∧ a+e ≤ hhi)
    (hPad : ∀ u, hlo ≤ u → u ≤ hhi → RankPadding I r L F u) :
    paddedMove e (paddedRankWindow I r L F hF a (hPad a ha.1 ha.2))
      (paddedRankWindow I r L F hF (a+e) (hPad (a+e) hb.1 hb.2)) := by
  let s := unitSlideSigns e
  let position m := a + total (s.take m)
  have hbound (m : ℕ) : hlo ≤ position m ∧ position m ≤ hhi := by
    obtain ⟨h₁,h₂⟩ := prefix_total_unitSlideSigns e m
    dsimp [position,s]
    omega
  let w m := paddedRankWindow I r L F hF (position m) (hPad _ (hbound m).1 (hbound m).2)
  have hw0 : w 0 = paddedRankWindow I r L F hF a (hPad a ha.1 ha.2) :=
    paddedRankWindow_ext (fun _ => by simp [position,total])
  have hwEnd : w s.length =
      paddedRankWindow I r L F hF (a+e) (hPad (a+e) hb.1 hb.2) :=
    paddedRankWindow_ext (fun _ => by simp [position,s,total_unitSlideSigns])
  unfold paddedMove
  change Walk paddedOverlap s .. 
  rw [← hw0, ← hwEnd]
  apply walk_of_sequence
  intro m hm
  have heq : position (m+1) = position m + step s[m] := by
    dsimp [position]
    rw [prefix_total_succ s hm,Int.add_assoc]
  cases hb' : s[m]
  · have hx : position (m+1)+1 = position m := by simp [heq,hb',step]
    have hp : RankPadding I r L F (position (m+1)+1) :=
      hPad _ (by simpa only [hx] using (hbound m).1) (by simpa only [hx] using (hbound m).2)
    have hh := paddedRankWindow_overlap hF (position (m+1)) (hPad _ (hbound (m+1)).1 (hbound (m+1)).2) hp
    have hh' : paddedRankWindow I r L F hF (position (m+1)+1) hp = w m :=
      paddedRankWindow_ext fun _ => by rw [hx]
    rw [hh'] at hh
    simpa [oriented,hb',w] using hh
  · have hx : position (m+1) = position m + 1 := by simp [heq,hb',step]
    have hp : RankPadding I r L F (position m+1) :=
      hPad _ (by simpa only [← hx] using (hbound (m+1)).1) (by simpa only [← hx] using (hbound (m+1)).2)
    have hh := paddedRankWindow_overlap hF (position m) (hPad _ (hbound m).1 (hbound m).2) hp
    have hh' : paddedRankWindow I r L F hF (position m+1) hp = w (m+1) :=
      paddedRankWindow_ext fun _ => by rw [hx]
    rw [hh'] at hh
    simpa [oriented,hb',w] using hh

theorem paddedRankWindow_macroWalk {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (p e : ℤ) (s : List Bool) (lo hi : ℤ)
    (hPosition : ∀ m, lo ≤ p + e * total (s.take m) ∧ p + e * total (s.take m) ≤ hi)
    (hPad : ∀ u, lo ≤ u → u ≤ hi → RankPadding I r L F u) :
    Walk (paddedMove e) s
      (paddedRankWindow I r L F hF p
        (hPad p (by simpa [total] using (hPosition 0).1) (by simpa [total] using (hPosition 0).2)))
      (paddedRankWindow I r L F hF (p+e*total s)
        (hPad _ (by simpa using (hPosition s.length).1) (by simpa using (hPosition s.length).2))) := by
  let atPos m := p + e * total (s.take m)
  let w m := paddedRankWindow I r L F hF (atPos m)
      (hPad _ (hPosition m).1 (hPosition m).2)
  have hp0 : lo ≤ p ∧ p ≤ hi := by simpa [total] using hPosition 0
  have hpEnd : lo ≤ p+e*total s ∧ p+e*total s ≤ hi := by simpa using hPosition s.length
  have hw0 : w 0 = paddedRankWindow I r L F hF p (hPad p hp0.1 hp0.2) :=
    paddedRankWindow_ext fun _ => by simp [atPos,total]
  have hwEnd : w s.length = paddedRankWindow I r L F hF (p+e*total s)
      (hPad _ hpEnd.1 hpEnd.2) := paddedRankWindow_ext fun _ => by simp [atPos]
  rw [← hw0,← hwEnd]
  apply walk_of_sequence
  intro m hm
  have heq : atPos (m+1) = atPos m + e * step s[m] := by
    dsimp [atPos]
    rw [prefix_total_succ s hm,mul_add,Int.add_assoc]
  cases hs : s[m]
  · have hEq : atPos m = atPos (m+1)+e := by rw [heq,hs]; simp [step]
    have hd : lo ≤ atPos (m+1)+e ∧ atPos (m+1)+e ≤ hi := by
      simpa only [← hEq] using hPosition m
    have hh := paddedRankWindow_unitMove hF (atPos (m+1)) e lo hi (hPosition (m+1)) hd hPad
    have hh' : paddedRankWindow I r L F hF (atPos (m+1)+e) (hPad _ hd.1 hd.2) = w m :=
      paddedRankWindow_ext (fun _ => by rw [← hEq])
    rw [hh'] at hh
    simpa [oriented,hs,w] using hh
  · have hEq : atPos (m+1) = atPos m + e := by rw [heq,hs]; simp [step]
    have hd : lo ≤ atPos m+e ∧ atPos m+e ≤ hi := by
      simpa only [← hEq] using hPosition (m+1)
    have hh := paddedRankWindow_unitMove hF (atPos m) e lo hi (hPosition m) hd hPad
    have hh' : paddedRankWindow I r L F hF (atPos m+e) (hPad _ hd.1 hd.2) = w (m+1) :=
      paddedRankWindow_ext (fun _ => by rw [← hEq])
    rw [hh'] at hh
    simpa [oriented,hs,w] using hh

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesPaddedWalk

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesPairs
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem generous_slideRank_bound {b K : ℕ → ℕ} (hBounds : slideBounds b K) (n : ℕ) :
    4 * (n + 1) + 2 ≤ b n := by
  have h := hBounds.2.2.2 n
  have hle : 20 * (n + 3) ≤
      20 * (slidePeak (n + 1) + (n + 1) + 2) * (K n + 1) := by
    calc
      20 * (n + 3) ≤ 20 * (slidePeak (n + 1) + (n + 1) + 2) :=
        Nat.mul_le_mul_left 20 (by omega)
      _ ≤ 20 * (slidePeak (n + 1) + (n + 1) + 2) * (K n + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Ranks of the two designated tail words before any transport. -/
def corridorRank {k : ℕ} (b : ℕ → ℕ) (j₀ : Fin k) (useSlide second : Bool)
    (n : ℕ) (j : Fin k) (q : ℕ) : ℕ :=
  b n + 4 * q + if second = true ∧ j = j₀ then
    if useSlide then 4 else if q = n / 2 then 1 else 0
  else 0

theorem corridorRank_strictMono {k : ℕ} (b : ℕ → ℕ) (j₀ : Fin k)
    (useSlide second : Bool) (n : ℕ) (j : Fin k) :
    StrictMono (corridorRank b j₀ useSlide second n j) := by
  intro i q hiq
  unfold corridorRank
  by_cases h : second = true ∧ j = j₀
  · cases useSlide
    · simp only [if_pos h, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> omega
    · simp only [if_pos h, ↓reduceIte]
      omega
  · simp only [if_neg h]
    omega

theorem corridorRank_lt {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j₀ : Fin k) (useSlide second : Bool) (n : ℕ) (j : Fin k) {q : ℕ} (hq : q ≤ n) :
    corridorRank b j₀ useSlide second n j q < (I n j).card := by
  have hb := generous_slideRank_bound hBounds n
  rw [hI.1 n j]
  unfold corridorRank
  split
  · cases useSlide <;> simp <;> (try split) <;> omega
  · omega

theorem exists_corridorPair {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    {head : TesterSpace k} (hhead : head ∈ slideBox I) (N : ℕ)
    (j₀ : Fin k) (useSlide : Bool) :
    ∃ x y, corridorPair I head b N j₀ useSlide x y := by
  classical
  let words (side : Bool) : SlideBoxProduct I := fun n j =>
    if n < N then slideBoxEncode hhead n j else
      ⟨fun q => rankLetter (I n j)
        ⟨corridorRank b j₀ useSlide side n j q.val,
          corridorRank_lt hI hBounds j₀ useSlide side n j (by have := q.isLt; omega)⟩,
        fun _ _ h => rankLetter_strictMono _ (corridorRank_strictMono b j₀ useSlide side n j h),
        fun _ => rankLetter_mem _ _⟩
  let point (side : Bool) := slideBoxDecode hI (words side)
  have hHead (side : Bool) : agreeBefore N (point side) head := by
    intro n hn j
    funext q
    rw [show point side = slideBoxDecode hI (words side) from rfl, slideBoxDecode_shell]
    simp [words, hn, slideBoxEncode]
  have hRank (side : Bool) (n : ℕ) (hn : N ≤ n) (j : Fin k) (q : Fin (n+1)) :
      alphabetRank (I n j) (shellWord (point side j) n q) =
        corridorRank b j₀ useSlide side n j q.val := by
    rw [show point side = slideBoxDecode hI (words side) from rfl, slideBoxDecode_shell]
    simp [words, Nat.not_lt_of_ge hn, alphabetRank_rankLetter]
  refine ⟨point false, point true, slideBoxDecode_mem hI _, slideBoxDecode_mem hI _,
    hHead false, hHead true, fun n hn j q => ?_⟩
  refine ⟨?_,?_⟩
  · simp [hRank false n hn j q, corridorRank]
  · rw [hRank true n hn j q]
    by_cases hj : j = j₀
    · cases useSlide <;> simp [corridorRank, hj] <;> omega
    · simp [corridorRank, hj]

theorem corridorPair_positiveSlide {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j₀ : Fin k} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j₀ true x y) : positiveSlide N j₀ x y := by
  classical
  obtain ⟨hx, hy, hxHead, hyHead, hRanks⟩ := hPair
  have hHead : agreeBefore N x y := fun n hn j => (hxHead n hn j).trans (hyHead n hn j).symm
  refine ⟨hHead, ?_, ?_⟩
  · intro j hj
    apply shellWords_injective
    intro n
    by_cases hn : n < N
    · exact hHead n hn j
    · funext q
      apply alphabetRank_injectiveOn _ (hx n j q) (hy n j q)
      have ⟨ha,hb⟩ := hRanks n (Nat.le_of_not_lt hn) j q
      simpa [hj, ha] using hb.symm
  · intro n hn q
    apply alphabetRank_injectiveOn _ (hx n j₀ q.succ) (hy n j₀ q.castSucc)
    rw [(hRanks n hn j₀ q.succ).1, (hRanks n hn j₀ q.castSucc).2]
    simp

theorem corridorPair_not_testerRel {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j false x y) : ¬ TesterRel k x y := by
  classical
  rintro ⟨a, a', hgrade, hshift⟩
  let h := slideGrade a'
  let u := a j.succ
  let v := a' j.succ
  have hu : u ≤ h := by
    change a j.succ ≤ slideGrade a'
    rw [← hgrade]
    exact le_slideGrade a j.succ
  have hv : v ≤ h := le_slideGrade a' j.succ
  let m := N + h + v + 1
  let n := 2 * m
  let t := m - v
  let w := n - h - t
  have hn : N ≤ n := by dsimp [n,m]; omega
  have htm : t + v = m := by dsimp [t,m]; omega
  have hmiddle : m = n / 2 := by dsimp [n]; omega
  have hsum : w + t + h = n := by dsimp [w,t,n,m]; omega
  have hleft : w + (h - u) + (t + u) = n := by omega
  have hright : w + (h - v) + (t + v) = n := by omega
  have h0 := congrArg (fun f : TesterSpace k => planarLabel (f j) (w,t)) hshift
  change planarLabel (increasingShift (slideCoordinate j a) (x j)) (w,t) =
    planarLabel (increasingShift (slideCoordinate j a') (y j)) (w,t) at h0
  rw [planarLabel_increasingShift, planarLabel_increasingShift] at h0
  have hca : slideCoordinate j a = (h - u, u) := by simp [slideCoordinate,h,u,hgrade]
  have hcb : slideCoordinate j a' = (h - v, v) := rfl
  rw [hca,hcb] at h0
  change planarLabel (x j) (w + (h-u), t+u) = planarLabel (y j) (w+(h-v),t+v) at h0
  let qx : Fin (n+1) := ⟨t+u, by omega⟩
  let qy : Fin (n+1) := ⟨t+v, by omega⟩
  have he : shellWord (x j) n qx = shellWord (y j) n qy := by
    unfold shellWord
    have hxs : n - qx.val = w + (h-u) := by change n - (t+u) = _; omega
    have hys : n - qy.val = w + (h-v) := by change n - (t+v) = _; omega
    rw [hxs,hys]
    exact h0
  have hr := congrArg (alphabetRank (I n j)) he
  rw [(hPair.2.2.2.2 n hn j qx).1,(hPair.2.2.2.2 n hn j qy).2] at hr
  have hqy : qy.val = n / 2 := htm.trans hmiddle
  simp [hqy] at hr
  omega

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesPairs

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesCorridorLabels
section
                                       
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def corridorBaseLabel (b : ℕ) (t : ℤ) : ℤ := (b : ℤ) + 4*t

/-- The original side uses equally spaced ranks. The other side has a changed
middle letter or a slid window, with an increasing extension beyond it. -/
def initialCorridorLabel (b n : ℕ) (useSlide marked : Bool) (t : ℤ) : ℤ :=
  if marked then
    if useSlide then
      if 0 ≤ t ∧ t < (n : ℤ)+1 then corridorBaseLabel b (t+1)
      else if t = (n : ℤ)+1 then corridorBaseLabel b t + 1
      else corridorBaseLabel b t
    else corridorBaseLabel b t + if t = ((n/2 : ℕ) : ℤ) then 1 else 0
  else corridorBaseLabel b t

theorem initialCorridorLabel_bounds (b n : ℕ) (useSlide marked : Bool) (t : ℤ) :
    (b : ℤ)+4*t ≤ initialCorridorLabel b n useSlide marked t ∧
      initialCorridorLabel b n useSlide marked t ≤ (b : ℤ)+4*t+4 := by
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem initialCorridorLabel_strictMono (b n : ℕ) (useSlide marked : Bool) :
    StrictMono (initialCorridorLabel b n useSlide marked) := by
  intro t u h
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

/-- After the turnaround both paths use the same labelling. -/
def returnCorridorLabel (b n : ℕ) (e t : ℤ) : ℤ :=
  if 0 < e then
    if t < ((n:ℤ)+3)*e then corridorBaseLabel b (t-e) else corridorBaseLabel b t
  else
    if t < e then corridorBaseLabel b t else corridorBaseLabel b (t-e)

theorem returnCorridorLabel_strictMono (b n : ℕ) (e : ℤ) :
    StrictMono (returnCorridorLabel b n e) := by
  intro t u h
  unfold returnCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem returnedLabel_eq_initial (b n : ℕ) (e : ℤ) (q : Fin (n+1)) :
    returnCorridorLabel b n e (e+q.val) = corridorBaseLabel b q.val := by
  unfold returnCorridorLabel
  by_cases he : 0 < e
  · have hmul : (n : ℤ)+2 ≤ ((n : ℤ)+2)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have hq := q.isLt
    rw [if_pos he,if_pos (by rw [hsplit]; omega)]
    congr 1
    omega
  · rw [if_neg he,if_neg (by have hq := q.isLt; omega)]
    congr 1
    omega

theorem turnaroundLabels_agree (b n : ℕ) (useSlide marked : Bool)
    {e : ℤ} (he : e ≠ 0) (q : Fin (n+1)) :
    initialCorridorLabel b n useSlide marked (((n:ℤ)+3)*e + q.val) =
      returnCorridorLabel b n e (((n:ℤ)+3)*e + q.val) := by
  let t := ((n:ℤ)+3)*e + (q.val:ℤ)
  have hq := q.isLt
  by_cases hepos : 0 < e
  · have hmul : (n : ℤ)+3 ≤ ((n : ℤ)+3)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    have ht : (n:ℤ)+1 < t := by dsimp [t]; omega
    have htm : ¬ t < ((n:ℤ)+3)*e := by dsimp [t]; omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    unfold initialCorridorLabel returnCorridorLabel
    have hmid : ¬ t = (n:ℤ)/2 := by omega
    simp [hepos,htm,show ¬ (0 ≤ t ∧ t < (n:ℤ)+1) by omega,
      show ¬ t = (n:ℤ)+1 by omega,hmid] <;> omega
  · have hmul : ((n:ℤ)+2)*e ≤ -((n:ℤ)+2) := by
      simpa using mul_le_mul_of_nonneg_left (show e ≤ (-1:ℤ) by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have ht : t < e := by dsimp [t]; rw [hsplit]; omega
    have htneg : t < 0 := by omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    simp [initialCorridorLabel,returnCorridorLabel,hepos,ht,
      show ¬ 0 ≤ t by omega, show ¬ t = (n:ℤ)+1 by omega,
      show ¬ t = (n:ℤ)/2 by omega]

def corridorRadius (n : ℕ) (K : ℕ → ℕ) : ℕ :=
  (slidePeak (n+1)+1)*K n

theorem corridorPadding_slack {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) :
    4*(corridorRadius n K + (n+1) + K n)+4+slideLength N+1 ≤ b n := by
  have hL := slideLength_monotone hn
  have hb := hBounds.2.2.2 n
  rw [Nat.mul_assoc] at hb
  have hA : corridorRadius n K + (n+1) + K n ≤
      (slidePeak (n+1)+(n+1)+2)*(K n+1) := by
    unfold corridorRadius
    have hh : 0 ≤ (n+1)*K n := Nat.zero_le _
    nlinarith
  omega

theorem nearCenter_is_padding {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1)
    {z : ℤ} (hlo : (b n:ℤ)-4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)-4 ≤ z)
    (hhi : z ≤ (b n:ℤ)+4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4) :
    (slideLength N:ℤ) ≤ z ∧ z+(slideLength N:ℤ) < I.card := by
  have hSlack := corridorPadding_slack hBounds hn
  have hSlack' : 4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4+(slideLength N:ℤ)+1 ≤ b n := by
    exact_mod_cast hSlack
  rw [hI]
  push_cast
  omega

theorem padding_initialCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (useSlide marked : Bool) (p : ℤ)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (initialCorridorLabel (b n) n useSlide marked) p := by
  intro q
  obtain ⟨hlo,hhi⟩ := initialCorridorLabel_bounds (b n) n useSlide marked (p+(q.val:ℤ))
  have hq := q.isLt
  exact nearCenter_is_padding hBounds hn hI (by omega) (by omega)

theorem padding_returnCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (e p : ℤ)
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (returnCorridorLabel (b n) n e) p := by
  intro q
  apply nearCenter_is_padding hBounds hn hI <;>
  unfold returnCorridorLabel corridorBaseLabel <;>
  have hq := q.isLt <;>
  split_ifs <;> omega

theorem corridorRankWindow_at_zero {k : ℕ} (b : ℕ → ℕ) (j₀ j : Fin k)
    (useSlide second : Bool) (n : ℕ) (q : Fin (n+1)) :
    (initialCorridorLabel (b n) n useSlide (decide (second=true ∧ j=j₀)) (q.val:ℤ)).toNat =
    corridorRank b j₀ useSlide second n j q.val := by
  unfold initialCorridorLabel corridorRank corridorBaseLabel
  have hq := q.isLt
  by_cases h : second = true ∧ j=j₀
  · cases useSlide with
    | false =>
        by_cases hm : q.val = n/2
        · have hm' : (q.val:ℤ) = (n:ℤ)/2 := by omega
          simp [h,hm,hm'] <;> omega
        · have hm' : (q.val:ℤ) ≠ (n:ℤ)/2 := by omega
          simp [h,hm,hm'] <;> omega
    | true =>
        have hq' : (q.val:ℤ) < (n:ℤ)+1 := by omega
        simp [h,hq'] <;> omega
  · simp [h]
    omega

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesCorridorLabels

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesCorridorShell
section
                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem controlled_mul_position {K M : ℕ} {e z : ℤ}
    (he : -(K : ℤ) ≤ e ∧ e ≤ K) (hz : 0 ≤ z ∧ z ≤ M) :
    -((M : ℤ)*K) ≤ e*z ∧ e*z ≤ (M:ℤ)*K := by
  have hK : (0:ℤ) ≤ K := by positivity
  constructor
  · calc
      -((M:ℤ)*K) = (-(K:ℤ))*(M:ℤ) := by ring
      _ ≤ (-(K:ℤ))*z := mul_le_mul_of_nonpos_left hz.2 (by omega)
      _ ≤ e*z := mul_le_mul_of_nonneg_right he.1 hz.1
  · calc
      e*z ≤ (K:ℤ)*z := mul_le_mul_of_nonneg_right he.2 hz.1
      _ ≤ (K:ℤ)*M := mul_le_mul_of_nonneg_left hz.2 hK
      _ = (M:ℤ)*K := Int.mul_comm ..

theorem radius_controls_mul_position {n K0 : ℕ} (K : ℕ → ℕ) {e z : ℤ}
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hz : 0 ≤ z ∧ z ≤ K0) (hPeak : K0 ≤ slidePeak (n+1)) :
    -(corridorRadius n K : ℤ) ≤ e*z ∧ e*z ≤ corridorRadius n K := by
  obtain ⟨hlo,hhi⟩ := controlled_mul_position he hz
  have hle : (K0:ℤ)*K n ≤ corridorRadius n K := by
    exact_mod_cast (Nat.mul_le_mul_right (K n) (hPeak.trans (Nat.le_succ _)))
  omega

def corridorStartWord {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool) :
    PaddedSlideWord I (n+1) (slideLength N) :=
  paddedRankWindow I (n+1) (slideLength N)
    (initialCorridorLabel (b n) n useSlide marked)
    (initialCorridorLabel_strictMono (b n) n useSlide marked) 0
    (padding_initialCorridor hBounds hn hI useSlide marked 0 (by constructor <;> omega))

theorem corridorStartWord_rank {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool)
    (q : Fin (n+1)) :
    alphabetRank I (corridorStartWord hBounds hn I hI useSlide marked |>.val.val q) =
      (initialCorridorLabel (b n) n useSlide marked (q.val:ℤ)).toNat := by
  unfold corridorStartWord paddedRankWindow
  simpa only [rankWindow_rank,zero_add]

theorem corridorWord_processed {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) :
    Walk (paddedMove e) (slideSigns N (n+1))
      (corridorStartWord hBounds hn I hI useSlide marked)
      (corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hz : e=0
  · have hnmark : marked = false := by
      cases marked
      · rfl
      · exact (he0 rfl hz).elim
    subst marked
    subst e
    apply walk_of_sequence (p := fun _ => corridorStartWord hBounds hn I hI useSlide false)
    intro m hm
    cases hs : (slideSigns N (n+1))[m] <;>
      simpa [oriented,hs,paddedMove,unitSlideSigns] using
        (Walk.nil (R := paddedOverlap) (corridorStartWord hBounds hn I hI useSlide false))
  let s := slideSigns N n
  let p := n+2
  let a : ℤ := ((n:ℤ)+3)*e
  let F := initialCorridorLabel (b n) n useSlide marked
  let G := returnCorridorLabel (b n) n e
  let r := n+1
  let L := slideLength N
  let rad : ℤ := corridorRadius n K
  have hs : total s = 1 := total_slideSigns N n
  have hPrefix := prefix_slideSigns hn
  have hLeft (m : ℕ) :
      -rad ≤ 0+e*total ((copies s (p+1)).take m) ∧
        0+e*total ((copies s (p+1)).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    have hB : total ((copies s (p+1)).take m) ≤ (slidePeak (n+1):ℤ) := by
      change total ((copies s p.succ).take m) ≤ (slidePeak (n+1):ℤ)
      rw [slidePeak_succ]
      push_cast
      push_cast at hhi
      dsimp [p] at *
      omega
    simpa [rad] using radius_controls_mul_position K he ⟨hlo,hB⟩ (le_refl _)
  have hRight (m : ℕ) :
      -rad ≤ a+e*total ((copies (inverse s) p).take m) ∧
        a+e*total ((copies (inverse s) p).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    let z := (n:ℤ)+3 + total ((copies (inverse s) p).take m)
    have hOK : 0 ≤ z ∧ z ≤ (slidePeak (n+1):ℤ) := by
      dsimp [p,z] at *
      rw [slidePeak_succ]
      push_cast at *
      omega
    have hmul := radius_controls_mul_position K he hOK (le_refl _)
    have hReassoc : a+e*total ((copies (inverse s) p).take m) = e*z := by
      simp [a,z]
      ring
    rw [hReassoc]
    exact hmul
  have hpF : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L F x :=
    fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
  have hpG : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L G x :=
    fun x ha hb => padding_returnCorridor hBounds hn hI e x he ⟨ha,hb⟩
  have hTotalL : 0+e*total (copies s (p+1)) = a := by
    simp [total_copies,hs,a,p]
    push_cast
    ring
  have hTotalR : a+e*total (copies (inverse s) p) = e := by
    simp [total_copies,total_inverse,hs,a,p]
    push_cast
    ring
  have hwL := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
    0 e (copies s (p+1)) (-rad) rad hLeft hpF
  have hwR := paddedRankWindow_macroWalk (returnCorridorLabel_strictMono (b n) n e)
    a e (copies (inverse s) p) (-rad) rad hRight hpG
  have hLeftEnd : RankPadding I r L F (0+e*total (copies s (p+1))) := hpF _
    (by simpa using (hLeft (copies s (p+1)).length).1)
    (by simpa using (hLeft (copies s (p+1)).length).2)
  have hRightStart : RankPadding I r L G a := hpG _
    (by simpa [total] using (hRight 0).1) (by simpa [total] using (hRight 0).2)
  have hRightEnd : RankPadding I r L G (a+e*total (copies (inverse s) p)) := hpG _
    (by simpa using (hRight (copies (inverse s) p).length).1)
    (by simpa using (hRight (copies (inverse s) p).length).2)
  have hGlue :=
    paddedRankWindow_ext (hF := initialCorridorLabel_strictMono (b n) n useSlide marked)
      (hG := returnCorridorLabel_strictMono (b n) n e) (hI := hLeftEnd)
      (hJ := hRightStart) (fun q => by
        rw [hTotalL]
        exact turnaroundLabels_agree (b n) n useSlide marked hz q)
  have hEnd :=
    paddedRankWindow_ext (hF := returnCorridorLabel_strictMono (b n) n e)
      (hG := initialCorridorLabel_strictMono (b n) n useSlide false) (hI := hRightEnd)
      (hJ := padding_initialCorridor hBounds hn hI useSlide false 0 (by constructor <;> omega))
      (fun q => by
        rw [hTotalR]
        simpa [initialCorridorLabel] using returnedLabel_eq_initial (b n) n e q)
  rw [hGlue] at hwL
  rw [hEnd] at hwR
  rw [slideSigns_succ hn]
  exact hwL.append hwR

theorem walk_replay_of_common_endpoint {V : Type*} {R : V → V → Prop}
    {s : List Bool} {x y : V} (hx : Walk R s x x) (hy : Walk R s y x) (r : ℕ) :
    Walk R (extendSigns s r) y x := (hy.append (hx.repeat r)).append (hx.reverse.repeat r)

theorem corridorWord_walk {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) (l : ℕ) (hl : N ≤ l) :
    ∃ z : PaddedSlideWord I (n+1) (slideLength N),
      Walk (paddedMove e) (slideSigns N l) (corridorStartWord hBounds hn I hI useSlide marked) z ∧
      (n < l → z = corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hnl : n < l
  · refine ⟨corridorStartWord hBounds hn I hI useSlide false,?_,fun _ => rfl⟩
    have hproc (side : Bool) (hside : side = true → e ≠ 0) :=
      corridorWord_processed hBounds hn I hI useSlide side e he hside
    have hx : Walk (paddedMove e) (slideSigns N (n+1))
        (corridorStartWord hBounds hn I hI useSlide false)
        (corridorStartWord hBounds hn I hI useSlide false) :=
      hproc false (by simp)
    have hy := hproc marked he0
    have hb : n + 1 ≤ l := by omega
    clear hl hnl
    induction l, hb using Nat.le_induction with
    | base => exact hy
    | succ l hl ih =>
        have hloop (r : ℕ) (hr : n+1 ≤ r) :
            Walk (paddedMove e) (slideSigns N r) (corridorStartWord hBounds hn I hI useSlide false)
              (corridorStartWord hBounds hn I hI useSlide false) := by
          induction r, hr using Nat.le_induction with
          | base => exact hx
          | succ r hr hr' =>
              rw [slideSigns_succ (by omega : N ≤ r)]
              exact hr'.extend (r+2)
        rw [slideSigns_succ (by omega : N ≤ l)]
        exact walk_replay_of_common_endpoint (hloop l hl) ih (l+2)
  · let F := initialCorridorLabel (b n) n useSlide marked
    let rad : ℤ := corridorRadius n K
    let r := n+1
    have hB (m : ℕ) : -rad ≤ 0+e*total ((slideSigns N l).take m) ∧
        0+e*total ((slideSigns N l).take m) ≤ rad := by
      simpa [rad] using radius_controls_mul_position K he (prefix_slideSigns hl m)
        (slidePeak_monotone (show l ≤ n+1 by omega))
    have hp : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r (slideLength N) F x :=
      fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
    have hw := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
      0 e (slideSigns N l) (-rad) rad hB hp
    exact ⟨_,hw,fun h => (hnl h).elim⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesCorridorShell

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTailData
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev CorridorTail {k : ℕ} (I : SlideAlphabets k) (N : ℕ) (j : Fin k) :=
  ∀ n : {n : ℕ // N ≤ n}, PaddedSlideWord (I n.val j) (n.val+1) (slideLength N)

abbrev CorridorTailProduct {k : ℕ} (I : SlideAlphabets k) (N : ℕ) :=
  ∀ j : Fin k, CorridorTail I N j

noncomputable def corridorTester {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : TesterSpace k :=
  slideBoxDecode hI (fun n j =>
    if h : N ≤ n then
      ⟨fun q => (w j ⟨n,h⟩).val.val ⟨q.val,by simpa only [Nat.zero_add] using q.isLt⟩,
        fun _ _ hq => (w j ⟨n,h⟩).val.property.1 hq,
        fun _ => (w j ⟨n,h⟩).val.property.2 _⟩
    else slideBoxEncode hHead n j)

theorem corridorTester_mem {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : corridorTester hI hHead w ∈ slideBox I :=
  slideBoxDecode_mem hI _

theorem corridorTester_tail_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) (j : Fin k) (n : ℕ) (hn : N ≤ n) :
    shellWord ((corridorTester hI hHead w) j) n = (w j ⟨n,hn⟩).val.val := by
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [hn]

theorem corridorTester_head_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) :
    agreeBefore N (corridorTester hI hHead w) head := by
  intro n hn j
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [Nat.not_le_of_lt hn,slideBoxEncode]

theorem corridorTester_paddedSlide {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    {x y : CorridorTailProduct I N} (j : Fin k) (hOther : ∀ i, i ≠ j → x i = y i)
    (hMove : ∀ n : {n : ℕ // N ≤ n}, paddedOverlap (x j n) (y j n)) :
    paddedSlide I N j (corridorTester hI hHead x) (corridorTester hI hHead y) := by
  have hInit : agreeBefore N (corridorTester hI hHead x) (corridorTester hI hHead y) :=
    fun n hn i => (corridorTester_head_word hI hHead x n hn i).trans
      (corridorTester_head_word hI hHead y n hn i).symm
  refine ⟨corridorTester_mem hI hHead x,corridorTester_mem hI hHead y,⟨hInit,?_,?_⟩,?_⟩
  · intro i hi
    apply shellWords_injective
    intro n
    by_cases hn : N ≤ n
    · rw [corridorTester_tail_word hI hHead x i n hn,corridorTester_tail_word hI hHead y i n hn,hOther i hi]
    · exact hInit n (Nat.lt_of_not_le hn) i
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact (hMove ⟨n,hn⟩).1 q.castSucc q.succ rfl
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact ⟨(x j ⟨n,hn⟩).property q,(y j ⟨n,hn⟩).property q⟩

def canonicalCorridorTail {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (N : ℕ) (j₀ : Fin k) (useSlide second : Bool) : CorridorTailProduct I N :=
  fun j n => corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) useSlide
    (decide (second = true ∧ j = j₀))

theorem canonicalCorridorTail_tester_eq {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    {head : TesterSpace k} (hHead : head ∈ slideBox I) (j₀ : Fin k) (useSlide second : Bool)
    (x : TesterSpace k) (hx : x ∈ slideBox I) (hInit : agreeBefore N x head)
    (hrank : ∀ n ≥ N, ∀ j : Fin k, ∀ q : Fin (n+1),
      alphabetRank (I n j) (shellWord (x j) n q) = corridorRank b j₀ useSlide second n j q.val) :
    corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide second) = x := by
  let w := canonicalCorridorTail hI hBounds N j₀ useSlide second
  funext j
  apply shellWords_injective
  intro n
  by_cases hn : N ≤ n
  · funext q
    apply alphabetRank_injectiveOn (I n j) (corridorTester_mem hI hHead w n j q) (hx n j q)
    rw [hrank n hn j q, corridorTester_tail_word hI hHead w j n hn]
    change alphabetRank (I n j)
      (corridorStartWord hBounds hn (I n j) (hI.1 n j) useSlide
        (decide (second = true ∧ j = j₀)) |>.val.val q) = _
    rw [corridorStartWord_rank,corridorRankWindow_at_zero]
  · exact (corridorTester_head_word hI hHead w n (Nat.lt_of_not_le hn) j).trans
      (hInit n (Nat.lt_of_not_le hn) j).symm

theorem canonicalCorridorTail_tester_pair {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j₀ : Fin k} {useSlide : Bool} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j₀ useSlide x y)
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (hHead : head ∈ slideBox I) :
    corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide false) = x ∧
      corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide true) = y := by
  obtain ⟨hx,hy,hxHead,hyHead,hRanks⟩ := hPair
  refine ⟨canonicalCorridorTail_tester_eq hI hBounds hHead j₀ _ _ x hx hxHead ?_,
    canonicalCorridorTail_tester_eq hI hBounds hHead j₀ _ _ y hy hyHead ?_⟩
  · intro n hn j q
    simpa [corridorRank] using (hRanks n hn j q).1
  · intro n hn j q
    have h := (hRanks n hn j q).2
    by_cases hJ : j=j₀
    · cases useSlide <;> simp [corridorRank,hJ] at * <;> omega
    · simpa [corridorRank,hJ] using h

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesTailData

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesRank
section
                                  
                                                     
                                                    

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def slideLinearMap {D k : ℕ} (T : SlideMatrix D k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun := slideMatReal T
  map_add' := by
    intro a b
    funext i
    simp only [slideMatReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    funext i
    change (∑ j : Fin k, (T i j : ℝ) * (r * a j)) = r * ∑ j : Fin k, (T i j : ℝ) * a j
    rw [Finset.mul_sum]
    congr 1
    funext j
    ring

theorem slide_image_rank_bound {D k : ℕ} (hk : 1 ≤ k) (T : SlideMatrix D k)
    (hinj : Function.Injective (slideMatReal T))
    (hOrthant : ∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) :
    k ≤ D - 1 := by
  have hlin : Function.Injective (slideLinearMap T) := hinj
  have hle : k ≤ D := by
    simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hlin
  let i₀ : Fin D := ⟨0,by omega⟩
  have hproper : LinearMap.range (slideLinearMap T) ≠ ⊤ := by
    intro h
    have hOne : (fun _ : Fin D => (1 : ℝ)) ∈ LinearMap.range (slideLinearMap T) := by
      rw [h]
      exact Submodule.mem_top
    have hzero := hOrthant _ hOne (fun _ => by norm_num)
    have hz : (1 : ℝ) = 0 := congrFun hzero i₀
    norm_num at hz
  have hlt := Submodule.finrank_lt hproper
  rw [LinearMap.finrank_range_of_inj hlin, Module.finrank_fin_fun, Module.finrank_fin_fun] at hlt
  omega

theorem slideMatrix_columns_bound {k D N : ℕ} {a a' : Fin k → Quadrant D}
    (hCrop : ∀ j i, a j i ≤ cropBound N ∧ a' j i ≤ cropBound N) :
    ∀ i j, (slideMatrix a a' i j).natAbs ≤ cropBound N := by
  intro i j
  obtain ⟨ha,hb⟩ := hCrop j i
  change ((a' j i : ℤ) - (a j i : ℤ)).natAbs ≤ cropBound N
  omega

/-- The endpoint transport needed when a prescribed displacement is nonnegative. -/
def PositiveCorridorTransport {k D : ℕ} {A : Type*}
    (f : TesterSpace k → Quadrant D → A) (b K : ℕ → ℕ)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D) :
    Prop :=
  ∀ c : IntSite k, coefficientWithin (slideMatrix a a') N (K N) c →
    (∀ i, 0 ≤ slideMatInt (slideMatrix a a') c i) →
    ∀ (j : Fin k), c j ≠ 0 → ∀ x y : TesterSpace k, corridorPair I head b N j false x y →
    ∀ v : Quadrant D, (∀ i, 2 * K N ≤ v i) → ∀ l ≥ N,
    ∃ x' y' : TesterSpace k, x' ∈ slideBox I ∧ y' ∈ slideBox I ∧ agreeBefore l x' y' ∧
      f x v = f x' (fun i => v i + (slideMatInt (slideMatrix a a') c i).toNat) ∧
      f y v = f y' (fun i => v i + (slideMatInt (slideMatrix a a') c i).toNat)

theorem agreeBefore_of_le {k n m : ℕ} {p q : TesterSpace k} (h : agreeBefore m p q) (hle : n ≤ m) :
    agreeBefore n p q := fun i hi j => h i (hi.trans_le hle) j

theorem stabilized_displacements_rank_of_positive_transport {k D : ℕ} (hk : 1 ≤ k)
    {A : Type*} [MeasurableSpace A]
    (f : TesterSpace k → Quadrant D → A)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a')
    (hTransport : PositiveCorridorTransport f b K I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧ k ≤ D - 1 := by
  classical
  dsimp only
  obtain ⟨hI,hhead,hN,hCont,_,hCrop,_⟩ := hStabilized
  let T := slideMatrix a a'
  have hBad : ¬ badSlideMatrix T := by
    intro hbad
    obtain ⟨c,hc,hnonneg,hWithin⟩ :=
      hChoices N hN T (slideMatrix_columns_bound hCrop) hbad
    have hsupport : ∃ j, c j ≠ 0 := by
      by_contra! h
      apply hc
      funext j
      exact h j
    obtain ⟨j,hj⟩ := hsupport
    obtain ⟨x,y,hxy⟩ := exists_corridorPair hI hBounds hhead N j false
    have hEq (v : Quadrant D) (hv : ∀ i, 2 * K N ≤ v i) : f x v = f y v := by
      apply hInjective
      funext p
      let w : Quadrant D := fun i => v i + (slideMatInt T c i).toNat
      obtain ⟨l,hl⟩ := slideBox_uniform_prefix hI (hCont w p)
      obtain ⟨x',y',hx',hy',hagree,hx,hy⟩ :=
        hTransport c hWithin hnonneg j hj x y hxy v hv (max l N) (le_max_right _ _)
      change f x v = f x' w at hx
      change f y v = f y' w at hy
      rw [hx,hy]
      exact hl x' y' hx' hy' (agreeBefore_of_le hagree (le_max_left _ _))
    have hRelated : ShiftRel D A (f x) (f y) := by
      refine ⟨fun _ => 2 * K N,fun _ => 2 * K N,?_⟩
      funext v
      exact hEq _ (fun i => Nat.le_add_left (2 * K N) (v i))
    exact corridorPair_not_testerRel hxy ((hReduces _ _).mpr hRelated)
  have hInject : Function.Injective (slideMatReal T) :=
    not_not.mp (fun h => hBad (Or.inl h))
  have hOrthant : ∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0 := by
    intro v hv hnonneg
    by_contra hv'
    exact hBad (Or.inr ⟨v,hv,hv',hnonneg⟩)
  exact ⟨hInject,hOrthant,slide_image_rank_bound hk T hInject hOrthant⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesRank

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTransportUnits
section
                                     
                                 

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def quadrantOfIntSite {D : ℕ} (v : IntSite D) : Quadrant D := fun i => (v i).toNat

def siteShiftBy {D : ℕ} (v t : IntSite D) (n : ℤ) : IntSite D := fun i => v i+n*t i

theorem symbol_of_cropWitness {D : ℕ} {A : Type*} {x y : Quadrant D → A} {a b : Quadrant D}
    (h : forward a x = forward b y) (v : IntSite D)
    (hv : ∀ i, (a i : ℤ) ≤ v i) :
    x (quadrantOfIntSite v) =
      y (quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ)))) := by
  let w : Quadrant D := fun i => (v i).toNat-a i
  have he : x (w+a) = y (w+b) := congrFun h w
  have ha : w+a = quadrantOfIntSite v := by
    funext i
    change (v i).toNat - a i + a i = (v i).toNat
    have := hv i
    omega
  have hb : w+b = quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ))) := by
    funext i
    change (v i).toNat - a i + b i = (v i+((b i:ℤ)-(a i:ℤ))).toNat
    have := hv i
    omega
  rw [ha,hb] at he
  exact he

def paddedTailAdjacent {k N : ℕ} {I : SlideAlphabets k} (j : Fin k)
    (X Y : CorridorTailProduct I N) : Prop :=
  (∀ i : Fin k, i ≠ j → X i = Y i) ∧
    ∀ n : {n : ℕ // N ≤ n}, paddedOverlap (X j n) (Y j n)

theorem one_component_corridor {k N : ℕ} {I : SlideAlphabets k}
    {j : Fin k} {X Y : CorridorTailProduct I N} {e : ℤ}
    (hOther : ∀ i, i ≠ j → X i = Y i)
    (hWalk : ∀ n : {n : ℕ // N ≤ n}, paddedMove e (X j n) (Y j n)) :
    Walk (paddedTailAdjacent j) (unitSlideSigns e) X Y := by
  classical
  let update (w : CorridorTail I N j) : CorridorTailProduct I N := Function.update X j w
  have hw : Walk (fun x y : CorridorTail I N j => ∀ n, paddedOverlap (x n) (y n))
      (unitSlideSigns e) (X j) (Y j) := Walk.pi hWalk
  have hm := hw.map update (fun U V huv => show paddedTailAdjacent j (update U) (update V) from
    ⟨fun i hi => by simp [update,Function.update_of_ne hi],fun n => by simpa [update] using huv n⟩)
  have hX : update (X j) = X := Function.update_eq_self _ _
  have hY : update (Y j) = Y := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [update]
    · simp [update,Function.update_of_ne hi,hOther i hi]
  rwa [hX,hY] at hm

theorem paddedTail_edge_transport {k D : ℕ} {A : Type*} {f : TesterSpace k → Quadrant D → A}
    {code : A → Cantor} {b Q : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {a b' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a b')
    (j : Fin k) {X Y : CorridorTailProduct I N} {sgn : Bool}
    (hAdj : oriented (paddedTailAdjacent j) sgn X Y) (v : IntSite D)
    (hv : ∀ i, (cropBound N:ℤ) ≤ v i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (step sgn))) := by
  dsimp only
  have hCrop j i := hStab.2.2.2.2.2.1 j i
  cases sgn
  · have hSlide := corridorTester_paddedSlide hStab.1 hStab.2.1 j hAdj.1 hAdj.2
    have hW := hStab.2.2.2.2.2.2 j _ _ (corridorTester_head_word hStab.1 hStab.2.1 Y) hSlide
    have hEq := symbol_of_cropWitness hW.symm v (fun i =>
      (show (b' j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrop j i).2).trans (hv i))
    convert hEq using 2
    funext i
    unfold quadrantOfIntSite siteShiftBy slideMatrix step
    simp
  · have hSlide := corridorTester_paddedSlide hStab.1 hStab.2.1 j hAdj.1 hAdj.2
    have hW := hStab.2.2.2.2.2.2 j _ _ (corridorTester_head_word hStab.1 hStab.2.1 X) hSlide
    have hEq := symbol_of_cropWitness hW v (fun i =>
      (show (a j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrop j i).1).trans (hv i))
    have hSite :
        siteShiftBy v (fun i => slideMatrix a b' i j) (step true) =
          (fun i => v i+((b' j i:ℤ)-(a j i:ℤ))) := by
      funext i
      simp [siteShiftBy,slideMatrix,step]
    rw [hSite]
    exact hEq

theorem paddedTail_walk_transport {k D : ℕ} {A : Type*} {f : TesterSpace k → Quadrant D → A}
    {code : A → Cantor} {b Q : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {a b' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a b')
    (j : Fin k) {X Y : CorridorTailProduct I N} {s : List Bool}
    (hWalk : Walk (paddedTailAdjacent j) s X Y) (v : IntSite D)
    (hv : ∀ m i, (cropBound N:ℤ) ≤ siteShiftBy v (fun i => slideMatrix a b' i j)
      (total (s.take m)) i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (total s))) := by
  let t : IntSite D := fun i => slideMatrix a b' i j
  change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (total s)))
  induction hWalk generalizing v with
  | nil w =>
      have hz : siteShiftBy v t 0 = v := by
        funext i
        simp [siteShiftBy]
      rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
      let w := siteShiftBy v t (step sign)
      have hStep0 (i : Fin D) : (cropBound N:ℤ) ≤ v i := by
        simpa [siteShiftBy,total] using hv 0 i
      have hOne := paddedTail_edge_transport hStab j he v hStep0
      have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
          siteShiftBy v t (total ((sign :: s).take (m+1))) := by
        funext i
        change v i + step sign*t i+total (s.take m)*t i =
          v i+(step sign+total (s.take m))*t i
        ring
      have hTailDeep (m : ℕ) (i : Fin D) :
          (cropBound N:ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
        rw [hAdd]
        exact hv (m+1) i
      have hLong := ih w hTailDeep
      change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite w) at hOne
      rw [hOne,hLong]
      have hFull := hAdd s.length
      rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
      rw [hFull]

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesTransportUnits

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTransportMacro
section
                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def corridorMacro {k N : ℕ} {I : SlideAlphabets k} (c : IntSite k)
    (X Y : CorridorTailProduct I N) : Prop :=
  ∀ j n, paddedMove (c j) (X j n) (Y j n)

def prefixCoefficients {k : ℕ} (c : IntSite k) (m : ℕ) : IntSite k :=
  fun j => if j.val < m then c j else 0

def mixCorridorTail {k N : ℕ} {I : SlideAlphabets k}
    (X Y : CorridorTailProduct I N) (m : ℕ) : CorridorTailProduct I N :=
  fun j => if j.val < m then Y j else X j

theorem slideMatInt_add {D k : ℕ} (T : SlideMatrix D k) (c e : IntSite k) :
    slideMatInt T (c+e) = slideMatInt T c + slideMatInt T e := by
  funext i
  simp [slideMatInt,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem slideMatInt_single {D k : ℕ} (T : SlideMatrix D k) (j : Fin k) (e : ℤ) (i : Fin D) :
    slideMatInt T (Pi.single j e) i = T i j * e := by
  unfold slideMatInt
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem slideMatInt_neg {D k : ℕ} (T : SlideMatrix D k) (c : IntSite k) :
    slideMatInt T (-c) = -slideMatInt T c := by
  funext i
  simp [slideMatInt,Pi.neg_apply]

theorem coefficientNorm_neg {k : ℕ} (c : IntSite k) :
    coefficientNorm (-c) = coefficientNorm c := by
  simp [coefficientNorm,Pi.neg_apply]

theorem natAbs_sum_bound {ι : Type*} {s : Finset ι} (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left hs _)

theorem slideMatInt_natAbs_bound {D k : ℕ} (T : SlideMatrix D k) (J : ℕ)
    (hT : ∀ i j, (T i j).natAbs ≤ J) (c : IntSite k) (i : Fin D) :
    (slideMatInt T c i).natAbs ≤ J * coefficientNorm c := by
  unfold slideMatInt coefficientNorm
  rw [Finset.mul_sum]
  exact (natAbs_sum_bound _).trans (Finset.sum_le_sum fun j _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (hT i j))

theorem natAbs_total_unitSlideSigns_le (e : ℤ) (m : ℕ) :
    (total ((unitSlideSigns e).take m)).natAbs ≤ e.natAbs := by
  obtain ⟨ha,hb⟩ := prefix_total_unitSlideSigns e m
  by_cases he : 0 ≤ e
  · rw [min_eq_left he] at ha
    rw [max_eq_right he] at hb
    omega
  · rw [min_eq_right (by omega : e ≤ 0)] at ha
    rw [max_eq_left (by omega : e ≤ 0)] at hb
    omega

theorem prefixCoefficients_add_single {k : ℕ} (c : IntSite k) (j : Fin k) :
    prefixCoefficients c (j.val+1) = prefixCoefficients c j.val + Pi.single j (c j) := by
  classical
  funext i
  by_cases hi : i=j
  · subst i
    simp [prefixCoefficients]
  · have hval : i.val ≠ j.val := fun h => hi (Fin.ext h)
    have hiff : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp [prefixCoefficients,hiff,Pi.single_eq_of_ne hi]

theorem coefficientNorm_prefix_add_single {k : ℕ}
    (c : IntSite k) (j : Fin k) (z : ℤ) (hz : z.natAbs ≤ (c j).natAbs) :
    coefficientNorm (prefixCoefficients c j.val + Pi.single j z) ≤ coefficientNorm c := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=j
  · subst i
    simpa [prefixCoefficients] using hz
  · simp only [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero,prefixCoefficients]
    split <;> simp

theorem corridorMacro_forward_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} (hMove : corridorMacro c X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (v + slideMatInt (slideMatrix a a') c)) := by
  classical
  let T := slideMatrix a a'
  let s (m : ℕ) : IntSite D := v + slideMatInt T (prefixCoefficients c m)
  let w (m : ℕ) := mixCorridorTail X Y m
  have hT := slideMatrix_columns_bound hStab.2.2.2.2.2.1
  have hCrop : cropBound N ≤ K N := (hBounds.2.2.1 N hStab.2.2.1).2
  have hAll (m : ℕ) (hm : m ≤ k) :
      f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
        f (corridorTester hStab.1 hStab.2.1 (w m)) (quadrantOfIntSite (s m)) := by
    induction m with
    | zero =>
      have hw : w 0 = X := by funext j; simp [w,mixCorridorTail]
      have hs : s 0 = v := by funext i; simp [s,slideMatInt,prefixCoefficients]
      rw [hw,hs]
    | succ m ih =>
      let j : Fin k := ⟨m,by omega⟩
      have hOther (j' : Fin k) (hj' : j' ≠ j) : w m j' = w (m+1) j' := by
        have hVal : j'.val ≠ m := fun h => hj' (Fin.ext h)
        have hIff : j'.val < m ↔ j'.val < m+1 := by omega
        simp [w,mixCorridorTail,hIff]
      have hMoves (n : {n : ℕ // N ≤ n}) : paddedMove (c j) (w m j n) (w (m+1) j n) := by
        simpa [w,mixCorridorTail,j] using hMove j n
      have hWalk := one_component_corridor hOther hMoves
      have hSite (z : ℤ) : siteShiftBy (s m) (fun i => T i j) z =
          v + slideMatInt T (prefixCoefficients c m + Pi.single j z) := by
        funext i
        rw [slideMatInt_add]
        simp only [siteShiftBy,s,Pi.add_apply,slideMatInt_single]
        ring
      have hDeep (r : ℕ) (i : Fin D) :
          (cropBound N : ℤ) ≤ siteShiftBy (s m) (fun i => slideMatrix a a' i j)
            (total ((unitSlideSigns (c j)).take r)) i := by
        rw [show (fun i => slideMatrix a a' i j) = (fun i => T i j) from rfl,hSite]
        let z := total ((unitSlideSigns (c j)).take r)
        let e := prefixCoefficients c m + Pi.single j z
        have hz := natAbs_total_unitSlideSigns_le (c j) r
        have he : coefficientNorm e ≤ coefficientNorm c := coefficientNorm_prefix_add_single c j z hz
        have hDisp : (slideMatInt T e i).natAbs ≤ K N :=
          (slideMatInt_natAbs_bound T (cropBound N) hT e i).trans
            ((Nat.mul_le_mul_left _ he).trans hCoefficient.2.2)
        change (cropBound N : ℤ) ≤ v i + slideMatInt T e i
        have := hv i
        omega
      have hEq := paddedTail_walk_transport hStab j hWalk (s m) hDeep
      change _ = f (corridorTester hStab.1 hStab.2.1 (w (m+1)))
        (quadrantOfIntSite (siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))))) at hEq
      have hEnd : siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))) = s (m+1) := by
        rw [total_unitSlideSigns,hSite,← prefixCoefficients_add_single c j]
      rw [hEnd] at hEq
      exact (ih (Nat.le_of_succ_le hm)).trans hEq
  have hw : w k = Y := by funext j; simp [w,mixCorridorTail,j.isLt]
  have hs : prefixCoefficients c k = c := by funext j; simp [prefixCoefficients,j.isLt]
  simpa only [hw,s,hs] using hAll k le_rfl

theorem corridorMacro_reverse {k N : ℕ} {I : SlideAlphabets k} {c : IntSite k}
    {X Y : CorridorTailProduct I N} (h : corridorMacro c X Y) : corridorMacro (-c) Y X := by
  intro j n
  have hw := (h j n).reverse
  simpa only [inverse_unitSlideSigns,Pi.neg_apply] using hw

theorem corridorMacro_edge_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} {sgn : Bool} (hMove : oriented (corridorMacro c) sgn X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (step sgn))) := by
  cases sgn
  · have hNeg : coefficientWithin (slideMatrix a a') N (K N) (-c) := by
      simpa [coefficientWithin,coefficientNorm_neg,slideMatInt_neg,Pi.neg_apply] using hCoefficient
    have hEq := corridorMacro_forward_transport hStab hBounds (-c) hNeg (corridorMacro_reverse hMove) v hv
    rw [slideMatInt_neg] at hEq
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step false) =
        v + (-slideMatInt (slideMatrix a a') c) := by funext i; simp [siteShiftBy,step]
    rwa [hSite]
  · have hEq := corridorMacro_forward_transport hStab hBounds c hCoefficient hMove v hv
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step true) =
        v + slideMatInt (slideMatrix a a') c := by funext i; simp [siteShiftBy,step]
    rwa [hSite]

theorem corridorMacro_walk_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} {s : List Bool} (hWalk : Walk (corridorMacro c) s X Y)
    (v : IntSite D) (hv : ∀ m i, (2 * K N : ℤ) ≤
      siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (s.take m)) i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (total s))) := by
  let t := slideMatInt (slideMatrix a a') c
  induction hWalk generalizing v with
  | nil w =>
    have hz : siteShiftBy v t 0 = v := by funext i; simp [siteShiftBy]
    rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
    let w := siteShiftBy v t (step sign)
    have hStep0 (i : Fin D) : (2 * K N : ℤ) ≤ v i := by
      simpa [siteShiftBy,total] using hv 0 i
    have hOne := corridorMacro_edge_transport hStab hBounds c hCoefficient he v hStep0
    have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
        siteShiftBy v t (total ((sign :: s).take (m+1))) := by
      funext i
      change v i + step sign*t i+total (s.take m)*t i =
        v i+(step sign+total (s.take m))*t i
      ring
    have hTailDeep (m : ℕ) (i : Fin D) :
        (2 * K N : ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
      rw [hAdd]
      exact hv (m+1) i
    have hLong := ih w hTailDeep
    change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite w) at hOne
    rw [hOne,hLong]
    have hFull := hAdd s.length
    rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
    rw [hFull]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesTransportMacro

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTransport
section
                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def CorridorTransport {k D : ℕ} {A : Type*}
    (f : TesterSpace k → Quadrant D → A) (b K : ℕ → ℕ)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D) :
    Prop :=
  ∀ c : IntSite k, coefficientWithin (slideMatrix a a') N (K N) c →
    ∀ (j₀ : Fin k), c j₀ ≠ 0 → ∀ useSlide : Bool,
    ∀ x y : TesterSpace k, corridorPair I head b N j₀ useSlide x y →
    ∀ l ≥ N, ∃ p q : TesterSpace k, p ∈ slideBox I ∧ q ∈ slideBox I ∧ agreeBefore l p q ∧
      (let t := slideMatInt (slideMatrix a a') c
      ∀ v : IntSite D, (∀ m i, (2 * K N : ℤ) ≤ siteShiftBy v t (total ((slideSigns N l).take m)) i) →
        f x (quadrantOfIntSite v) = f p (quadrantOfIntSite (v+t)) ∧
        f y (quadrantOfIntSite v) = f q (quadrantOfIntSite (v+t)))

theorem corridorTransport_of_stabilization {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a') (hBounds : slideBounds b K) :
    CorridorTransport f b K I head N a a' := by
  classical
  intro c hC j₀ hj₀ useSlide x y hPair l hl
  let X (side : Bool) := canonicalCorridorTail hStab.1 hBounds N j₀ useSlide side
  let F := corridorTester (N := N) hStab.1 hStab.2.1
  have hCoeff (j : Fin k) {n : ℕ} (hn : N ≤ n) : -(K n : ℤ) ≤ c j ∧ c j ≤ K n := by
    have h₁ : (c j).natAbs ≤ coefficientNorm c :=
      Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h := h₁.trans (hC.1.trans (hBounds.1 hn))
    omega
  have hex (side : Bool) (j : Fin k) (n : {n : ℕ // N ≤ n}) :
      ∃ z : PaddedSlideWord (I n.val j) (n.val+1) (slideLength N),
        Walk (paddedMove (c j)) (slideSigns N l) (X side j n) z ∧
        (n.val < l → z = X false j n) := by
    let flag := decide (side = true ∧ j = j₀)
    have hFlag (h : flag = true) : c j ≠ 0 := by
      have hEq := (of_decide_eq_true h).2
      simpa [hEq] using hj₀
    obtain ⟨z,hWalk,hSame⟩ := corridorWord_walk hBounds n.property (I n.val j)
      (hStab.1.1 n.val j) useSlide flag (c j) (hCoeff j n.property) hFlag l hl
    exact ⟨z,hWalk,fun hn => by simpa [X,canonicalCorridorTail] using hSame hn⟩
  choose Z hWalk hSame using hex
  have hPath (side : Bool) : Walk (corridorMacro c) (slideSigns N l) (X side) (Z side) := by
    exact Walk.pi (fun j => Walk.pi (hWalk side j))
  have hag : agreeBefore l (F (Z false)) (F (Z true)) := by
    intro n hn j
    by_cases hN : N ≤ n
    · change shellWord (F (Z false) j) n = shellWord (F (Z true) j) n
      unfold F
      rw [corridorTester_tail_word hStab.1 hStab.2.1 (Z false) j n hN,
        corridorTester_tail_word hStab.1 hStab.2.1 (Z true) j n hN,
        hSame false j ⟨n,hN⟩ hn,hSame true j ⟨n,hN⟩ hn]
    · exact (corridorTester_head_word hStab.1 hStab.2.1 (Z false) n (by omega) j).trans
        (corridorTester_head_word hStab.1 hStab.2.1 (Z true) n (by omega) j).symm
  refine ⟨F (Z false),F (Z true),corridorTester_mem hStab.1 hStab.2.1 _,
    corridorTester_mem hStab.1 hStab.2.1 _,hag,?_⟩
  dsimp only
  intro v hv
  have hPairEq := canonicalCorridorTail_tester_pair hPair hStab.1 hBounds hStab.2.1
  have hEnd : siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (slideSigns N l)) =
      v + slideMatInt (slideMatrix a a') c := by
    funext i
    simp [siteShiftBy,total_slideSigns]
  have hx := corridorMacro_walk_transport hStab hBounds c hC (hPath false) v hv
  have hy := corridorMacro_walk_transport hStab hBounds c hC (hPath true) v hv
  rw [hEnd] at hx hy
  constructor
  · simpa [X,F,hPairEq.1] using hx
  · simpa [X,F,hPairEq.2] using hy

theorem positiveCorridorTransport_of_corridorTransport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A}
    {b K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (h : CorridorTransport f b K I head N a a') :
    PositiveCorridorTransport f b K I head N a a' := by
  intro c hC ht j hj x y hPair v hv l hl
  let t := slideMatInt (slideMatrix a a') c
  let w : IntSite D := fun i => v i
  obtain ⟨p,q,hp,hq,hag,hTrans⟩ := h c hC j hj false x y hPair l hl
  have hDeep (m : ℕ) (i : Fin D) :
      (2 * K N : ℤ) ≤ siteShiftBy w t (total ((slideSigns N l).take m)) i := by
    have hvi : (2 * K N : ℤ) ≤ v i := by exact_mod_cast hv i
    have hNon := mul_nonneg (prefix_slideSigns hl m).1 (ht i)
    exact hvi.trans (le_add_of_nonneg_right hNon)
  have h₁ : quadrantOfIntSite w = v := by funext i; simp [quadrantOfIntSite,w]
  have h₂ : quadrantOfIntSite (w+t) = fun i => v i+(t i).toNat := by
    funext i
    change ((v i : ℤ)+t i).toNat = v i+(t i).toNat
    have hn : 0 ≤ t i := ht i
    omega
  have hh := hTrans w hDeep
  rw [h₁,h₂] at hh
  exact ⟨p,q,hp,hq,hag,hh⟩

theorem stabilized_displacements_rank_proof (k D : ℕ) (hk : 1 ≤ k)
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (_hf : Measurable f)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (_hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧ k ≤ D - 1 := by
  exact stabilized_displacements_rank_of_positive_transport hk f hReduces code hInjective b Q K
    hBounds hChoices I head N a a' hStabilized
    (positiveCorridorTransport_of_corridorTransport (corridorTransport_of_stabilization hStabilized hBounds))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesTransport

-- BEGIN COMPLETE MODULE Solutions.ComparisonSlideRank
section
                                      

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem stabilized_displacements_rank (k D : ℕ) (hk : 1 ≤ k)
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a') :
    Function.Injective (slideMatReal (slideMatrix a a')) ∧
      (∀ v ∈ Set.range (slideMatReal (slideMatrix a a')), (∀ i, 0 ≤ v i) → v = 0) ∧
      k ≤ D - 1 :=
  stabilized_displacements_rank_proof k D hk A f hf hReduces code hCode hInjective b Q K
    hBounds hChoices I head N a a' hStabilized

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonSlideRank

set_option autoImplicit false
set_option autoImplicit false
universe u
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples in
theorem solution (k D : ℕ) (hk : 1 ≤ k)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧
      k ≤ D - 1 := by
  exact HypersmoothCounterexamples.Comparisons.stabilized_displacements_rank k D hk A f hf hReduces code hCode hInjective b Q K hBounds hChoices I head N a a' hStabilized

#print axioms solution
