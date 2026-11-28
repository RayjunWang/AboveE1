import ComparisonProof.PeriodsHyperplane
import ComparisonProof.PeriodsMarkedBounds

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- Equal lags and enough physical depth let a short witness be padded. -/
theorem action_equal_of_signedCrop {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {x y : X} {a b c e : Quadrant d} (h : a +ᵥ x = b +ᵥ y) (hac : a ≤ c)
    (hc : cropDifference c e = cropDifference a b) : c +ᵥ x = e +ᵥ y := by
  let v := c - a
  have hcv : a + v = c := quadrant_add_sub_of_le hac
  have he : b + v = e := by
    have hlag := (signedCrop_eq_iff_add _ _ _ _).mp hc
    apply add_left_cancel (a := a)
    calc
      a + (b + v) = a + v + b := by abel
      _ = c + b := by rw [hcv]
      _ = a + e := hlag
  rw [← hcv, ← he, add_comm a v, add_comm b v, add_vadd, add_vadd, h]

theorem positiveIntegralMap_natural {d r : ℕ}
    (V : (Fin r → ℤ) →+ (Fin d → ℤ))
    (hV : ∀ j i, 0 ≤ V (Pi.single j 1) i) :
    ∃ v : Quadrant r →+ Quadrant d, ∀ q, integralSite (v q) = V (integralSite q) := by
  have hpos (q : Quadrant r) : ∀ i, 0 ≤ V (integralSite q) i := by
    intro i
    rw [additiveMap_integralSite_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => nsmul_nonneg (hV j i) _
  let v (q : Quadrant r) := periodPositivePart (V (integralSite q))
  have he (q : Quadrant r) : integralSite (v q) = V (integralSite q) :=
    integralSite_positivePart_of_nonneg (hpos q)
  refine ⟨{ toFun := v, map_zero' := ?_, map_add' := ?_ }, he⟩
  · apply integralSite_injective d
    simp only [integralSite_zero, he, map_zero]
  · intro a b
    apply integralSite_injective d
    simp only [integralSite_add, he, map_add]

/-- A finite upper boundary yields a Borel affine origin for the positive kernel basis. -/
theorem finiteMarkedLevel_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hd : 2 ≤ d) (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant d → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (hL : TwoSidedNormal L)
    (hFinite : ∀ x : S, ∃ m, FiniteMarksLevel M L x.val m) :
    BorelReducible (fun x y : S => ActionRel (d := d) x.val y.val) (ShiftRel (d - 1) Cantor) := by
  classical
  obtain ⟨e, he⟩ := exists_positive_hyperplane_basis hL
  let K := (integralNormalMap L).ker
  let V : (Fin (d - 1) → ℤ) →+ (Fin d → ℤ) := K.subtype.toAddMonoidHom.comp e.toAddMonoidHom
  obtain ⟨v, hv⟩ := positiveIntegralMap_natural V (fun j i => (he j i).le)
  let j₀ : Fin (d - 1) := ⟨0, by omega⟩
  let one : Quadrant (d - 1) := Pi.single j₀ (1 : ℕ)
  have hpos (i : Fin d) : 0 < v one i := by
    have h := congrFun (hv one) i
    change (v one i : ℤ) = (e (integralSite one)).val i at h
    rw [show integralSite one = Pi.single j₀ 1 from integralSite_single j₀] at h
    have hp : (0 : ℤ) < (v one i : ℤ) := by rw [h]; exact he j₀ i
    exact_mod_cast hp
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (Quadrant d)
  let good (n : ℕ) (x : S) := M x.val (enumerate n) ∧
      FiniteMarksLevel M L x.val (siteNormal L (enumerate n))
  have hex (x : S) : ∃ n, good n x := by
    obtain ⟨m, hm⟩ := hFinite x
    obtain ⟨a, ha, hm'⟩ := finiteMarksLevel_attains hm
    obtain ⟨n, rfl⟩ := henumerate a
    exact ⟨n, ha, by simpa only [hm'] using hm⟩
  let anchor (x : S) := enumerate (Nat.find (hex x))
  have anchor_spec (x : S) : FiniteMarksLevel M L x.val (siteNormal L (anchor x)) :=
    (Nat.find_spec (hex x)).2
  have hgood (n : ℕ) : MeasurableSet {x : S | good n x} :=
    ((hM _).inter ((measurableSet_marksAbove hM L _).inter
      (measurableSet_marksAbove hM L _).compl)).preimage measurable_subtype_coe
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let name (x : S) (q : Quadrant (d - 1)) := code ((anchor x + v q) +ᵥ x.val)
  have hname : Measurable name := by
    apply measurable_pi_lambda
    intro q
    refine Measurable.find
      (f := fun n (x : S) => code ((enumerate n + v q) +ᵥ x.val)) (p := good) ?_ hgood hex
    intro n
    exact hcode.comp ((hT (enumerate n + v q)).comp measurable_subtype_coe)
  refine ⟨name, hname, ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, hab⟩
    have levels : siteNormal L (anchor y) =
        siteNormal L (anchor x) - (siteNormal L a - siteNormal L b) :=
      finiteMarksLevel_unique (anchor_spec y)
        ((finiteMarksLevel_congr hm L x y a b hab _).mp (anchor_spec x))
    let diff := cropDifference a b - cropDifference (anchor x) (anchor y)
    have hdiff : diff ∈ K := by
      apply LinearMap.mem_ker.mpr
      change integralNormalMap L (cropDifference a b - cropDifference (anchor x) (anchor y)) = 0
      rw [signedCrop_eq_sub, signedCrop_eq_sub, map_sub, map_sub, map_sub]
      change (siteNormal L a - siteNormal L b) -
        (siteNormal L (anchor x) - siteNormal L (anchor y)) = 0
      omega
    let z := e.symm ⟨diff, hdiff⟩
    have hz : V z = diff := by
      change (e (e.symm ⟨diff, hdiff⟩)).val = diff
      rw [AddEquiv.apply_symm_apply]
    obtain ⟨n, hn⟩ := exists_diagonal_bound a
    let pad := n • one
    let α := periodPositivePart z + pad
    let β := periodNegativePart z + pad
    have hlag : cropDifference α β = z := by
      simp [α, β, signedCrop_add, signedCrop_positive_negative]
    have height (i : Fin d) : n ≤ v pad i := by
      change n ≤ v (n • one) i
      rw [map_nsmul]
      change n ≤ n * v one i
      exact Nat.le_mul_of_pos_right _ (hpos i)
    refine ⟨α, β, ?_⟩
    funext q
    change name x (q + α) = name y (q + β)
    apply congrArg code
    apply action_equal_of_signedCrop hab
    · intro i
      change a i ≤ (anchor x + v (q + α)) i
      rw [show q + α = q + periodPositivePart z + pad by rw [add_assoc], map_add]
      simp only [Pi.add_apply]
      have := hn i
      have := height i
      omega
    · rw [signedCrop_add]
      have hV (x y : Quadrant (d - 1)) :
          cropDifference (v x) (v y) = V (cropDifference x y) := by
        simp [signedCrop_eq_sub, hv, map_sub]
      rw [hV, signedCrop_add, signedCrop_same, zero_add, hlag, hz]
      change cropDifference (anchor x) (anchor y) +
        (cropDifference a b - cropDifference (anchor x) (anchor y)) = cropDifference a b
      abel
  · rintro ⟨a, b, hab⟩
    have hab' : name x a = name y b := by
      simpa only [forward, zero_add] using congrFun hab 0
    exact ⟨anchor x + v a, anchor y + v b, hinj hab'⟩

end HypersmoothCounterexamples.Comparisons
