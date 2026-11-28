import ComparisonProof.PeriodsMarkedArithmetic

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def positiveNormalSupport {d : ℕ} (L : Fin d → ℤ) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < L i

@[simp] theorem mem_positiveNormalSupport {d : ℕ} {L : Fin d → ℤ} {i : Fin d} :
    i ∈ positiveNormalSupport L ↔ 0 < L i := by
  simp [positiveNormalSupport]

/-- A mixed-sign positive marking admits a reduction after eliminating one coordinate. -/
theorem positiveNormal_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hd : 2 ≤ d + 1)
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (hL : TwoSidedNormal L)
    (hCof : ∀ x : S, IsCofinal (M x.val))
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  classical
  let E := ActionRel (d := d + 1) (X := X)
  generalize hr : (positiveNormalSupport L).card = r
  induction r using Nat.strong_induction_on generalizing S M L with
  | h r ih =>
    obtain ⟨i, hi⟩ := hL.1
    obtain ⟨j, hj⟩ := hL.2
    have hij : i ≠ j := fun e => by rw [e] at hi; omega
    by_cases hOne : ∀ k, k ≠ i → L k ≤ 0
    · exact positiveNormal_single_reduces hT S M hM hAgree L i j hi hj hOne hCof hPos
    · push Not at hOne
      obtain ⟨k, hki, hk⟩ := hOne
      have hkj : k ≠ j := fun e => by rw [e] at hk; omega
      let K := lowerNormal L i j
      have hKj : 0 < K j := by simpa [K, lowerNormal] using hj
      have hKk : K k < 0 := by simp [K, lowerNormal, hkj, hki, hk]
      have hK : TwoSidedNormal K := ⟨⟨j, hKj⟩, ⟨k, hKk⟩⟩
      let U : Set X := {x | ∀ m : ℤ, MarksAbove M K x m}
      let B : Set X := {x | ∃ m : ℤ, MarksAbove M K x m}
      have hU : MeasurableSet U := by
        rw [show U = (⋂ m : ℤ, {x : X | MarksAbove M K x m}) by ext x; simp [U]]
        exact MeasurableSet.iInter (measurableSet_marksAbove hM K)
      have hB : MeasurableSet B := by
        rw [show B = (⋃ m : ℤ, {x : X | MarksAbove M K x m}) by ext x; simp [B]]
        exact MeasurableSet.iUnion (measurableSet_marksAbove hM K)
      have hU_inv (x y : S) (he : E x.val y.val) : x.val ∈ U ↔ y.val ∈ U := by
        obtain ⟨a, b, he⟩ := he
        change (∀ m, MarksAbove M K x.val m) ↔ (∀ m, MarksAbove M K y.val m)
        constructor
        · intro hx m
          have h := (marksAbove_congr hAgree K x y a b he
            (m + (siteNormal K a - siteNormal K b))).mp (hx _)
          simpa only [add_sub_cancel_right] using h
        · intro hy m
          exact (marksAbove_congr hAgree K x y a b he m).mpr (hy _)
      have hB_inv (x y : S) (he : E x.val y.val) : x.val ∈ B ↔ y.val ∈ B := by
        obtain ⟨a, b, he⟩ := he
        change (∃ m, MarksAbove M K x.val m) ↔ (∃ m, MarksAbove M K y.val m)
        constructor
        · rintro ⟨m, hx⟩
          exact ⟨_, (marksAbove_congr hAgree K x y a b he m).mp hx⟩
        · rintro ⟨m, hy⟩
          refine ⟨m + (siteNormal K a - siteNormal K b), (marksAbove_congr hAgree K x y a b he _).mpr ?_⟩
          simpa only [add_sub_cancel_right] using hy
      apply borelReducible_invariant_split E S U hU d hU_inv
      · exact positiveNormal_unbounded_reduces hT (S ∩ U) M hM
          (lateMark_mono Set.inter_subset_left hAgree) L i j hi hj
          (fun x => hPos ⟨x.val, x.property.1⟩) (fun x => x.property.2)
      let R := S ∩ Uᶜ
      have subR : R ⊆ S := Set.inter_subset_left
      apply borelReducible_invariant_split E R B hB d
        (fun x y => hB_inv ⟨x.val, subR x.property⟩ ⟨y.val, subR y.property⟩)
      · have hfin : ∀ x : ↥(R ∩ B), ∃ m, FiniteMarksLevel M K x.val m :=
          fun x => finiteMarksLevel_exists x.property.2 x.property.1.2
        simpa only [Nat.add_sub_cancel] using
          finiteMarkedLevel_reduces hd hT (R ∩ B) M hM
            (lateMark_mono (Set.inter_subset_left.trans subR) hAgree) K hK hfin
      let T := R ∩ Bᶜ
      let N := -K
      let marks (x : X) (v : Quadrant (d + 1)) := M x v ∧ 0 < siteNormal N v
      have hN : TwoSidedNormal N :=
        ⟨⟨k, neg_pos.mpr hKk⟩, ⟨j, neg_neg_of_pos hKj⟩⟩
      have hSub : positiveNormalSupport N ⊂ positiveNormalSupport L := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [mem_positiveNormalSupport] at ht ⊢
          change 0 < -(K t) at ht
          by_cases htj : t = j
          · subst t
            omega
          · simp only [K, lowerNormal, if_neg htj] at ht
            split at ht <;> omega
        · intro eq
          have hi' : i ∈ positiveNormalSupport L := mem_positiveNormalSupport.mpr hi
          rw [← eq, mem_positiveNormalSupport] at hi'
          change 0 < -(K i) at hi'
          simp [K, lowerNormal, hij] at hi'
      have eventually (x : T) : ∃ n, ∀ v : Quadrant (d + 1), (∀ i, n ≤ v i) →
          M x.val v → 0 < siteNormal N v := by
        have hn : ¬ MarksAbove M K x.val 0 := fun h => x.property.2 ⟨0, h⟩
        obtain ⟨n, h⟩ := (not_isCofinal_iff _).mp hn
        refine ⟨n, fun v hv hm => ?_⟩
        rw [show N = -K from rfl, siteNormal_neg]
        have h' : ¬ 0 ≤ siteNormal K v := fun h' => h v hv ⟨hm, h'⟩
        omega
      have hTS : T ⊆ S := Set.inter_subset_left.trans subR
      have hLt : (positiveNormalSupport N).card < r := hr ▸ Finset.card_lt_card hSub
      exact ih _ hLt T marks
        (fun v => (hM v).inter (MeasurableSet.const _))
        (lateMark_eventual_filter (lateMark_mono hTS hAgree) eventually)
        N hN (fun x => cofinal_eventual_filter (hCof ⟨x.val, hTS x.property⟩) (eventually x))
        (fun _ _ hm => hm.2) rfl

theorem cofinal_avoids_finite_levels {d : ℕ} {M : Quadrant d → Prop}
    {L : Fin d → ℤ} (hNo : ∀ m : ℤ, ¬ IsCofinal (fun v => M v ∧ siteNormal L v = m))
    (I : Finset ℤ) :
    ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → (M u → siteNormal L u ∉ I) := by
  classical
  choose cutoff hcutoff using fun m => (not_isCofinal_iff _).mp (hNo m)
  refine ⟨I.sup cutoff, fun u hu hm hmem => ?_⟩
  exact hcutoff _ u (fun i => (Finset.le_sup hmem).trans (hu i)) ⟨hm, rfl⟩

/-- When no level is cofinal, the sign of a mark eventually agrees under matching shifts. -/
theorem lateMark_signFilter {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (S : Set X) (M : X → Quadrant d → Prop) (L : Fin d → ℤ)
    (hAgree : LateMarkCorrespondence S M)
    (hNo : ∀ (x : S) (m : ℤ), ¬ IsCofinal (fun v => M x.val v ∧ siteNormal L v = m)) :
    LateMarkCorrespondence S (fun x u => M x u ∧ 0 < siteNormal L u) := by
  intro x y a b he
  obtain ⟨n, hn⟩ := hAgree x y a b he
  let δ := siteNormal L a - siteNormal L b
  let I : Finset ℤ := Finset.Icc (min 0 δ) (max 0 δ)
  obtain ⟨m, hm⟩ := cofinal_avoids_finite_levels (hNo x) I
  refine ⟨max n m, fun u hu => ?_⟩
  have hagree := hn u (fun i => (le_max_left n m).trans (hu i))
  have hdepth : ∀ i, m ≤ (a + u) i := fun i => by
    have := (le_max_right n m).trans (hu i)
    change m ≤ a i + u i
    omega
  have hsign (hA : M x.val (a + u)) : 0 < siteNormal L (a + u) ↔ 0 < siteNormal L (b + u) := by
    have hnot := hm _ hdepth hA
    change siteNormal L (a + u) ∉ Finset.Icc (min 0 δ) (max 0 δ) at hnot
    simp only [Finset.mem_Icc, not_and] at hnot
    have hz : siteNormal L (a + u) - siteNormal L (b + u) = δ := by
      simp only [siteNormal_add, δ]
      omega
    constructor <;> intro hp <;> by_contra! hnp
    · exact hnot (by omega) (by omega)
    · exact hnot (by omega) (by omega)
  exact ⟨fun h => ⟨hagree.mp h.1, (hsign h.1).mp h.2⟩,
    fun h => ⟨hagree.mpr h.1, (hsign (hagree.mpr h.1)).mpr h.2⟩⟩

theorem missingPlaneReduction_proof
    (D : ℕ) (hD : 2 ≤ D) (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (_hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) := by
  classical
  cases D with
  | zero => omega
  | succ d =>
    let S : Set X := {x | IsCofinal (M x) ∧
      ∀ m : ℤ, ¬ IsCofinal (fun v => M x v ∧ siteNormal L v = m)}
    let pos (x : X) (u : Quadrant (d + 1)) := M x u ∧ 0 < siteNormal L u
    let neg (x : X) (u : Quadrant (d + 1)) := M x u ∧ 0 < siteNormal (-L) u
    let T : Set X := {x | IsCofinal (pos x)}
    let E := ActionRel (d := d + 1) (X := X)
    change BorelReducible (fun x y : S => E x.val y.val) (ShiftRel d Cantor)
    have hAgree : LateMarkCorrespondence S M := by
      intro x y a b he
      refine ⟨0, fun u _ => ?_⟩
      have h := congrArg M he
      rw [hCov a x.val, hCov b y.val] at h
      exact Iff.of_eq (congrFun h u)
    have posMeas (u : Quadrant (d + 1)) : MeasurableSet {x : X | pos x u} :=
      (hBorel u).inter (MeasurableSet.const _)
    have negMeas (u : Quadrant (d + 1)) : MeasurableSet {x : X | neg x u} :=
      (hBorel u).inter (MeasurableSet.const _)
    have posAgree : LateMarkCorrespondence S pos :=
      lateMark_signFilter S M L hAgree (fun x => x.property.2)
    have negAgree : LateMarkCorrespondence S neg := by
      apply lateMark_signFilter S M (-L) hAgree
      intro x m
      exact fun h => x.property.2 (-m) (isCofinal_mono h fun u hu => by
        refine ⟨hu.1, ?_⟩
        have hp := hu.2
        rw [siteNormal_neg] at hp
        omega)
    have hInv (x y : S) (he : E x.val y.val) : x.val ∈ T ↔ y.val ∈ T := by
      obtain ⟨a, b, he⟩ := he
      obtain ⟨n, hn⟩ := posAgree x y a b he
      exact isCofinal_late_congr a b n hn
    apply borelReducible_invariant_split E S T (measurableSet_isCofinal posMeas) d hInv
    · exact positiveNormal_reduces hD hT (S ∩ T) pos posMeas
        (lateMark_mono Set.inter_subset_left posAgree) L hL
        (fun x => x.property.2) (fun _ _ h => h.2)
    · have hNeg : TwoSidedNormal (-L) := by
        obtain ⟨i, hi⟩ := hL.1
        obtain ⟨j, hj⟩ := hL.2
        exact ⟨⟨j, neg_pos.mpr hj⟩, ⟨i, neg_neg_of_pos hi⟩⟩
      apply positiveNormal_reduces hD hT (S ∩ Tᶜ) neg negMeas
        (lateMark_mono Set.inter_subset_left negAgree) (-L) hNeg _ (fun _ _ h => h.2)
      intro x
      obtain ⟨n, hn⟩ := (not_isCofinal_iff (pos x.val)).mp x.property.2
      obtain ⟨m, hm⟩ := (not_isCofinal_iff _).mp (x.property.1.2 0)
      apply cofinal_eventual_filter (x.property.1.1 : IsCofinal (M x.val))
      refine ⟨max n m, fun u hu hmem => ?_⟩
      have ha : ¬ 0 < siteNormal L u := fun h => hn u
        (fun i => (le_max_left n m).trans (hu i)) ⟨hmem, h⟩
      have hb : ¬ siteNormal L u = 0 := fun h => hm u
        (fun i => (le_max_right n m).trans (hu i)) ⟨hmem, h⟩
      rw [siteNormal_neg]
      omega

end HypersmoothCounterexamples.Comparisons
