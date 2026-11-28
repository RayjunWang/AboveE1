import ComparisonProof.BenchMixedRecords

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Function

universe u

abbrev MixedWideSide {A : Type u} (i : Fin 2) :=
  {x : MixedArray A // MixedWide x ∧ MixedCofinalSide i x}

private theorem exists_record_index {A : Type u} {i : Fin 2}
    (x : MixedWideSide (A := A) i) (N : ℕ) :
    ∃ k : ℕ, ∃ p : Quadrant 2, N ≤ p i ∧ p i = k ∧ MixedRecord i x.val p := by
  obtain ⟨p,hp,hr⟩ := mixedRecord_exists x.property.2 N
  exact ⟨p i,p,hp,rfl,hr⟩

noncomputable def firstMixedRecord {A : Type u} (i : Fin 2)
    (x : MixedWideSide (A := A) i) (N : ℕ) : Quadrant 2 := by
  classical
  exact (Nat.find_spec (exists_record_index x N)).choose

theorem firstMixedRecord_spec {A : Type u} (i : Fin 2)
    (x : MixedWideSide (A := A) i) (N : ℕ) :
    let p := firstMixedRecord i x N
    N ≤ p i ∧ MixedRecord i x.val p ∧
      ∀ q, N ≤ q i → MixedRecord i x.val q → p i ≤ q i := by
  classical
  have h := (Nat.find_spec (exists_record_index x N)).choose_spec
  have he : firstMixedRecord i x N i = Nat.find (exists_record_index x N) := h.2.1
  exact ⟨h.1,h.2.2,fun q hq hqr => he.symm ▸
    Nat.find_min' (exists_record_index x N) ⟨q,hq,rfl,hqr⟩⟩

theorem measurable_firstMixedRecord {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (N : ℕ) : Measurable (fun x : MixedWideSide (A := A) i => firstMixedRecord i x N) := by
  apply measurable_to_countable'
  intro p
  have hF : {x : MixedWideSide (A := A) i | firstMixedRecord i x N = p} =
      {x | N ≤ p i} ∩ Subtype.val ⁻¹' {x | MixedRecord i x p} ∩
        ⋂ (q : Quadrant 2) (_ : N ≤ q i) (_ : q i < p i),
          Subtype.val ⁻¹' {x | ¬ MixedRecord i x q} := by
    ext x
    have h := firstMixedRecord_spec i x N
    dsimp at h
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
    constructor
    · rintro he
      refine ⟨⟨he ▸ h.1,he ▸ h.2.1⟩,fun q hq hlt hr => ?_⟩
      exact (not_le_of_gt hlt) (he ▸ h.2.2 q hq hr)
    · rintro ⟨⟨hp,hr⟩,hN⟩
      apply mixedRecord_eq_of_eq h.2.1 hr
      exact le_antisymm (h.2.2 p hp hr) (le_of_not_gt fun hlt => hN _ h.1 hlt h.2.1)
  change MeasurableSet {x : MixedWideSide (A := A) i | firstMixedRecord i x N = p}
  rw [hF]
  refine ((MeasurableSet.const (N ≤ p i)).inter ((measurableSet_mixedRecord i p).preimage
    measurable_subtype_coe)).inter ?_
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_mixedRecord i q).compl.preimage measurable_subtype_coe

noncomputable def mixedRecordAt {A : Type u} (i : Fin 2)
    (x : MixedWideSide (A := A) i) : ℕ → Quadrant 2
  | 0 => firstMixedRecord i x 0
  | n+1 => firstMixedRecord i x (mixedRecordAt i x n i + 1)

theorem mixedRecordAt_record {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i) (n : ℕ) :
    MixedRecord i x.val (mixedRecordAt i x n) := by
  cases n with
  | zero => exact (firstMixedRecord_spec i x 0).2.1
  | succ n => exact (firstMixedRecord_spec i x (mixedRecordAt i x n i+1)).2.1

theorem mixedRecordAt_strictMono {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i) :
    StrictMono (fun n => mixedRecordAt i x n i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (firstMixedRecord_spec i x (mixedRecordAt i x n i+1)).1

theorem mixedRecordAt_ge {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i) (n : ℕ) :
    n ≤ mixedRecordAt i x n i := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (mixedRecordAt_strictMono i x (Nat.lt_succ_self n)))

theorem mixedRecordAt_surj {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i)
    (p : Quadrant 2) (hp : MixedRecord i x.val p) : ∃ n, mixedRecordAt i x n = p := by
  classical
  have hex : ∃ n, p i ≤ mixedRecordAt i x n i := ⟨p i,mixedRecordAt_ge i x _⟩
  let k := Nat.find hex
  have hk : p i ≤ mixedRecordAt i x k i := Nat.find_spec hex
  refine ⟨k,mixedRecord_eq_of_eq (mixedRecordAt_record i x k) hp (le_antisymm ?_ hk)⟩
  dsimp only [k] at hk ⊢
  generalize he : Nat.find hex = k' at hk ⊢
  cases k' with
  | zero => exact (firstMixedRecord_spec i x 0).2.2 p (Nat.zero_le _) hp
  | succ k =>
    have hlt : mixedRecordAt i x k i < p i := lt_of_not_ge (Nat.find_min hex (by rw [he]; omega))
    exact (firstMixedRecord_spec i x _).2.2 p hlt hp

theorem measurable_mixedRecordAt {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (n : ℕ) : Measurable (fun x : MixedWideSide (A := A) i => mixedRecordAt i x n) := by
  induction n with
  | zero => exact measurable_firstMixedRecord i 0
  | succ n ih =>
    have hf : Measurable (fun xn : ℕ × MixedWideSide (A := A) i => firstMixedRecord i xn.2 xn.1) :=
      measurable_from_prod_countable_right (measurable_firstMixedRecord i)
    exact hf.comp ((((measurable_of_countable (fun p : Quadrant 2 => p i + 1)).comp ih)).prodMk measurable_id)

private theorem natSite_eq_add_sub {a p : Quadrant 2} (h : a ≤ p) : p = a+(p-a) := by
  funext j
  change p j = a j+(p j-a j)
  exact (Nat.add_sub_of_le (h j)).symm

theorem mixedRecordAt_commonFuture {A : Type u} (i : Fin 2)
    (x y : MixedWideSide (A := A) i) {a b : Quadrant 2}
    (h : forward a x.val = forward b y.val) :
    ∃ n m, ∀ k, ∃ t : Quadrant 2,
      mixedRecordAt i x (k+n) = a+t ∧ mixedRecordAt i y (k+m) = b+t := by
  obtain ⟨L,hL⟩ := mixedRecord_transport_eventually h x.property.1 i
  let C := L+a 0+a 1+b 0+b 1
  have haB (j : Fin 2) : L+a j ≤ C := by
    have := mixedCoord_le_sum a j
    dsimp [C]
    omega
  have hbB (j : Fin 2) : L+b j ≤ C := by
    have := mixedCoord_le_sum b j
    dsimp [C]
    omega
  let n := C+a i+b i
  let p := mixedRecordAt i x n
  have hp := mixedRecordAt_record i x n
  have hpB : n ≤ p i := mixedRecordAt_ge i x n
  have ha : a ≤ p := fun j => (Nat.le_add_left _ _).trans <|
    (haB j).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hpB.trans (mixedSide_min hp.1 j))))
  let s := p-a
  have hps : p = a+s := natSite_eq_add_sub ha
  have ht : L ≤ s i := by
    change L ≤ p i-a i
    have := haB i
    dsimp [n] at hpB
    omega
  let q := b+s
  have hq : MixedRecord i y.val q := (hL s ht).mp (hps ▸ hp)
  obtain ⟨m,hm⟩ := mixedRecordAt_surj i y q hq
  have change_succ (p₀ q₀ : Quadrant 2) (ip iq : ℕ)
      (s₀ : Quadrant 2) (hs₀ : C + a i ≤ (a+s₀) i)
      (h₀x : mixedRecordAt i x ip = a+s₀) (h₀y : mixedRecordAt i y iq = b+s₀)
      (h₁x : firstMixedRecord i x ((a+s₀) i+1) = p₀)
      (h₁y : firstMixedRecord i y ((b+s₀) i+1) = q₀) :
      ∃ u : Quadrant 2, p₀ = a+u ∧ q₀ = b+u := by
    have hsC : C ≤ s₀ i := by change C+a i ≤ a i+s₀ i at hs₀; omega
    have px := firstMixedRecord_spec i x ((a+s₀) i+1)
    have py := firstMixedRecord_spec i y ((b+s₀) i+1)
    dsimp only at px py
    rw [h₁x] at px
    rw [h₁y] at py
    have hpa (j : Fin 2) : a j ≤ p₀ j := by
      have := mixedSide_min px.2.1.1 j
      have hix := px.1
      have hab := haB j
      change a i+s₀ i+1 ≤ p₀ i at hix
      omega
    have hqb (j : Fin 2) : b j ≤ q₀ j := by
      have := mixedSide_min py.2.1.1 j
      have hiy := py.1
      have hbb := hbB j
      change b i+s₀ i+1 ≤ q₀ i at hiy
      omega
    let u := p₀-a
    let v := q₀-b
    have hpu : p₀ = a+u := natSite_eq_add_sub hpa
    have hqv : q₀ = b+v := natSite_eq_add_sub hqb
    have hu : s₀ i + 1 ≤ u i := by
      have hix := px.1
      rw [hpu] at hix
      change a i+s₀ i+1 ≤ a i+u i at hix
      omega
    have hv : s₀ i + 1 ≤ v i := by
      have hiy := py.1
      rw [hqv] at hiy
      change b i+s₀ i+1 ≤ b i+v i at hiy
      omega
    have hminY := py.2.2 (b+u) (by change b i+s₀ i+1 ≤ b i+u i; omega)
      ((hL u (by have := haB i; omega)).mp (hpu ▸ px.2.1))
    have hminX := px.2.2 (a+v) (by change a i+s₀ i+1 ≤ a i+v i; omega)
      ((hL v (by have := hbB i; omega)).mpr (hqv ▸ py.2.1))
    have heq : q₀ = b+u := by
      apply mixedRecord_eq_of_eq py.2.1 ((hL u (by have := haB i; omega)).mp (hpu ▸ px.2.1))
      rw [hpu] at hminX
      rw [hqv] at hminY ⊢
      change a i+u i ≤ a i+v i at hminX
      change b i+v i ≤ b i+u i at hminY
      change b i+v i = b i+u i
      omega
    exact ⟨u,hpu,heq⟩
  refine ⟨n,m,fun k => ?_⟩
  induction k with
  | zero => simpa only [zero_add] using ⟨s,hps,hm⟩
  | succ k ih =>
    obtain ⟨s₀,hsx,hsy⟩ := ih
    have hbig : C+a i ≤ (a+s₀) i := by
      rw [← hsx]
      exact (show C+a i ≤ k+n by dsimp only [n]; omega).trans (mixedRecordAt_ge i x (k+n))
    rw [Nat.succ_add, Nat.succ_add]
    apply change_succ _ _ (k+n) (k+m) s₀ hbig hsx hsy
    · rw [← hsx, mixedRecordAt]
    · rw [← hsy, mixedRecordAt]

theorem mixedWideSide_hypersmooth {A : Type u}
    [MeasurableSpace A] [StandardBorelSpace A] (i : Fin 2) :
    Hypersmooth (fun x y : MixedWideSide (A := A) i => CommonFuture x.val y.val) := by
  let crop (n : ℕ) (x : MixedWideSide (A := A) i) := forward (mixedRecordAt i x n) x.val
  let code (x : MixedWideSide (A := A) i) (n : ℕ) := crop n x
  have hCrop : ∀ n, Measurable (crop n) := by
    intro n
    have hf : Measurable (fun p : Quadrant 2 × MixedArray A => forward p.1 p.2) :=
      measurable_from_prod_countable_right measurable_quadrantForward
    exact hf.comp ((measurable_mixedRecordAt i n).prodMk measurable_subtype_coe)
  let next (z : ℕ → MixedArray A) (n : ℕ) := z (n+1)
  have hNext : Measurable next := measurable_pi_lambda _ (fun n => measurable_pi_apply (n+1))
  have hNth (z : ℕ → MixedArray A) (m n : ℕ) : next^[m] z n = z (n+m) := by
    induction m generalizing n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',show next (next^[m] z) n = next^[m] z (n+1) from rfl,ih]
      congr 1
      omega
  obtain ⟨r,hr,hred⟩ := bench_iteratedFuture_borelReducible_E1 next hNext
  apply bench_hypersmooth_iff_borelReducible_E1.mpr
  refine ⟨r ∘ code,hr.comp (measurable_pi_lambda _ hCrop),fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← hred]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨n,m,hnm⟩ := mixedRecordAt_commonFuture i x y h
    refine ⟨n,m,funext (fun k => ?_)⟩
    rw [hNth,hNth]
    obtain ⟨t,htx,hty⟩ := hnm k
    change forward (mixedRecordAt i x (k+n)) x.val = forward (mixedRecordAt i y (k+m)) y.val
    rw [htx,hty,add_comm a t,add_comm b t,← quadrantForward_add,← quadrantForward_add,h]
  · rintro ⟨n,m,h⟩
    have he := congrFun h 0
    rw [hNth,hNth,zero_add,zero_add] at he
    exact ⟨mixedRecordAt i x n, mixedRecordAt i y m, he⟩

end HypersmoothCounterexamples.Comparisons
