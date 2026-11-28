import ComparisonProof.BenchFoundations

set_option autoImplicit false

open Set Function Topology

namespace HypersmoothCounterexamples.Comparisons

/-!
Finite prefix distances give a Borel code for the finite-chain closure of
a closed symmetric relation on a compact binary product. Each finite prefix
allows mismatches outside that prefix at the junctions between consecutive
edges. Compactness then recovers a genuine chain under a uniform bound.
-/

private def ChainData {X A : Type*} (R : X → X → Prop) (test : X → A)
    (a b : A) (k : ℕ) (s : ℕ → X × X) : Prop :=
  (∀ i ≤ k, R (s i).1 (s i).2) ∧ test (s 0).1 = a ∧ test (s k).2 = b ∧
    ∀ i < k, test (s i).2 = test (s (i + 1)).1

private def Chain {X A : Type*} (R : X → X → Prop) (test : X → A)
    (a b : A) (k : ℕ) : Prop :=
  ∃ s : ℕ → X × X, ChainData R test a b k s

private theorem chain_single {X A : Type*} {R : X → X → Prop} (test : X → A)
    {x y : X} (h : R x y) : Chain R test (test x) (test y) 0 := by
  refine ⟨fun _ => (x, y), fun _ _ => h, rfl, rfl, ?_⟩
  intro i hi
  omega

private theorem chain_reverse {X A : Type*} {R : X → X → Prop} {test : X → A}
    (hsym : Symmetric R) {a b : A} {k : ℕ} (h : Chain R test a b k) :
    Chain R test b a k := by
  obtain ⟨s, he, ha, hb, hj⟩ := h
  refine ⟨fun i => ((s (k - i)).2, (s (k - i)).1), ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact hsym (he (k - i) (by omega))
  · simpa using hb
  · simpa using ha
  · intro i hi
    have heq : k - (i + 1) + 1 = k - i := by omega
    simpa only [heq] using (hj (k - (i + 1)) (by omega)).symm

private theorem chain_concat {X A : Type*} {R : X → X → Prop} {test : X → A}
    {a b c : A} {k l : ℕ} (hs : Chain R test a b k) (ht : Chain R test b c l) :
    Chain R test a c (k + 1 + l) := by
  obtain ⟨s, hse, hsa, hsb, hsj⟩ := hs
  obtain ⟨t, hte, htb, htc, htj⟩ := ht
  let p := fun i => if i ≤ k then s i else t (i - (k + 1))
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ k
    · simpa [p, h] using hse i h
    · simpa [p, h] using hte (i - (k + 1)) (by omega)
  · simpa [p] using hsa
  · have h : ¬ k + 1 + l ≤ k := by omega
    simpa [p, h] using htc
  · intro i hi
    by_cases hilt : i < k
    · simpa [p, le_of_lt hilt, show i + 1 ≤ k by omega] using hsj i hilt
    · by_cases hieq : i = k
      · subst i
        simpa [p, show ¬ k + 1 ≤ k by omega] using hsb.trans htb.symm
      · have h : ¬ i ≤ k := by omega
        have h' : ¬ i + 1 ≤ k := by omega
        have hd : i - (k + 1) + 1 = i + 1 - (k + 1) := by omega
        simpa [p, h, h', hd] using htj (i - (k + 1)) (by omega)

private theorem chain_pad {X A : Type*} {R : X → X → Prop} {test : X → A}
    (hr : ∀ x, R x x) {a b : A} {k l : ℕ} (hkl : k ≤ l) (h : Chain R test a b k) :
    Chain R test a b l := by
  obtain ⟨s, he, ha, hb, hj⟩ := h
  let t := fun i => if i ≤ k then s i else ((s k).2, (s k).2)
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ k
    · simpa [t, h] using he i h
    · simpa [t, h] using hr (s k).2
  · simpa [t] using ha
  · by_cases hl : l = k
    · simp [t, hl, hb]
    · simp [t, show ¬ l ≤ k by omega, hb]
  · intro i hi
    by_cases hilt : i < k
    · simpa [t, le_of_lt hilt, show i + 1 ≤ k by omega] using hj i hilt
    · by_cases hieq : i = k
      · subst i
        simp [t, show ¬ k + 1 ≤ k by omega]
      · simp [t, show ¬ i ≤ k by omega, show ¬ i + 1 ≤ k by omega]

private theorem closed_chainData {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [T2Space A] {R : X → X → Prop} (hR : IsClosed {p : X × X | R p.1 p.2})
    {test : X → A} (hTest : Continuous test) (a b : A) (k : ℕ) :
    IsClosed {s : ℕ → X × X | ChainData R test a b k s} := by
  have he : IsClosed {s : ℕ → X × X | ∀ i ≤ k, R (s i).1 (s i).2} := by
    have heq : {s : ℕ → X × X | ∀ i ≤ k, R (s i).1 (s i).2} =
        ⋂ i : ℕ, ⋂ _ : i ≤ k, (fun s : ℕ → X × X => s i) ⁻¹' {p | R p.1 p.2} := by
      ext s
      simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hR.preimage (continuous_apply i)
  have hj : IsClosed {s : ℕ → X × X | ∀ i < k, test (s i).2 = test (s (i + 1)).1} := by
    have heq : {s : ℕ → X × X | ∀ i < k, test (s i).2 = test (s (i + 1)).1} =
        ⋂ i : ℕ, ⋂ _ : i < k, {s : ℕ → X × X | test (s i).2 = test (s (i + 1)).1} := by
      ext s
      simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq
      (hTest.comp (continuous_snd.comp (continuous_apply i)))
      (hTest.comp (continuous_fst.comp (continuous_apply (i + 1))))
  exact he.inter ((isClosed_eq (hTest.comp (continuous_fst.comp (continuous_apply 0)))
    continuous_const).inter ((isClosed_eq (hTest.comp (continuous_snd.comp (continuous_apply k)))
      continuous_const).inter hj))

private theorem capDist_exists {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) : ∃ j, j = n + 1 ∨ Chain R test a b j :=
  ⟨n + 1, Or.inl rfl⟩

private noncomputable def capDist {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) : ℕ := by
  classical
  exact Nat.find (capDist_exists R test n a b)

private theorem capDist_le {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) : capDist R test n a b ≤ n + 1 := by
  classical
  exact Nat.find_min' _ (Or.inl rfl)

private theorem capDist_spec {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) :
    capDist R test n a b = n + 1 ∨ Chain R test a b (capDist R test n a b) := by
  classical
  exact Nat.find_spec (capDist_exists R test n a b)

private theorem capDist_self {X A : Type*} {R : X → X → Prop} (hr : ∀ x, R x x)
    (test : X → A) (n : ℕ) (x : X) : capDist R test n (test x) (test x) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (Or.inr (chain_single test (hr x))))

private theorem capDist_diff {X A : Type*} {R : X → X → Prop} {test : X → A}
    (hsym : Symmetric R) {a b : A} {k : ℕ} (h : Chain R test a b k) (n : ℕ) (c : A) :
    |(capDist R test n a c : ℝ) - capDist R test n b c| ≤ (k : ℝ) + 1 := by
  classical
  have bound {u v : A} (hh : Chain R test u v k) :
      capDist R test n u c ≤ capDist R test n v c + k + 1 := by
    obtain heq | hh' := capDist_spec R test n v c
    · have hle := capDist_le R test n u c
      omega
    · have H := chain_concat hh hh'
      have hc : capDist R test n u c ≤ k + 1 + capDist R test n v c :=
        Nat.find_min' _ (Or.inr H)
      omega
  have h₁ : (capDist R test n a c : ℝ) ≤
      (capDist R test n b c : ℝ) + (k : ℝ) + 1 := by exact_mod_cast bound h
  have h₂ : (capDist R test n b c : ℝ) ≤
      (capDist R test n a c : ℝ) + (k : ℝ) + 1 := by exact_mod_cast bound (chain_reverse hsym h)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bench_compact_chain_borelReducible_boundedDifference
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : X → X → Prop) (hr : ∀ x, R x x) (hs : Symmetric R)
    (hClosed : IsClosed {p : X × X | R p.1 p.2})
    (test : ∀ n, X → Fin n → Bool) (hTest : ∀ n, Continuous (test n))
    (hMono : ∀ m n, m ≤ n → ∀ x y, test n x = test n y → test m x = test m y)
    (hSep : ∀ x y, (∀ n, test n x = test n y) → x = y) :
    BorelReducible (Relation.ReflTransGen R) BoundedDifference := by
  classical
  let Words := Σ n : ℕ, Fin n → Bool
  letI : Nonempty Words := ⟨⟨0, fun _ => false⟩⟩
  obtain ⟨enumeration, hEnumeration⟩ := exists_surjective_nat Words
  let coord (w : Words) (x : X) : ℝ :=
    capDist R (test w.1) w.1 (test w.1 x) w.2
  let code (x : X) (i : ℕ) : ℝ := coord (enumeration i) x
  refine ⟨code, ?_, ?_⟩
  · apply measurable_pi_lambda
    intro i
    exact (measurable_of_countable (fun a : Fin (enumeration i).1 → Bool =>
      (capDist R (test (enumeration i).1) (enumeration i).1 a (enumeration i).2 : ℝ))).comp
      (hTest _).measurable
  · intro x y
    constructor
    · intro hxy
      have hChains : ∃ k, ∀ n, Chain R (test n) (test n x) (test n y) k := by
        induction hxy with
        | refl => exact ⟨0, fun n => chain_single (test n) (hr x)⟩
        | @tail y z hxy hyz ih =>
          obtain ⟨k, hk⟩ := ih
          exact ⟨k + 1 + 0, fun n => chain_concat (hk n) (chain_single (test n) hyz)⟩
      obtain ⟨k, hk⟩ := hChains
      exact ⟨(k : ℝ) + 1, fun i =>
        capDist_diff hs (hk (enumeration i).1) (enumeration i).1 (enumeration i).2⟩
    · rintro ⟨M, hM⟩
      obtain ⟨L : ℕ, hL⟩ := exists_nat_ge M
      have hChains (n : ℕ) : Chain R (test n) (test n x) (test n y) L := by
        let m := max n L
        obtain ⟨i, hi⟩ := hEnumeration (⟨m, test m y⟩ : Words)
        have hb := (hM i).trans hL
        change |coord (enumeration i) x - coord (enumeration i) y| ≤ (L : ℝ) at hb
        rw [hi] at hb
        change |(capDist R (test m) m (test m x) (test m y) : ℝ) -
          (capDist R (test m) m (test m y) (test m y) : ℝ)| ≤ (L : ℝ) at hb
        rw [capDist_self hr, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hb
        have hCap : capDist R (test m) m (test m x) (test m y) ≤ L := by exact_mod_cast hb
        have hPath := (capDist_spec R (test m) m (test m x) (test m y)).resolve_left
          (by intro h; rw [h] at hCap; dsimp [m] at hCap; omega)
        obtain ⟨s, he, h0, h1, hj⟩ := chain_pad hr hCap hPath
        exact ⟨s, he, hMono n m (le_max_left _ _) _ _ h0,
          hMono n m (le_max_left _ _) _ _ h1,
          fun k hk => hMono n m (le_max_left _ _) _ _ (hj k hk)⟩
      let F (n : ℕ) := {s : ℕ → X × X | ChainData R (test n) (test n x) (test n y) L s}
      have hF : ∀ n, IsClosed (F n) :=
        fun n => closed_chainData hClosed (hTest n) (test n x) (test n y) L
      have hFmono : Antitone F := by
        intro m n hmn s hs'
        obtain ⟨he, h0, h1, hj⟩ := hs'
        exact ⟨he, hMono m n hmn _ _ h0, hMono m n hmn _ _ h1,
          fun k hk => hMono m n hmn _ _ (hj k hk)⟩
      obtain ⟨s, hS⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F (fun n => hFmono (Nat.le_succ n)) (fun n => hChains n) ((hF 0).isCompact) hF
      have H (n : ℕ) : ChainData R (test n) (test n x) (test n y) L s :=
        mem_iInter.mp hS n
      have h0 : (s 0).1 = x := hSep _ _ fun n => (H n).2.1
      have h1 : (s L).2 = y := hSep _ _ fun n => (H n).2.2.1
      have hj (i : ℕ) (hi : i < L) : (s i).2 = (s (i + 1)).1 :=
        hSep _ _ fun n => (H n).2.2.2 i hi
      have hReach (i : ℕ) (hi : i ≤ L) : Relation.ReflTransGen R x (s i).2 := by
        induction i with
        | zero =>
          rw [← h0]
          exact Relation.ReflTransGen.single ((H 0).1 0 hi)
        | succ i ih =>
          apply Relation.ReflTransGen.tail _ ((H 0).1 (i + 1) hi)
          rw [← hj i (by omega)]
          exact ih (by omega)
      rw [← h1]
      exact hReach L le_rfl

end HypersmoothCounterexamples.Comparisons
