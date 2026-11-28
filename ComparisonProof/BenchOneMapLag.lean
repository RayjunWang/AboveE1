import ComparisonProof.BenchOneMap

set_option autoImplicit false

open Function Set

namespace HypersmoothCounterexamples.Comparisons

/- The recurrent-prefix construction specializes the marker argument in BenchOneMap
to record the time of a first hit, retaining exact displacement data. -/

private theorem lag_iteratedFuture_equivalence {X : Type*} (f : X → X) :
    Equivalence (IteratedFuture f) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨c + a, b + d, ?_⟩
    rw [iterate_add_apply, h, ← iterate_add_apply, add_comm c b,
      iterate_add_apply, h', ← iterate_add_apply]

private def LagOften {X : Type*} (f : X → X) (P : X → X → Prop) (x : X) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ P x (f^[k] x)

private theorem lag_measurableSet_often {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {P : X → X → Prop}
    (hP : MeasurableSet {p : X × X | P p.1 p.2}) :
    MeasurableSet {x | LagOften f P x} := by
  have heq : {x | LagOften f P x} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋃ _ : n ≤ k, (fun x => (x, f^[k] x)) ⁻¹' {p | P p.1 p.2} := by
    ext x
    simp [LagOften]
  rw [heq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => hP.preimage (measurable_id.prodMk (hf.iterate k))

private theorem lag_often_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) {P Q : X → Prop} (hPQ : ∀ z, P z ↔ Q z)
    (h : LagOften f (fun _ => P) x) : LagOften f (fun _ => Q) y := by
  obtain ⟨a, b, hab⟩ := hxy
  intro n
  obtain ⟨k, hk, hPk⟩ := h (n + a)
  have ha : a ≤ k := by omega
  refine ⟨(k - a) + b, by omega, (hPQ _).mp ?_⟩
  rw [iterate_add_apply, ← hab, ← iterate_add_apply, Nat.sub_add_cancel ha]
  exact hPk

private def lag_initialBits {X : Type*} (c : X → Cantor) (n : ℕ) (x : X) : Fin n → Bool :=
  fun i => c x i.val

private theorem lag_measurable_prefix {X : Type*} [MeasurableSpace X] {c : X → Cantor}
    (hc : Measurable c) (n : ℕ) : Measurable (lag_initialBits c n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hc

/-- At each depth, take the lexicographically first prefix appearing
arbitrarily late along the orbit. -/
private noncomputable def lag_clusterPrefix {X : Type*} (f : X → X) (c : X → Cantor) :
    (n : ℕ) → X → Fin n → Bool
  | 0 => fun _ i => Fin.elim0 i
  | n + 1 => fun x =>
    have := Classical.propDecidable (LagOften f (fun x z =>
      lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x)
    Fin.snoc (lag_clusterPrefix f c n x)
      (if LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x
        then false else true)

private theorem lag_prefix_succ {X : Type*} (c : X → Cantor) (n : ℕ) (z : X) :
    lag_initialBits c (n + 1) z = Fin.snoc (lag_initialBits c n z) (c z n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lag_initialBits]
  · simp [lag_initialBits]

private theorem lag_clusterPrefix_often {X : Type*} (f : X → X) (c : X → Cantor)
    (n : ℕ) (x : X) : LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x) x := by
  classical
  induction n with
  | zero =>
    exact fun k => ⟨k, le_rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    let P : X → X → Prop := fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false
    by_cases hP : LagOften f P x
    · intro k
      obtain ⟨m, hkm, hp, hbit⟩ := hP k
      refine ⟨m, hkm, ?_⟩
      change lag_initialBits c (n + 1) (f^[m] x) = lag_clusterPrefix f c (n + 1) x
      have ht : LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [lag_prefix_succ, hp, hbit, lag_clusterPrefix, if_pos ht]
    · have hNo : ∃ b : ℕ, ∀ k : ℕ, b ≤ k →
          ¬ (lag_initialBits c n (f^[k] x) = lag_clusterPrefix f c n x ∧ c (f^[k] x) n = false) := by
        simpa only [LagOften, P, not_forall, not_exists, not_and] using hP
      obtain ⟨b, hb⟩ := hNo
      intro k
      obtain ⟨m, hm, hpm⟩ := ih (max k b)
      have hbit : c (f^[m] x) n = true := by
        cases ht : c (f^[m] x) n with
        | true => rfl
        | false => exact (hb m ((le_max_right k b).trans hm) ⟨hpm, ht⟩).elim
      refine ⟨m, (le_max_left k b).trans hm, ?_⟩
      change lag_initialBits c (n + 1) (f^[m] x) = lag_clusterPrefix f c (n + 1) x
      have ht : ¬ LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [lag_prefix_succ, hpm, hbit, lag_clusterPrefix, if_neg ht]

private theorem lag_clusterPrefix_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) (n : ℕ) :
    lag_clusterPrefix f c n x = lag_clusterPrefix f c n y := by
  classical
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let P : X → Prop := fun z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false
    let Q : X → Prop := fun z => lag_initialBits c n z = lag_clusterPrefix f c n y ∧ c z n = false
    have heq : LagOften f (fun _ => P) x ↔ LagOften f (fun _ => Q) y :=
      ⟨lag_often_transfer hxy (fun z => by simp [P, Q, ih]),
        lag_often_transfer ((lag_iteratedFuture_equivalence f).symm hxy)
          (fun z => by simp [P, Q, ih])⟩
    have hbit : (if LagOften f (fun _ => P) x then false else true) =
        (if LagOften f (fun _ => Q) y then false else true) := by rw [heq]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [lag_clusterPrefix, Fin.snoc_last] using hbit
    · simpa only [lag_clusterPrefix, Fin.snoc_castSucc] using congrFun ih j

private theorem lag_measurable_clusterPrefix {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    Measurable (lag_clusterPrefix f c n) := by
  classical
  induction n with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ n ih =>
    let P : X → X → Prop := fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false
    have hP : MeasurableSet {p : X × X | P p.1 p.2} :=
      (measurableSet_eq_fun ((lag_measurable_prefix hc n).comp measurable_snd)
        (ih.comp measurable_fst)).inter
        (((measurable_pi_apply n).comp (hc.comp measurable_snd)) (measurableSet_singleton false))
    have hbit : Measurable (fun x => if LagOften f P x then false else true) :=
      Measurable.ite (lag_measurableSet_often hf hP) measurable_const measurable_const
    apply measurable_pi_lambda
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [lag_clusterPrefix, P] using hbit
    · simpa [lag_clusterPrefix] using (measurable_pi_apply i).comp ih

private noncomputable def lag_clusterName {X : Type*} (f : X → X) (c : X → Cantor) (x : X) :
    Cantor := fun n => lag_clusterPrefix f c (n + 1) x (Fin.last n)

private theorem lag_clusterPrefix_name {X : Type*} (f : X → X) (c : X → Cantor)
    (x : X) (n : ℕ) (i : Fin n) : lag_clusterPrefix f c n x i = lag_clusterName f c x i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases rfl (fun j => ?_) i
    simpa only [lag_clusterPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using ih j

private theorem lag_clusterName_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) :
    lag_clusterName f c x = lag_clusterName f c y :=
  funext fun n => congrFun (lag_clusterPrefix_invariant c hxy (n + 1)) _

private theorem lag_measurable_clusterName {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) :
    Measurable (lag_clusterName f c) :=
  measurable_pi_lambda _ fun n => (measurable_pi_apply (Fin.last n)).comp
    (lag_measurable_clusterPrefix hf hc (n + 1))

private def LagPeriodicOrbit {X : Type*} (f : X → X) (x : X) : Prop :=
  ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x

private def LagMarker {X : Type*} (f : X → X) (c : X → Cantor) (n : ℕ) (z : X) : Prop :=
  lag_initialBits c n z = lag_clusterPrefix f c n z ∧ c z ≠ lag_clusterName f c z

private theorem lag_measurableSet_marker {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    MeasurableSet {z | LagMarker f c n z} :=
  (measurableSet_eq_fun (lag_measurable_prefix hc n) (lag_measurable_clusterPrefix hf hc n)).inter
    (measurableSet_eq_fun hc (lag_measurable_clusterName hf hc)).compl

private theorem lag_marker_eventually_avoided {X : Type*} (f : X → X) (c : X → Cantor)
    (z : X) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ LagMarker f c n z := by
  classical
  by_cases h : c z = lag_clusterName f c z
  · exact ⟨0, fun _ _ hM => hM.2 h⟩
  · have hdiff : ∃ i : ℕ, c z i ≠ lag_clusterName f c z i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hdiff
    refine ⟨i + 1, fun n hn hM => hi ?_⟩
    have hb := congrFun hM.1 (⟨i, by omega⟩ : Fin n)
    rwa [lag_clusterPrefix_name] at hb

private theorem lag_aperiodic_marker_hit {X : Type*} {f : X → X} {c : X → Cantor}
    (hc : Injective c) (n : ℕ) {x : X} (hx : ¬ LagPeriodicOrbit f x) :
    ∃ t, LagMarker f c n (f^[t] x) := by
  classical
  have rel (t : ℕ) : IteratedFuture f x (f^[t] x) := ⟨t, 0, rfl⟩
  have pref (t : ℕ) : lag_clusterPrefix f c n (f^[t] x) = lag_clusterPrefix f c n x :=
    (lag_clusterPrefix_invariant c (rel t) n).symm
  have name (t : ℕ) : lag_clusterName f c (f^[t] x) = lag_clusterName f c x :=
    (lag_clusterName_invariant c (rel t)).symm
  obtain ⟨t, _, ht⟩ := lag_clusterPrefix_often f c n x 0
  by_cases h : c (f^[t] x) = lag_clusterName f c x
  · obtain ⟨u, hu, hup⟩ := lag_clusterPrefix_often f c n x (t + 1)
    refine ⟨u, pref u ▸ hup, ?_⟩
    rw [name u]
    intro heq
    exact hx ⟨t, u, by omega, hc (h.trans heq.symm)⟩
  · refine ⟨t, pref t ▸ ht, ?_⟩
    rwa [name t]


/-- First recurrent-marker times record exact lags and synchronize states
on an aperiodic Borel orbit. -/
theorem exists_aperiodicIterationSynchronization {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (hAperiodic : ∀ x : X, Function.Injective (fun n : ℕ => (f^[n]) x)) :
    ∃ k : ℕ → X → ℕ, (∀ n, Measurable (k n)) ∧
      ∀ (x y : X) (a b : ℕ), (f^[a]) x = (f^[b]) y →
        ∃ N : ℕ, ∀ n ≥ N,
          ((k n x : ℤ) - (k n y : ℤ) = (a : ℤ) - (b : ℤ)) ∧
          (f^[k n x]) x = (f^[k n y]) y := by
  classical
  obtain ⟨c, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let P (n : ℕ) (x : X) (t : ℕ) : Prop := LagMarker f c n (f^[t] x)
  have hit (n : ℕ) (x : X) : ∃ t, P n x t :=
    lag_aperiodic_marker_hit hinj n (fun ⟨a,b,hab,he⟩ => hab.ne (hAperiodic x he))
  let k (n : ℕ) (x : X) : ℕ := Nat.find (hit n x)
  have hk (n : ℕ) : Measurable (k n) :=
    measurable_find (hit n) (fun t => (lag_measurableSet_marker hf hc n).preimage (hf.iterate t))
  have finiteAvoid (z : X) (l : ℕ) :
      ∃ N : ℕ, ∀ t < l, ∀ n ≥ N, ¬ LagMarker f c n (f^[t] z) := by
    have H (i : Fin l) := lag_marker_eventually_avoided f c (f^[i.val] z)
    choose m hm using H
    refine ⟨Finset.univ.sup m, fun t ht n hn => ?_⟩
    let i : Fin l := ⟨t, ht⟩
    have hle : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
    exact hm i n (hle.trans hn)
  refine ⟨k,hk,?_⟩
  intro x y a b hab
  obtain ⟨L, hL⟩ := finiteAvoid x a
  obtain ⟨M, hM⟩ := finiteAvoid y b
  refine ⟨max L M, fun n hn => ?_⟩
  have hitx : LagMarker f c n (f^[k n x] x) := Nat.find_spec (hit n x)
  have hity : LagMarker f c n (f^[k n y] y) := Nat.find_spec (hit n y)
  have hax : a ≤ k n x := le_of_not_gt (fun h => hL _ h n ((le_max_left L M).trans hn) hitx)
  have hby : b ≤ k n y := le_of_not_gt (fun h => hM _ h n ((le_max_right L M).trans hn) hity)
  have heq (r : ℕ) : f^[r + a] x = f^[r + b] y := by
    rw [iterate_add_apply, iterate_add_apply, hab]
  have hxy' : k n y ≤ k n x - a + b := Nat.find_min' (hit n y) (by
    change LagMarker f c n (f^[k n x - a + b] y)
    rw [← heq, Nat.sub_add_cancel hax]
    exact hitx)
  have hyx' : k n x ≤ k n y - b + a := Nat.find_min' (hit n x) (by
    change LagMarker f c n (f^[k n y - b + a] x)
    rw [heq, Nat.sub_add_cancel hby]
    exact hity)
  have offset : k n x - a + b = k n y := by omega
  exact ⟨by omega, by simpa only [Nat.sub_add_cancel hax, offset] using heq (k n x-a)⟩

theorem exists_aperiodicIterationPotentials {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (hAperiodic : ∀ x : X, Function.Injective (fun n : ℕ => (f^[n]) x)) :
    ∃ k : ℕ → X → ℕ, (∀ n, Measurable (k n)) ∧
      ∀ (x y : X) (a b : ℕ), (f^[a]) x = (f^[b]) y →
        ∃ N : ℕ, ∀ n ≥ N, (k n x : ℤ) - (k n y : ℤ) = (a : ℤ) - (b : ℤ) := by
  obtain ⟨k,hk,hs⟩ := exists_aperiodicIterationSynchronization f hf hAperiodic
  exact ⟨k,hk,fun x y a b h => (hs x y a b h).imp fun _ hN n hn => (hN n hn).1⟩

end HypersmoothCounterexamples.Comparisons
