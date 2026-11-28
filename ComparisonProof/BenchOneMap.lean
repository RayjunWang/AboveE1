import ComparisonProof.BenchFoundations

set_option autoImplicit false

open Function Set

namespace HypersmoothCounterexamples.Comparisons

/-- Two points in the relation of a single selfmap have a common iterate. -/
def IteratedFuture {X : Type*} (f : X → X) (x y : X) : Prop :=
  ∃ a b : ℕ, f^[a] x = f^[b] y

private theorem iteratedFuture_equivalence {X : Type*} (f : X → X) :
    Equivalence (IteratedFuture f) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨c + a, b + d, ?_⟩
    rw [iterate_add_apply, h, ← iterate_add_apply, add_comm c b,
      iterate_add_apply, h', ← iterate_add_apply]

private def Often {X : Type*} (f : X → X) (P : X → X → Prop) (x : X) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ P x (f^[k] x)

private theorem measurableSet_often {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {P : X → X → Prop}
    (hP : MeasurableSet {p : X × X | P p.1 p.2}) :
    MeasurableSet {x | Often f P x} := by
  have heq : {x | Often f P x} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋃ _ : n ≤ k, (fun x => (x, f^[k] x)) ⁻¹' {p | P p.1 p.2} := by
    ext x
    simp [Often]
  rw [heq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => hP.preimage (measurable_id.prodMk (hf.iterate k))

private theorem often_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) {P Q : X → Prop} (hPQ : ∀ z, P z ↔ Q z)
    (h : Often f (fun _ => P) x) : Often f (fun _ => Q) y := by
  obtain ⟨a, b, hab⟩ := hxy
  intro n
  obtain ⟨k, hk, hPk⟩ := h (n + a)
  have ha : a ≤ k := by omega
  refine ⟨(k - a) + b, by omega, (hPQ _).mp ?_⟩
  rw [iterate_add_apply, ← hab, ← iterate_add_apply, Nat.sub_add_cancel ha]
  exact hPk

private def initialBits {X : Type*} (c : X → Cantor) (n : ℕ) (x : X) : Fin n → Bool :=
  fun i => c x i.val

private theorem measurable_prefix {X : Type*} [MeasurableSpace X] {c : X → Cantor}
    (hc : Measurable c) (n : ℕ) : Measurable (initialBits c n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hc

/-- At each depth, take the lexicographically first prefix appearing
arbitrarily late along the orbit. -/
private noncomputable def clusterPrefix {X : Type*} (f : X → X) (c : X → Cantor) :
    (n : ℕ) → X → Fin n → Bool
  | 0 => fun _ i => Fin.elim0 i
  | n + 1 => fun x =>
    have := Classical.propDecidable (Often f (fun x z =>
      initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x)
    Fin.snoc (clusterPrefix f c n x)
      (if Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x
        then false else true)

private theorem prefix_succ {X : Type*} (c : X → Cantor) (n : ℕ) (z : X) :
    initialBits c (n + 1) z = Fin.snoc (initialBits c n z) (c z n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [initialBits]
  · simp [initialBits]

private theorem clusterPrefix_often {X : Type*} (f : X → X) (c : X → Cantor)
    (n : ℕ) (x : X) : Often f (fun x z => initialBits c n z = clusterPrefix f c n x) x := by
  classical
  induction n with
  | zero =>
    exact fun k => ⟨k, le_rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    let P : X → X → Prop := fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    by_cases hP : Often f P x
    · intro k
      obtain ⟨m, hkm, hp, hbit⟩ := hP k
      refine ⟨m, hkm, ?_⟩
      change initialBits c (n + 1) (f^[m] x) = clusterPrefix f c (n + 1) x
      have ht : Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [prefix_succ, hp, hbit, clusterPrefix, if_pos ht]
    · have hNo : ∃ b : ℕ, ∀ k : ℕ, b ≤ k →
          ¬ (initialBits c n (f^[k] x) = clusterPrefix f c n x ∧ c (f^[k] x) n = false) := by
        simpa only [Often, P, not_forall, not_exists, not_and] using hP
      obtain ⟨b, hb⟩ := hNo
      intro k
      obtain ⟨m, hm, hpm⟩ := ih (max k b)
      have hbit : c (f^[m] x) n = true := by
        cases ht : c (f^[m] x) n with
        | true => rfl
        | false => exact (hb m ((le_max_right k b).trans hm) ⟨hpm, ht⟩).elim
      refine ⟨m, (le_max_left k b).trans hm, ?_⟩
      change initialBits c (n + 1) (f^[m] x) = clusterPrefix f c (n + 1) x
      have ht : ¬ Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [prefix_succ, hpm, hbit, clusterPrefix, if_neg ht]

private theorem clusterPrefix_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) (n : ℕ) :
    clusterPrefix f c n x = clusterPrefix f c n y := by
  classical
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let P : X → Prop := fun z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    let Q : X → Prop := fun z => initialBits c n z = clusterPrefix f c n y ∧ c z n = false
    have heq : Often f (fun _ => P) x ↔ Often f (fun _ => Q) y :=
      ⟨often_transfer hxy (fun z => by simp [P, Q, ih]),
        often_transfer ((iteratedFuture_equivalence f).symm hxy)
          (fun z => by simp [P, Q, ih])⟩
    have hbit : (if Often f (fun _ => P) x then false else true) =
        (if Often f (fun _ => Q) y then false else true) := by rw [heq]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [clusterPrefix, Fin.snoc_last] using hbit
    · simpa only [clusterPrefix, Fin.snoc_castSucc] using congrFun ih j

private theorem measurable_clusterPrefix {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    Measurable (clusterPrefix f c n) := by
  classical
  induction n with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ n ih =>
    let P : X → X → Prop := fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    have hP : MeasurableSet {p : X × X | P p.1 p.2} :=
      (measurableSet_eq_fun ((measurable_prefix hc n).comp measurable_snd)
        (ih.comp measurable_fst)).inter
        (((measurable_pi_apply n).comp (hc.comp measurable_snd)) (measurableSet_singleton false))
    have hbit : Measurable (fun x => if Often f P x then false else true) :=
      Measurable.ite (measurableSet_often hf hP) measurable_const measurable_const
    apply measurable_pi_lambda
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [clusterPrefix, P] using hbit
    · simpa [clusterPrefix] using (measurable_pi_apply i).comp ih

private noncomputable def clusterName {X : Type*} (f : X → X) (c : X → Cantor) (x : X) :
    Cantor := fun n => clusterPrefix f c (n + 1) x (Fin.last n)

private theorem clusterPrefix_name {X : Type*} (f : X → X) (c : X → Cantor)
    (x : X) (n : ℕ) (i : Fin n) : clusterPrefix f c n x i = clusterName f c x i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases rfl (fun j => ?_) i
    simpa only [clusterPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using ih j

private theorem clusterName_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) :
    clusterName f c x = clusterName f c y :=
  funext fun n => congrFun (clusterPrefix_invariant c hxy (n + 1)) _

private theorem measurable_clusterName {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) :
    Measurable (clusterName f c) :=
  measurable_pi_lambda _ fun n => (measurable_pi_apply (Fin.last n)).comp
    (measurable_clusterPrefix hf hc (n + 1))

private def PeriodicOrbit {X : Type*} (f : X → X) (x : X) : Prop :=
  ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x

private theorem periodicOrbit_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) (hp : PeriodicOrbit f x) : PeriodicOrbit f y := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨r, s, hrs, hT⟩ := hp
  have hpad : f^[r + a] x = f^[s + a] x := by
    rw [add_comm r a, add_comm s a, iterate_add_apply, iterate_add_apply, hT]
  refine ⟨r + b, s + b, by omega, ?_⟩
  rwa [iterate_add_apply, iterate_add_apply, ← hab, ← iterate_add_apply, ← iterate_add_apply]

private theorem measurableSet_periodicOrbit {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {f : X → X} (hf : Measurable f) : MeasurableSet {x | PeriodicOrbit f x} := by
  have heq : {x | PeriodicOrbit f x} =
      ⋃ a : ℕ, ⋃ b : ℕ, ⋃ _ : a < b, {x | f^[a] x = f^[b] x} := by
    ext x
    simp [PeriodicOrbit]
  rw [heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => measurableSet_eq_fun (hf.iterate a) (hf.iterate b)

private theorem periodicOrbit_boundedRepresentation {X : Type*} {f : X → X} {x : X}
    {a b : ℕ} (hab : a < b) (hp : f^[a] x = f^[b] x) :
    ∀ t : ℕ, ∃ j < b, f^[t] x = f^[j] x := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < b
    · exact ⟨t, ht, rfl⟩
    · let t' := (t - b) + a
      have hlt : t' < t := by dsimp [t']; omega
      have htt : f^[t] x = f^[t'] x := by
        calc
          f^[t] x = f^[(t - b) + b] x := by rw [Nat.sub_add_cancel (by omega)]
          _ = f^[(t - b) + a] x := by rw [iterate_add_apply, iterate_add_apply, hp]
      obtain ⟨j, hj, heq⟩ := ih t' hlt
      exact ⟨j, hj, htt.trans heq⟩

private theorem periodicOrbit_name_realized {X : Type*} {f : X → X} (c : X → Cantor)
    {x : X} (hp : PeriodicOrbit f x) : ∃ t, c (f^[t] x) = clusterName f c x := by
  classical
  obtain ⟨a, b, hab, hperiod⟩ := hp
  by_contra! hn
  have hdiff : ∀ j : Fin b, ∃ i : ℕ, c (f^[j.val] x) i ≠ clusterName f c x i := by
    intro j
    by_contra! h
    exact hn j.val (funext h)
  choose d hd using hdiff
  let N := (Finset.univ.sup d) + 1
  obtain ⟨t, _, hprefix⟩ := clusterPrefix_often f c N x 0
  obtain ⟨j, hj, hrep⟩ := periodicOrbit_boundedRepresentation hab hperiod t
  let jj : Fin b := ⟨j, hj⟩
  have hDj : d jj < N := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ jj))
  have heq := congrFun hprefix (⟨d jj, hDj⟩ : Fin N)
  rw [clusterPrefix_name] at heq
  change c (f^[t] x) (d jj) = clusterName f c x (d jj) at heq
  rw [hrep] at heq
  exact hd jj heq

private def Marker {X : Type*} (f : X → X) (c : X → Cantor) (n : ℕ) (z : X) : Prop :=
  initialBits c n z = clusterPrefix f c n z ∧ c z ≠ clusterName f c z

private theorem measurableSet_marker {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    MeasurableSet {z | Marker f c n z} :=
  (measurableSet_eq_fun (measurable_prefix hc n) (measurable_clusterPrefix hf hc n)).inter
    (measurableSet_eq_fun hc (measurable_clusterName hf hc)).compl

private theorem marker_eventually_avoided {X : Type*} (f : X → X) (c : X → Cantor)
    (z : X) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ Marker f c n z := by
  classical
  by_cases h : c z = clusterName f c z
  · exact ⟨0, fun _ _ hM => hM.2 h⟩
  · have hdiff : ∃ i : ℕ, c z i ≠ clusterName f c z i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hdiff
    refine ⟨i + 1, fun n hn hM => hi ?_⟩
    have hb := congrFun hM.1 (⟨i, by omega⟩ : Fin n)
    rwa [clusterPrefix_name] at hb

private theorem aperiodic_marker_hit {X : Type*} {f : X → X} {c : X → Cantor}
    (hc : Injective c) (n : ℕ) {x : X} (hx : ¬ PeriodicOrbit f x) :
    ∃ t, Marker f c n (f^[t] x) := by
  classical
  have rel (t : ℕ) : IteratedFuture f x (f^[t] x) := ⟨t, 0, rfl⟩
  have pref (t : ℕ) : clusterPrefix f c n (f^[t] x) = clusterPrefix f c n x :=
    (clusterPrefix_invariant c (rel t) n).symm
  have name (t : ℕ) : clusterName f c (f^[t] x) = clusterName f c x :=
    (clusterName_invariant c (rel t)).symm
  obtain ⟨t, _, ht⟩ := clusterPrefix_often f c n x 0
  by_cases h : c (f^[t] x) = clusterName f c x
  · obtain ⟨u, hu, hup⟩ := clusterPrefix_often f c n x (t + 1)
    refine ⟨u, pref u ▸ hup, ?_⟩
    rw [name u]
    intro heq
    exact hx ⟨t, u, by omega, hc (h.trans heq.symm)⟩
  · refine ⟨t, pref t ▸ ht, ?_⟩
    rwa [name t]

private theorem measurable_iterate_variable {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {n : X → ℕ} (hn : Measurable n) :
    Measurable (fun x => f^[n x] x) := by
  intro S hS
  have hEq : (fun x => f^[n x] x) ⁻¹' S =
      ⋃ k : ℕ, (n ⁻¹' {k}) ∩ (f^[k] ⁻¹' S) := by
    ext x
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun k =>
    (hn (measurableSet_singleton k)).inter ((hf.iterate k) hS)

private def tagged (b : Bool) (s : Cantor) : Cantor
  | 0 => b
  | n + 1 => s n

private theorem measurable_tagged (b : Bool) : Measurable (tagged b) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact measurable_const
  | succ j => exact measurable_pi_apply j

/-- The first hits of recurrent prefix markers give an eventual-equality code. -/
theorem bench_iteratedFuture_borelReducible_E1 {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f) :
    BorelReducible (IteratedFuture f) E1 := by
  classical
  obtain ⟨c, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let P (n : ℕ) (x : X) (t : ℕ) : Prop := Marker f c n (f^[t] x) ∨ PeriodicOrbit f x
  have hit (n : ℕ) (x : X) : ∃ t, P n x t := by
    by_cases hx : PeriodicOrbit f x
    · exact ⟨0, Or.inr hx⟩
    · obtain ⟨t, ht⟩ := aperiodic_marker_hit hinj n hx
      exact ⟨t, Or.inl ht⟩
  let k (n : ℕ) (x : X) : ℕ := Nat.find (hit n x)
  have hm (n t : ℕ) : MeasurableSet {x | P n x t} :=
    ((measurableSet_marker hf hc n).preimage (hf.iterate t)).union
      (measurableSet_periodicOrbit hf)
  have hk (n : ℕ) : Measurable (k n) := measurable_find (hit n) (hm n)
  let q (x : X) (n : ℕ) :=
    if PeriodicOrbit f x then tagged true (clusterName f c x)
    else tagged false (c (f^[k n x] x))
  refine ⟨q, measurable_pi_lambda _ (fun n => ?_), fun x y => ?_⟩
  · exact Measurable.ite (measurableSet_periodicOrbit hf)
      ((measurable_tagged true).comp (measurable_clusterName hf hc))
      ((measurable_tagged false).comp (hc.comp (measurable_iterate_variable hf (hk n))))
  · constructor
    · intro hxy
      by_cases hx : PeriodicOrbit f x
      · have hy := periodicOrbit_transfer hxy hx
        exact ⟨0, fun n _ => by simp [q, hx, hy, clusterName_invariant c hxy]⟩
      · have hy : ¬ PeriodicOrbit f y := fun h =>
          hx (periodicOrbit_transfer ((iteratedFuture_equivalence f).symm hxy) h)
        obtain ⟨a, b, hab⟩ := hxy
        have finiteAvoid (z : X) (l : ℕ) :
            ∃ N : ℕ, ∀ t < l, ∀ n ≥ N, ¬ Marker f c n (f^[t] z) := by
          have H (i : Fin l) := marker_eventually_avoided f c (f^[i.val] z)
          choose m hm using H
          refine ⟨Finset.univ.sup m, fun t ht n hn => ?_⟩
          let i : Fin l := ⟨t, ht⟩
          have hle : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
          exact hm i n (hle.trans hn)
        obtain ⟨L, hL⟩ := finiteAvoid x a
        obtain ⟨M, hM⟩ := finiteAvoid y b
        refine ⟨max L M, fun n hn => ?_⟩
        have hitx : Marker f c n (f^[k n x] x) := (Nat.find_spec (hit n x)).resolve_right hx
        have hity : Marker f c n (f^[k n y] y) := (Nat.find_spec (hit n y)).resolve_right hy
        have hax : a ≤ k n x := le_of_not_gt (fun h => hL _ h n ((le_max_left L M).trans hn) hitx)
        have hby : b ≤ k n y := le_of_not_gt (fun h => hM _ h n ((le_max_right L M).trans hn) hity)
        have heq (r : ℕ) : f^[r + a] x = f^[r + b] y := by
          rw [iterate_add_apply, iterate_add_apply, hab]
        have hxy' : k n y ≤ k n x - a + b := Nat.find_min' (hit n y) (Or.inl (by
          rw [← heq, Nat.sub_add_cancel hax]
          exact hitx))
        have hyx' : k n x ≤ k n y - b + a := Nat.find_min' (hit n x) (Or.inl (by
          rw [heq, Nat.sub_add_cancel hby]
          exact hity))
        have hkEq : k n x - a + b = k n y := by omega
        have hstates : f^[k n x] x = f^[k n y] y := by
          simpa only [Nat.sub_add_cancel hax, hkEq] using heq (k n x - a)
        simp [q, hx, hy, hstates]
    · rintro ⟨n, hn⟩
      have heq := hn n le_rfl
      by_cases hx : PeriodicOrbit f x <;> by_cases hy : PeriodicOrbit f y
      · have heqn : clusterName f c x = clusterName f c y := by
          funext i
          simpa [q, hx, hy, tagged] using congrFun heq (i + 1)
        obtain ⟨a, ha⟩ := periodicOrbit_name_realized c hx
        obtain ⟨b, hb⟩ := periodicOrbit_name_realized c hy
        exact ⟨a, b, hinj (ha.trans (heqn.trans hb.symm))⟩
      · have := congrFun heq 0
        simp [q, hx, hy, tagged] at this
      · have := congrFun heq 0
        simp [q, hx, hy, tagged] at this
      · have hh : c (f^[k n x] x) = c (f^[k n y] y) := by
          funext i
          simpa [q, hx, hy, tagged] using congrFun heq (i + 1)
        exact ⟨k n x, k n y, hinj hh⟩

end HypersmoothCounterexamples.Comparisons
