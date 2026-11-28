import ComparisonProof.OrbitLabelSplit
import ComparisonProof.CountableSelection

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

set_option maxHeartbeats 1400000 in
/-- The tail-limit partition gives a Borel label whose every value occurs
in every translated orthant on the infinite-tail stratum. -/
theorem exists_cofinal_tailLabel {d : ℕ} {A J : Type*} [Countable J] [Nonempty J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y) :
    ∃ label : InfiniteTailOrbitArray d A → ℕ, Measurable label ∧
      ∀ (x : InfiniteTailOrbitArray d A) (a : Quadrant d) (j : ℕ),
        ∃ (u : Quadrant d) (z : InfiniteTailOrbitArray d A),
          (∀ i, a i ≤ u i) ∧ z.val = forward u x.val ∧ label z = j := by
  classical
  let X := InfiniteTailOrbitArray d A
  let K (x : X) := tailOrbitLimit x.val
  let Q := J × Bool
  let L := List Q
  letI : Encodable Q := Encodable.ofCountable Q
  letI : MeasurableSpace Q := ⊤
  letI : MeasurableSingletonClass Q := ⟨fun _ => trivial⟩
  letI : MeasurableSpace L := ⊤
  letI : MeasurableSingletonClass L := ⟨fun _ => trivial⟩
  let dflt : Q := (Classical.choice (inferInstance : Nonempty J), false)
  let named (k : ℕ) : Q := (Encodable.decode k : Option Q).getD dflt
  have named_eq (q : Q) : named (Encodable.encode q) = q := by
    simp [named, Encodable.encodek]
  let ok (x : X) (l : L) (n : ℕ) := labelSplit obs (K x) l (named n)
  have exists_ok (x : X) (l : L) (hi : (K x ∩ probeCylinder obs l).Infinite) :
      ∃ n, ok x l n := by
    obtain ⟨q, hq⟩ := exists_labelSplit obs hsep hi
    refine ⟨Encodable.encode q, ?_⟩
    change labelSplit obs (K x) l (named (Encodable.encode q))
    rwa [named_eq]
  let select (x : X) (l : L) : Q :=
    if h : ∃ n, ok x l n then named (Nat.find h) else dflt
  have select_good (x : X) (l : L) (h : ∃ n, ok x l n) :
      labelSplit obs (K x) l (select x l) := by
    change labelSplit obs (K x) l
      (if h : ∃ n, ok x l n then named (Nat.find h) else dflt)
    rw [dif_pos h]
    exact Nat.find_spec h
  let stage (x : X) : ℕ → L :=
    Nat.rec [] (fun _ l => select x l :: l)
  let pick (x : X) (n : ℕ) := select x (stage x n)
  let dropped (x : X) (n : ℕ) := ((pick x n).1, !(pick x n).2) :: stage x n
  have good (x : X) (n : ℕ) : (K x ∩ probeCylinder obs (stage x n)).Infinite := by
    induction n with
    | zero => simpa [stage, probeCylinder, K] using x.property
    | succ n hn => exact (select_good x (stage x n) (exists_ok x (stage x n) hn)).1
  have hit (x : X) (n : ℕ) : (K x ∩ probeCylinder obs (dropped x n)).Nonempty :=
    (select_good x (stage x n) (exists_ok x _ (good x n))).2
  have hstep (n : ℕ) (hm : Measurable fun x : X => stage x n) :
      Measurable fun x : X => pick x n := by
    have ex (x : X) : ∃ k, ok x (stage x n) k := exists_ok x _ (good x n)
    have htests (k : ℕ) : MeasurableSet {x : X | ok x (stage x n) k} := by
      refine measurableSet_countable_choice_test (P := fun l x => ok x l k) hm ?_
      intro l
      exact (measurableSet_tailLabelSplit obs hc hsep l (named k)).preimage measurable_subtype_coe
    have hmed : Measurable fun x : X => named (Nat.find (ex x)) :=
      (measurable_of_countable named).comp (measurable_find ex htests)
    convert hmed using 1
    funext x
    change (if h : ∃ k, ok x (stage x n) k then named (Nat.find h) else dflt) = _
    rw [dif_pos (ex x)]
  have hstage (n : ℕ) : Measurable fun x : X => stage x n := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_of_countable (fun p : Q × L => p.1 :: p.2)).comp
        ((hstep n ih).prodMk ih)
  have hdrop (n : ℕ) : Measurable fun x : X => dropped x n :=
    (measurable_of_countable (fun p : Q × L => (p.1.1, !p.1.2) :: p.2)).comp
      ((hstep n (hstage n)).prodMk (hstage n))
  have select_eq {x y : X} (he : K x = K y) (l : L) (hx : ∃ k, ok x l k)
      (hy : ∃ k, ok y l k) : select x l = select y l := by
    have hk (k : ℕ) : ok x l k ↔ ok y l k := by
      change labelSplit obs (K x) l (named k) ↔ labelSplit obs (K y) l (named k)
      rw [he]
    have hfind := least_index_eq_of_iff hx hy hk
    change (if h : ∃ k, ok x l k then named (Nat.find h) else dflt) =
      (if h : ∃ k, ok y l k then named (Nat.find h) else dflt)
    rw [dif_pos hx, dif_pos hy, hfind]
  have stages_eq {x y : X} (he : K x = K y) (n : ℕ) : stage x n = stage y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change select x (stage x n) :: stage x n = select y (stage y n) :: stage y n
      have hx := exists_ok x _ (good x n)
      have hy : ∃ k, ok y (stage x n) k := ih.symm ▸ exists_ok y _ (good y n)
      rw [← ih, select_eq he (stage x n) hx hy]
  have picks_eq {x y : X} (he : K x = K y) (n : ℕ) : pick x n = pick y n := by
    let es := stages_eq he n
    change select x (stage x n) = select y (stage y n)
    have hx := exists_ok x _ (good x n)
    have hy : ∃ k, ok y (stage x n) k := es.symm ▸ exists_ok y _ (good y n)
    rw [← es, select_eq he (stage x n) hx hy]
  have drops_eq {x y : X} (he : K x = K y) (n : ℕ) : dropped x n = dropped y n := by
    change ((pick x n).1, !(pick x n).2) :: stage x n =
      ((pick y n).1, !(pick y n).2) :: stage y n
    rw [picks_eq he n, stages_eq he n]
  have kept (x : X) (n m : ℕ) (hnm : n < m) : pick x n ∈ stage x m := by
    induction m with
    | zero => omega
    | succ m ih =>
      change pick x n ∈ pick x m :: stage x m
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hnm) with hn | he
      · exact List.mem_cons_of_mem _ (ih hn)
      · subst m
        exact List.mem_cons_self
  have exclusive (x : X) {n m : ℕ}
      (hn : x.val ∈ probeCylinder obs (dropped x n))
      (hm : x.val ∈ probeCylinder obs (dropped x m)) : n = m := by
    have impossible (i j : ℕ) (hij : i < j)
        (hi : x.val ∈ probeCylinder obs (dropped x i))
        (hj : x.val ∈ probeCylinder obs (dropped x j)) : False := by
      have h1 : obs (pick x i).1 x.val = !(pick x i).2 :=
        hi ((pick x i).1, !(pick x i).2) List.mem_cons_self
      have h2 : obs (pick x i).1 x.val = (pick x i).2 :=
        hj (pick x i) (List.mem_cons_of_mem _ (kept x i j hij))
      have oppose (b : Bool) : b ≠ !b := by
        cases b <;> decide
      exact oppose _ (h2.symm.trans h1)
    rcases lt_trichotomy n m with h | h | h
    · exact (impossible n m h hn hm).elim
    · exact h
    · exact (impossible m n h hm hn).elim
  let exited (x : X) (n : ℕ) := x.val ∈ probeCylinder obs (dropped x n)
  have hExit (n : ℕ) : MeasurableSet {x : X | exited x n} :=
    measurableSet_countable_choice_test (hdrop n) (fun l =>
      (probeCylinder_isClopen obs hc l).2.measurableSet.preimage measurable_subtype_coe)
  let task (x : X) (n : ℕ) := exited x n ∨ n = 0 ∧ ∀ j, ¬ exited x j
  have taskExists (x : X) : ∃ n, task x n := by
    by_cases h : ∃ n, exited x n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, fun n hn => h ⟨n, hn⟩⟩⟩
  let label (x : X) := Nat.find (taskExists x)
  have hlabel : Measurable label := by
    refine measurable_find taskExists fun n => ?_
    have hnone : MeasurableSet {x : X | ∀ j, ¬ exited x j} := by
      rw [show {x : X | ∀ j, ¬ exited x j} = ⋂ j, {x : X | exited x j}ᶜ by
        ext x; simp]
      exact MeasurableSet.iInter fun j => (hExit j).compl
    change MeasurableSet ({x : X | exited x n} ∪
      {x : X | n = 0 ∧ ∀ j, ¬ exited x j})
    refine (hExit n).union ?_
    by_cases eq : n = 0 <;> simp [eq, hnone]
  refine ⟨label, hlabel, ?_⟩
  intro x a j
  classical
  let n := Finset.univ.sup a
  have hU := probeCylinder_isClopen obs hc (dropped x j)
  obtain ⟨u, hu, hm⟩ := (tailOrbitLimit_hits_iff_cofinal x.val hU).mp (hit x j) n
  let z : X := ⟨forward u x.val, (tailOrbitLimit_forward_eq x.val u).symm ▸ x.property⟩
  have kz : K z = K x := tailOrbitLimit_forward_eq x.val u
  have extz : exited z j := by
    change z.val ∈ probeCylinder obs (dropped z j)
    rw [drops_eq kz j]
    exact hm
  have same : label z = j := by
    have ws := Nat.find_spec (taskExists z)
    rcases ws with hw | hf
    · exact exclusive z hw extz
    · exact (hf.2 j extz).elim
  exact ⟨u, z, fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (hu i), rfl, same⟩

end HypersmoothCounterexamples.Comparisons

