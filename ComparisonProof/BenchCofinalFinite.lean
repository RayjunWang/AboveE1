import ComparisonProof.BenchFoundations

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private abbrev Word := Σ n : ℕ, Fin n → Bool

private def HasWord (r : Cantor) (w : Word) : Prop :=
  ∀ i : Fin w.1, r i.val = w.2 i

private theorem hasWord_measurable {X : Type*} [MeasurableSpace X]
    {r : X → Cantor} (hr : Measurable r) (w : Word) :
    MeasurableSet {x | HasWord (r x) w} := by
  simpa only [HasWord, setOf_forall] using
    (MeasurableSet.iInter fun i : Fin w.1 =>
      measurableSet_eq_fun ((measurable_pi_apply i.val).comp hr) measurable_const)

private theorem finite_words_determine {A : Type*} {S : Set A} (hS : S.Finite)
    (r : A → Cantor) (c : Cantor)
    (h : ∀ w : Word, HasWord c w → ∃ a ∈ S, HasWord (r a) w) :
    ∃ a ∈ S, r a = c := by
  classical
  by_contra! hn
  have hdiff (a : S) : ∃ i : ℕ, r a.val i ≠ c i :=
    not_forall.mp (funext_iff.not.mp (hn a a.property))
  choose i hi using hdiff
  letI : Fintype S := hS.fintype
  let k := Finset.univ.sup i + 1
  let w : Word := ⟨k, fun j => c j.val⟩
  obtain ⟨a, ha, haw⟩ := h w (fun _ => rfl)
  let b : S := ⟨a, ha⟩
  have hik : i b < k := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b))
  exact hi b (haw ⟨i b, hik⟩)

/-- If a hypersmooth refinement of common futures has finite index on each
forward orbit, the cofinally represented refinement classes give a Borel
eventual-equality code for the entire common-future relation. -/
theorem bench_commonFuture_of_finite_orbit_refinement {d : ℕ} {X : Type*}
    [MeasurableSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (g : X → ℕ → Cantor) (hg : Measurable g)
    (hRefine : ∀ x y, E1 (g x) (g y) → ActionRel (d := d) x y)
    (hFinite : ∀ x : X, ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, E1 (g (a +ᵥ x)) (g (b +ᵥ x))) :
    Hypersmooth (ActionRel (d := d) (X := X)) := by
  classical
  apply bench_hypersmooth_iff_borelReducible_E1.mpr
  let F (x y : X) := E1 (g x) (g y)
  have hF : Equivalence F := bench_eventualEq_equivalence.comap g
  let Qual (x : X) (a : Quadrant d) : Prop :=
    ∀ b : Quadrant d, ∃ c : Quadrant d, F (a +ᵥ x) ((b + c) +ᵥ x)
  have hQualMeas (a : Quadrant d) : MeasurableSet {x | Qual x a} := by
    simp only [Qual, setOf_forall, setOf_exists]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iUnion (fun c => ?_))
    exact bench_measurableSet_eventualEq.preimage
      ((hg.comp (hT a)).prodMk (hg.comp (hT (b + c))))
  have hQualTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Qual x a) : ∃ b, Qual y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨u, v, huv⟩ := hxy
    obtain ⟨c, hac⟩ := ha u
    have hAlign (z : Quadrant d) : (u + z) +ᵥ x = (v + z) +ᵥ y := by
      rw [add_comm u z, add_comm v z, add_vadd, add_vadd, huv]
    rw [hAlign c] at hac
    refine ⟨v + c, ?_, hac⟩
    intro b
    obtain ⟨t, hat⟩ := ha (u + b)
    rw [add_assoc u b t, hAlign, ← add_assoc, add_comm v b, add_assoc] at hat
    exact ⟨v + t, hF.trans (hF.symm hac) hat⟩
  have hQualNonempty (x : X) : ∃ a, Qual x a := by
    by_contra! hn
    obtain ⟨S, hS⟩ := hFinite x
    have hObs (a : Quadrant d) : ∃ b : Quadrant d, ∀ c : Quadrant d,
        ¬ F (a +ᵥ x) ((b + c) +ᵥ x) := by
      simpa only [Qual, not_forall, not_exists] using hn a
    choose obs hobs using hObs
    obtain ⟨b, hb, hab⟩ := hS (∑ a ∈ S, obs a)
    have heq : obs b + (∑ a ∈ S.erase b, obs a) = ∑ a ∈ S, obs a :=
      Finset.add_sum_erase _ _ hb
    exact hobs b _ (heq.symm ▸ hF.symm hab)
  let Rep (x : X) (a : Quadrant d) : Prop := Qual x a ∧
    ∀ b : Quadrant d, Encodable.encode b < Encodable.encode a →
      Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)
  have hRepMeas (a : Quadrant d) : MeasurableSet {x | Rep x a} := by
    change MeasurableSet ({x | Qual x a} ∩ {x | ∀ b : Quadrant d,
      Encodable.encode b < Encodable.encode a → Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)})
    apply (hQualMeas a).inter
    simp only [setOf_forall]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iInter (fun (_ : Encodable.encode b <
      Encodable.encode a) => ?_))
    have hm : MeasurableSet {x | F (a +ᵥ x) (b +ᵥ x)} :=
      bench_measurableSet_eventualEq.preimage ((hg.comp (hT a)).prodMk (hg.comp (hT b)))
    exact ((hQualMeas b).inter hm).compl.congr (Set.ext (fun _ => by simp))
  have hRepChoose {x : X} {a : Quadrant d} (ha : Qual x a) :
      ∃ b, Rep x b ∧ F (a +ᵥ x) (b +ᵥ x) := by
    let P (n : ℕ) : Prop := ∃ b : Quadrant d, Encodable.encode b = n ∧
      Qual x b ∧ F (a +ᵥ x) (b +ᵥ x)
    have hex : ∃ n, P n := ⟨Encodable.encode a, a, rfl, ha, hF.refl _⟩
    obtain ⟨b, hb, hbq, hab⟩ := Nat.find_spec hex
    exact ⟨b, ⟨hbq, fun c hc hcq hbc =>
      Nat.not_lt_of_ge (Nat.find_min' hex ⟨c, rfl, hcq, hF.trans hab hbc⟩)
        (hb ▸ hc)⟩, hab⟩
  have hRepEq {x : X} {a b : Quadrant d} (ha : Rep x a) (hb : Rep x b)
      (hab : F (a +ᵥ x) (b +ᵥ x)) : a = b := by
    rcases lt_trichotomy (Encodable.encode a) (Encodable.encode b) with hlt | heq | hgt
    · exact (hb.2 a hlt ha.1 (hF.symm hab)).elim
    · exact Encodable.encode_injective heq
    · exact (ha.2 b hgt hb.1 hab).elim
  have hRepFinite (x : X) : (setOf (Rep x)).Finite := by
    obtain ⟨S, hS⟩ := hFinite x
    choose sel hsel hlink using hS
    have hInj : Set.InjOn sel (setOf (Rep x)) := by
      intro a ha b hb heq
      exact hRepEq ha hb (hF.trans (hlink a) (heq ▸ hF.symm (hlink b)))
    exact Set.Finite.of_finite_image (S.finite_toSet.subset (by
      rintro _ ⟨a, _, rfl⟩
      exact hsel a)) hInj
  have hRepTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Rep x a) : ∃ b, Rep y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨b, hb, hab⟩ := hQualTransfer hxy ha.1
    obtain ⟨c, hc, hbc⟩ := hRepChoose hb
    exact ⟨c, hc, hF.trans hab hbc⟩
  obtain ⟨code, hcode, hcodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ → Cantor)
  obtain ⟨word, hword⟩ := (exists_surjective_nat Word)
  let tail (x : X) (a : Quadrant d) (k : ℕ) := code (fun n => g (a +ᵥ x) (k+n))
  let C (x : X) (k n : ℕ) : Bool :=
    if ∃ a : Quadrant d, Rep x a ∧ HasWord (tail x a k) (word n) then true else false
  have hTailMeas (a : Quadrant d) (k : ℕ) : Measurable (fun x => tail x a k) :=
    hcode.comp (measurable_pi_lambda _ (fun n =>
      (measurable_pi_apply (k+n)).comp (hg.comp (hT a))))
  refine ⟨C, measurable_pi_lambda _ (fun k => measurable_pi_lambda _ (fun n => ?_)), ?_⟩
  · apply Measurable.ite _ measurable_const measurable_const
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun a =>
      (hRepMeas a).inter (hasWord_measurable (hTailMeas a k) (word n)))
  intro x y
  have eventuallyTransfer {u v : X} (huv : ActionRel (d := d) u v) : ∃ k : ℕ,
      ∀ a : Quadrant d, Rep u a → ∀ l ≥ k, ∃ b : Quadrant d,
        Rep v b ∧ tail u a l = tail v b l := by
    let S := (hRepFinite u).toFinset
    have hS (a : S) : Rep u a.val :=
      (Set.Finite.mem_toFinset (hRepFinite u)).mp a.property
    have h (a : S) : ∃ b : Quadrant d, Rep v b ∧ F (a.val +ᵥ u) (b +ᵥ v) :=
      hRepTransfer huv (hS a)
    choose b hb hF' using h
    have hN (a : S) : ∃ N : ℕ, ∀ l ≥ N, g (a.val +ᵥ u) l = g (b a +ᵥ v) l :=
      hF' a
    choose N hN' using hN
    refine ⟨Finset.univ.sup N, fun a ha l hl => ?_⟩
    let a' : S := ⟨a, (Set.Finite.mem_toFinset (hRepFinite u)).mpr ha⟩
    have hle : N a' ≤ l := (Finset.le_sup (Finset.mem_univ a')).trans hl
    exact ⟨b a', hb a', congrArg code (funext (fun n =>
      hN' a' (l+n) (hle.trans (Nat.le_add_right _ _))))⟩
  constructor
  · intro hxy
    obtain ⟨a, ha⟩ := eventuallyTransfer hxy
    obtain ⟨b, hb⟩ := eventuallyTransfer (bench_actionRel_equivalence.symm hxy)
    refine ⟨max a b, fun k hk => funext (fun n => ?_)⟩
    have heq : (∃ c, Rep x c ∧ HasWord (tail x c k) (word n)) ↔
        (∃ c, Rep y c ∧ HasWord (tail y c k) (word n)) := by
      constructor
      · rintro ⟨c, hc, hcWord⟩
        obtain ⟨e, he, heEq⟩ := ha c hc k ((le_max_left _ _).trans hk)
        exact ⟨e, he, heEq ▸ hcWord⟩
      · rintro ⟨c, hc, hcWord⟩
        obtain ⟨e, he, heEq⟩ := hb c hc k ((le_max_right _ _).trans hk)
        exact ⟨e, he, heEq ▸ hcWord⟩
    simp [C, heq]
  · rintro ⟨k, hk⟩
    obtain ⟨a, hqa⟩ := hQualNonempty x
    obtain ⟨b, hb, _⟩ := hRepChoose hqa
    have hWords (w : Word) (hw : HasWord (tail x b k) w) :
        ∃ c ∈ setOf (Rep y), HasWord (tail y c k) w := by
      obtain ⟨n, rfl⟩ := hword w
      have hBit := congrFun (hk k le_rfl) n
      have hTrue : C x k n = true := if_pos ⟨b, hb, hw⟩
      have hTrue' : C y k n = true := hBit ▸ hTrue
      simpa [C] using hTrue'
    obtain ⟨c, _, heq⟩ := finite_words_determine (hRepFinite y) (fun a => tail y a k)
      (tail x b k) hWords
    have hRel : F (b +ᵥ x) (c +ᵥ y) := by
      refine ⟨k, fun n hn => ?_⟩
      simpa [Nat.add_sub_of_le hn] using (congrFun (hcodeInj heq) (n - k)).symm
    exact bench_actionRel_equivalence.trans (bench_actionRel_translate b x)
      (bench_actionRel_equivalence.trans (hRefine _ _ hRel)
        (bench_actionRel_equivalence.symm (bench_actionRel_translate c y)))

end HypersmoothCounterexamples.Comparisons
