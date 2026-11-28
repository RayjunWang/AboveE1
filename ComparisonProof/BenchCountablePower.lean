import ComparisonProof.BenchCountableFiber

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private abbrev BenchCountablePowerRows := ℕ → Cantor

private structure FreezeStage (S : Set BenchCountablePowerRows) where
  x : BenchCountablePowerRows
  x_mem : x ∈ S
  U : Set BenchCountablePowerRows
  U_open : IsOpen U
  x_mem_U : x ∈ U

/-- Freezing finitely many output coordinates at each step excludes a
reduction of E1 to the countable product of any countable Borel relation. -/
theorem bench_E1_not_borelReducible_countablePower
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : X → X → Prop}
    (hE : ∀ x, {y | E x y}.Countable) :
    ¬ BorelReducible E1 (PowerRel (ι := ℕ) E) := by
  classical
  rintro ⟨f,hf,hred⟩
  obtain ⟨code,hCode,hi⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (i : ℕ) (x : BenchCountablePowerRows) := code (f x i)
  have hG (i : ℕ) : Measurable (g i) := hCode.comp ((measurable_pi_apply i).comp hf)
  have hCount (i n : ℕ) (x : BenchCountablePowerRows) :
      (range (fun r : Cantor => g i (Function.update x n r))).Countable := by
    apply ((hE (f x i)).image code).mono
    rintro _ ⟨r,rfl⟩
    have he : E1 x (Function.update x n r) :=
      ⟨n+1, fun k hk => (Function.update_of_ne (by omega) _ _).symm⟩
    exact ⟨f (Function.update x n r) i, (hred _ _).mp he i, rfl⟩
  let Good (x : BenchCountablePowerRows) : Prop := ∀ i n : ℕ, ∃ W : Set Cantor,
      IsOpen W ∧ x n ∈ W ∧ ∀ᶠ r in residual Cantor, r ∈ W →
        g i (Function.update x n r) = g i x
  have hGood : setOf Good ∈ residual BenchCountablePowerRows :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun n =>
      bench_countableFiber_rowLocallyConstant (g i) (hG i) n (hCount i n)
  let G (x : BenchCountablePowerRows) (i : ℕ) := g i x
  obtain ⟨D,hDG,hDd,hDG'⟩ := bench_measurable_continuousOn_denseGdelta G
    (measurable_pi_lambda _ hG)
  obtain ⟨U,hUo,hUd,hUc,hIn⟩ := mem_residual_iff.mp (residual_of_dense_Gδ hDG hDd)
  letI : Countable U := hUc.to_subtype
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (Option U)
  let Ustep (n : ℕ) : Set BenchCountablePowerRows := (enum n).elim univ Subtype.val
  have hUstep (n : ℕ) : IsOpen (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep,he]
    | some u => simpa [Ustep,he] using hUo u u.property
  have hUstepDense (n : ℕ) : Dense (Ustep n) := by
    cases he : enum n with
    | none => simp [Ustep,he]
    | some u => simpa [Ustep,he] using hUd u u.property
  let Needed : Set BenchCountablePowerRows := {x | Good x ∧ ∀ n, x ∈ Ustep n}
  have hNeeded : Needed ∈ residual BenchCountablePowerRows := (Filter.Eventually.and hGood
    (eventually_countable_forall.mpr (fun n => residual_of_dense_open (hUstep n) (hUstepDense n))))
  have hD (x : BenchCountablePowerRows) (hx : ∀ n, x ∈ Ustep n) : x ∈ D := by
    apply hIn
    intro u hu
    obtain ⟨n,hn⟩ := hEnum (some ⟨u,hu⟩)
    simpa [Ustep,hn] using hx n
  obtain ⟨S,hS,hSN,hSRows⟩ := bench_residual_rowClosed hNeeded
  obtain ⟨x₀,hx₀⟩ := (dense_of_mem_residual hS).nonempty
  let first : FreezeStage S := ⟨x₀,hx₀,univ,isOpen_univ,trivial⟩
  let Spec (n : ℕ) (a b : FreezeStage S) :=
    (∀ i, i ≠ n → b.x i = a.x i) ∧ b.x n ≠ a.x n ∧
      closure b.U ⊆ a.U ∩ Ustep n ∧ ∀ i ≤ n, g i b.x = g i a.x
  have advance (n : ℕ) (a : FreezeStage S) : ∃ b, Spec n a b := by
    choose W hWo hWm hW using fun i : Fin (n+1) => (hSN a.x_mem).1 i.val n
    let Q := a.U ∩ Ustep n
    have hQo : IsOpen Q := a.U_open.inter (hUstep n)
    have haQ : a.x ∈ Q := ⟨a.x_mem_U, (hSN a.x_mem).2 n⟩
    let update (r : Cantor) := Function.update a.x n r
    have hu : Continuous update := continuous_const.update n continuous_id
    let V : Set Cantor := (update ⁻¹' Q) ∩ ⋂ i, W i
    have hV : IsOpen V := (hQo.preimage hu).inter (isOpen_iInter_of_finite hWo)
    have hv : a.x n ∈ V := ⟨by simpa only [update, mem_preimage, Function.update_eq_self]
      using haQ, mem_iInter.mpr hWm⟩
    have hAll : ∀ᶠ r in residual Cantor, ∀ i : Fin (n+1), r ∈ W i →
        g i (update r) = g i a.x := eventually_countable_forall.mpr hW
    obtain ⟨r, hrV, hrne, hrS, hrF⟩ := (dense_of_mem_residual
      ((bench_residual_otherRow (a.x n)).and ((hSRows a.x a.x_mem n).and hAll))).inter_open_nonempty
        V hV ⟨_,hv⟩
    obtain ⟨B,hB,hrB,hsub⟩ := normal_exists_closure_subset isClosed_singleton hQo
      (singleton_subset_iff.mpr (show update r ∈ Q from hrV.1))
    let b : FreezeStage S := ⟨update r, hrS, B, hB, hrB (mem_singleton _)⟩
    refine ⟨b, fun i hi => Function.update_of_ne hi _ _, ?_, hsub, ?_⟩
    · simpa [b,update] using hrne
    · intro i hi
      let j : Fin (n+1) := ⟨i, Nat.lt_succ_of_le hi⟩
      exact hrF j (mem_iInter.mp hrV.2 j)
  let stage : ℕ → FreezeStage S := Nat.rec first (fun n a => Classical.choose (advance n a))
  have hStep (n : ℕ) : Spec n (stage n) (stage (n+1)) := Classical.choose_spec (advance n (stage n))
  let z (n : ℕ) : BenchCountablePowerRows := (stage n).x
  have hPast (i n : ℕ) (hn : i+1 ≤ n) : z n i = z (i+1) i := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hStep n).1 i (by omega)).trans ih
  have hFuture (i n : ℕ) (hn : n ≤ i) : z n i = x₀ i := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((hStep n).1 i (by omega)).trans (ih (by omega))
  let y : BenchCountablePowerRows := fun i => z (i+1) i
  have hy : Tendsto z atTop (𝓝 y) := tendsto_pi_nhds.mpr (fun i =>
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i+1,fun n hn => (hPast i n hn).symm⟩))
  have hMono : Antitone (fun n => (stage n).U) := antitone_nat_of_succ_le (fun n =>
    subset_closure.trans ((hStep n).2.2.1.trans inter_subset_left))
  have hyD : y ∈ D := hD y fun n =>
    inter_subset_right ((hStep n).2.2.1 (isClosed_closure.mem_of_tendsto hy
      (eventually_atTop.mpr ⟨n+1, fun m hm => subset_closure (hMono hm (stage m).x_mem_U)⟩)))
  have hlim : Tendsto (fun n => G (z n)) atTop (𝓝 (G y)) :=
    (hDG' y hyD).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hy
      (Filter.Eventually.of_forall (fun n => hD (z n) (hSN (stage n).x_mem).2)))
  have hFreeze (i n : ℕ) (hin : i ≤ n) : g i (z n) = g i (z i) := by
    induction n,hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hStep n).2.2.2 i hn).trans ih
  have hlimRel (i : ℕ) : f y i = f (z i) i := by
    apply hi
    exact tendsto_nhds_unique
      ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i, fun n hn => (hFreeze i n hn).symm⟩))
  have hE1 (n : ℕ) : E1 x₀ (z n) := ⟨n, fun k hk => (hFuture k n hk).symm⟩
  have hxy : E1 x₀ y := (hred _ _).mpr fun i =>
    (hlimRel i).symm ▸ (hred _ _).mp (hE1 i) i
  obtain ⟨n, hn⟩ := hxy
  exact (hStep n).2.1 ((hn n le_rfl).symm.trans (hFuture n n le_rfl).symm)

end HypersmoothCounterexamples.Comparisons
