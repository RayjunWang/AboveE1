import ComparisonProof.BenchMixedEnumeration
import ComparisonProof.BenchOneMapLag
import ComparisonProof.BenchSchneiderCropDirection

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Function

universe u

private def AperiodicSequence {A : Type u} (z : ℕ → A) := ∀ a b : ℕ, a ≠ b → ∃ n, z (n+a) ≠ z (n+b)

private theorem measurableSet_aperiodicSequence {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {z : ℕ → A | AperiodicSequence z} := by
  have he : {z : ℕ → A | AperiodicSequence z} =
      ⋂ (a : ℕ), ⋂ (b : ℕ), ⋂ (_ : a ≠ b), ⋃ n : ℕ, {z | z (n+a) ≠ z (n+b)} := by
    ext z
    simp [AperiodicSequence]
  rw [he]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun n => (measurableSet_eq_fun
      (measurable_pi_apply (n+a) : Measurable (fun z : ℕ → A => z (n+a)))
      (measurable_pi_apply (n+b))).compl

private def seqNext {A : Type u} (z : {z : ℕ → A // AperiodicSequence z}) :
    {z : ℕ → A // AperiodicSequence z} := ⟨fun n => z.val (n+1),fun a b h => by
  obtain ⟨n,hn⟩ := z.property (a+1) (b+1) (fun e => h (Nat.add_right_cancel e))
  exact ⟨n, by simpa only [add_assoc] using hn⟩⟩

private theorem seqNext_iterate {A : Type u} (z : {z : ℕ → A // AperiodicSequence z}) (m n : ℕ) :
    (seqNext^[m] z).val n = z.val (n+m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (seqNext^[m] z).val (n+1) = _
    rw [ih]
    rw [show n+1+m = n+m.succ by omega]

def mixedWideSection {A : Type u} (i : Fin 2) : Set (FreeArray 2 A) :=
  {x | MixedWide x.val ∧ MixedCofinalSide i x.val}

theorem measurableSet_mixedWideSection {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) : MeasurableSet (mixedWideSection (A := A) i) :=
  (measurableSet_mixedWide.inter (measurableSet_mixedCofinalSide i)).preimage measurable_subtype_coe

theorem mixedWideSection_crops {A : Type u} [MeasurableSpace A] [StandardBorelSpace A] (i : Fin 2) :
    SynchronizedCropsOn (mixedWideSection (A := A) i) := by
  let X := mixedWideSection (A := A) i
  let Y := {z : ℕ → MixedArray A // AperiodicSequence z}
  letI : StandardBorelSpace Y := measurableSet_aperiodicSequence.standardBorel
  let lift (x : X) : MixedWideSide i := ⟨x.val.val,x.property⟩
  have hLift : Measurable lift :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let pos (n : ℕ) (x : X) := mixedRecordAt i (lift x) n
  have hpos (n : ℕ) : Measurable (pos n) := (measurable_mixedRecordAt i n).comp hLift
  let sample (x : X) (n : ℕ) := forward (pos n x) x.val.val
  have hAp (x : X) : AperiodicSequence (sample x) := by
    intro a b h
    refine ⟨0,fun e => h ?_⟩
    simp only [zero_add] at e
    exact (mixedRecordAt_strictMono i (lift x)).injective
      (congrFun (x.val.property e) i)
  let f (x : X) : Y := ⟨sample x,hAp x⟩
  have hf : Measurable f := by
    refine (measurable_pi_lambda _ fun n => ?_).subtype_mk
    have hShift : Measurable (fun p : Quadrant 2 × MixedArray A => forward p.1 p.2) :=
      measurable_from_prod_countable_right measurable_quadrantForward
    exact hShift.comp ((hpos n).prodMk (measurable_subtype_coe.comp measurable_subtype_coe))
  have hNext : Measurable (@seqNext (MixedArray A)) := by
    have hSeq : Measurable (fun z : Y => fun n : ℕ => z.val (n+1)) :=
      measurable_pi_lambda _ fun n => (measurable_pi_apply (n+1)).comp measurable_subtype_coe
    exact hSeq.subtype_mk
  have hInj (z : Y) : Injective (fun n : ℕ => seqNext^[n] z) := by
    intro a b h
    by_contra he
    obtain ⟨n,hn⟩ := z.property a b he
    exact hn ((seqNext_iterate z a n).symm.trans
      ((congrFun (congrArg Subtype.val h) n).trans (seqNext_iterate z b n)))
  obtain ⟨k,hk,hSync⟩ := exists_aperiodicIterationSynchronization (@seqNext (MixedArray A)) hNext hInj
  refine ⟨fun n x => pos (k n (f x)) x,fun n => ?_,?_⟩
  · have hm : Measurable (fun p : ℕ × X => pos p.1 p.2) := measurable_from_prod_countable_right hpos
    exact hm.comp (((hk n).comp hf).prodMk measurable_id)
  · intro x y h
    obtain ⟨a,b,hab⟩ := h
    obtain ⟨v,w,hvw⟩ := mixedRecordAt_commonFuture i (lift x) (lift y) hab
    have he : seqNext^[v] (f x) = seqNext^[w] (f y) := by
      apply Subtype.ext
      funext n
      rw [seqNext_iterate,seqNext_iterate]
      obtain ⟨t,ht,hu⟩ := hvw n
      change forward (mixedRecordAt i (lift x) (n+v)) x.val.val =
        forward (mixedRecordAt i (lift y) (n+w)) y.val.val
      rw [ht,hu,add_comm a t,add_comm b t,← quadrantForward_add,← quadrantForward_add,hab]
    obtain ⟨N,hN⟩ := hSync (f x) (f y) v w he
    refine ⟨N,fun n hn => ?_⟩
    have hEq := congrFun (congrArg Subtype.val (hN n hn).2) 0
    rw [seqNext_iterate,seqNext_iterate,zero_add,zero_add] at hEq
    exact hEq

def mixedWideFree {A : Type u} : Set (FreeArray 2 A) := {x | MixedWide x.val}

theorem measurableSet_mixedWideFree {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet (mixedWideFree (A := A)) :=
  measurableSet_mixedWide.preimage measurable_subtype_coe

theorem mixedWideFree_crops {A : Type u} [MeasurableSpace A] [StandardBorelSpace A] :
    SynchronizedCropsOn (mixedWideFree (A := A)) := by
  classical
  let W := mixedWideFree (A := A)
  have chooseSide (x : W) : ∃ i, x.val ∈ mixedWideSection i := by
    obtain ⟨i,hi⟩ := exists_mixedCofinalSide_of_free x.val.val x.val.property
    exact ⟨i,x.property,hi⟩
  have h₁ (x : W) (h : x.val ∉ mixedWideSection 0) : x.val ∈ mixedWideSection 1 := by
    obtain ⟨i,hi⟩ := chooseSide x
    rcases mixedCoord_cases 0 i with e|e
    · exact (h (e ▸ hi)).elim
    · have eh : i = 1 := e
      exact eh ▸ hi
  obtain ⟨c₀,hc₀,hs₀⟩ := mixedWideSection_crops (A := A) 0
  obtain ⟨c₁,hc₁,hs₁⟩ := mixedWideSection_crops (A := A) 1
  let C (n : ℕ) (x : W) :=
    if h : x.val ∈ mixedWideSection 0 then c₀ n ⟨x.val,h⟩ else c₁ n ⟨x.val,h₁ x h⟩
  refine ⟨C,fun n => ?_,?_⟩
  · let T : Set W := Subtype.val ⁻¹' mixedWideSection 0
    have hT : MeasurableSet T := (measurableSet_mixedWideSection 0).preimage measurable_subtype_coe
    have h₀C : Measurable (fun x : T => c₀ n ⟨x.val.val,x.property⟩) :=
      (hc₀ n).comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have h₁C : Measurable (fun x : (Tᶜ : Set W) => c₁ n ⟨x.val.val,h₁ x.val x.property⟩) :=
      (hc₁ n).comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite h₀C h₁C hT
  · intro x y he
    have equiv (i : Fin 2) : x.val ∈ mixedWideSection i ↔ y.val ∈ mixedWideSection i :=
      and_congr (mixedWide_invariant he) (mixedCofinalSide_invariant he x.property i)
    by_cases hx : x.val ∈ mixedWideSection 0
    · have hy := (equiv 0).mp hx
      obtain ⟨N,hN⟩ := hs₀ ⟨x.val,hx⟩ ⟨y.val,hy⟩ he
      exact ⟨N,fun n hn => by simpa only [C,dif_pos hx,dif_pos hy] using hN n hn⟩
    · have hy := mt (equiv 0).mpr hx
      obtain ⟨N,hN⟩ := hs₁ ⟨x.val,h₁ x hx⟩ ⟨y.val,h₁ y hy⟩ he
      exact ⟨N,fun n hn => by simpa only [C,dif_neg hx,dif_neg hy] using hN n hn⟩

end HypersmoothCounterexamples.Comparisons
