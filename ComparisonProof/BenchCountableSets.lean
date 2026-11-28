import ComparisonProof.BenchRowFusion
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing

set_option autoImplicit false

open Set Function Topology TopologicalSpace

namespace HypersmoothCounterexamples.Comparisons

private abbrev Perm := Equiv.Perm ℕ
private abbrev BenchCountableSetsRows := ℕ → Cantor

private theorem continuous_lookup {A : Type*} [TopologicalSpace A] :
    Continuous (fun p : (ℕ → A) × ℕ => p.1 p.2) := by
  apply continuous_def.mpr
  intro U hU
  have heq : (fun p : (ℕ → A) × ℕ => p.1 p.2) ⁻¹' U =
      ⋃ n : ℕ, ((fun z : ℕ → A => z n) ⁻¹' U) ×ˢ ({n} : Set ℕ) := by
    ext x
    simp [Set.mem_prod, and_comm]
  rw [heq]
  exact isOpen_iUnion fun n => (hU.preimage (continuous_apply n)).prod (isOpen_discrete _)

private def permCode (p : Perm) : (ℕ → ℕ) × (ℕ → ℕ) := (p, p.symm)

local instance : TopologicalSpace Perm := TopologicalSpace.induced permCode inferInstance

private theorem permCode_inducing : IsInducing permCode := ⟨rfl⟩

private theorem permCode_inj : Injective permCode := by
  intro p q h
  ext n
  exact congrFun (congrArg Prod.fst h) n

private theorem permCode_closed : IsClosedEmbedding permCode := by
  refine ⟨⟨permCode_inducing, permCode_inj⟩, ?_⟩
  have heq : range permCode = ⋂ i : ℕ,
      {p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 (p.1 i) = i ∧ p.1 (p.2 i) = i} := by
    ext p
    simp only [mem_range, mem_iInter, mem_setOf_eq]
    constructor
    · rintro ⟨e, rfl⟩
      exact fun i => ⟨e.symm_apply_apply i, e.apply_symm_apply i⟩
    · intro hp
      exact ⟨⟨p.1, p.2, fun i => (hp i).1, fun i => (hp i).2⟩, Prod.ext rfl rfl⟩
  rw [heq]
  exact isClosed_iInter fun i => (isClosed_eq
    (continuous_lookup.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)))
    continuous_const).inter (isClosed_eq
    (continuous_lookup.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
    continuous_const)

local instance : SecondCountableTopology Perm := permCode_inducing.secondCountableTopology
local instance : IsCompletelyMetrizableSpace Perm := permCode_closed.IsCompletelyMetrizableSpace
local instance : PolishSpace Perm := ⟨⟩
local instance : MeasurableSpace Perm := borel Perm
local instance : BorelSpace Perm := ⟨rfl⟩

local instance : IsTopologicalGroup Perm where
  continuous_mul := permCode_inducing.continuous_iff.mpr (by
    have C : Continuous permCode := permCode_inducing.continuous
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i
    · exact continuous_lookup.comp (((continuous_fst.comp C).comp continuous_fst).prodMk
        ((continuous_apply i).comp ((continuous_fst.comp C).comp continuous_snd)))
    · exact continuous_lookup.comp (((continuous_snd.comp C).comp continuous_snd).prodMk
        ((continuous_apply i).comp ((continuous_snd.comp C).comp continuous_fst))))
  continuous_inv := permCode_inducing.continuous_iff.mpr
    ((continuous_snd.prodMk continuous_fst).comp permCode_inducing.continuous)

local instance : MulAction Perm BenchCountableSetsRows where
  smul p x := x ∘ p.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousSMul Perm BenchCountableSetsRows where
  continuous_smul := continuous_pi fun i =>
    continuous_lookup.comp (continuous_snd.prodMk ((continuous_apply i).comp
      (continuous_snd.comp (permCode_inducing.continuous.comp continuous_fst))))

private def repeatRows (x : BenchCountableSetsRows) (i : ℕ) : Cantor := x (Nat.unpair i).1

private theorem repeatRange (x : BenchCountableSetsRows) : range (repeatRows x) = range x := by
  ext r
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(Nat.unpair i).1, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.pair i 0, by simp [repeatRows, Nat.unpair_pair]⟩

private theorem repeat_infinite {x : BenchCountableSetsRows} {r : Cantor} (hr : r ∈ range (repeatRows x)) :
    {j : ℕ | repeatRows x j = r}.Infinite := by
  rw [repeatRange] at hr
  obtain ⟨i, hi⟩ := hr
  refine (infinite_range_of_injective (f := fun t => Nat.pair i t) (by
    intro a b h
    simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) h)).mono ?_
  rintro _ ⟨t,rfl⟩
  simpa [repeatRows, Nat.unpair_pair] using hi

noncomputable section

attribute [local instance] Classical.propDecidable

private def occ (x : BenchCountableSetsRows) (r : Cantor) (i : ℕ) : ℕ := Nat.count (fun j => x j = r) i

private theorem occ_measurable {X : Type*} [MeasurableSpace X] {x : X → BenchCountableSetsRows}
    {r : X → Cantor} (hx : Measurable x) (hr : Measurable r) (i : ℕ) :
    Measurable (fun s => occ (x s) (r s) i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [occ, Nat.count_succ] at *
    exact ih.add (Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply i).comp hx) hr)
      measurable_const measurable_const)

private def matchIndex (x y : BenchCountableSetsRows) (i : ℕ) : ℕ :=
  Nat.nth (fun j => x j = y i) (occ y (y i) i)

private theorem matchIndex_spec {x y : BenchCountableSetsRows} (hi : ∀ r ∈ range y, {j : ℕ | x j = r}.Infinite)
    (i : ℕ) : x (matchIndex x y i) = y i ∧ occ x (y i) (matchIndex x y i) = occ y (y i) i :=
  ⟨Nat.nth_mem_of_infinite (hi (y i) (mem_range_self i)) _,
    Nat.count_nth_of_infinite (hi (y i) (mem_range_self i)) _⟩

private theorem matchIndex_inverse {x y : BenchCountableSetsRows} (hi : ∀ r ∈ range y, {j : ℕ | x j = r}.Infinite)
    (i : ℕ) : matchIndex y x (matchIndex x y i) = i := by
  obtain ⟨heq, hcount⟩ := matchIndex_spec hi i
  change Nat.nth (fun j => y j = x (matchIndex x y i))
      (occ x (x (matchIndex x y i)) (matchIndex x y i)) = i
  rw [heq, hcount]
  exact Nat.nth_count (p := fun j => y j = y i) rfl

private theorem matchIndex_measurable {X : Type*} [MeasurableSpace X] {x y : X → BenchCountableSetsRows}
    (hx : Measurable x) (hy : Measurable y)
    (hinf : ∀ s, ∀ r ∈ range (y s), {j : ℕ | x s j = r}.Infinite) (i : ℕ) :
    Measurable (fun s => matchIndex (x s) (y s) i) := by
  let P (s : X) (j : ℕ) := x s j = y s i ∧ occ (x s) (y s i) j = occ (y s) (y s i) i
  have hP (s : X) : ∃ j, P s j := ⟨_, matchIndex_spec (hinf s) i⟩
  have hF : (fun s => Nat.find (hP s)) = fun s => matchIndex (x s) (y s) i := by
    funext s
    obtain ⟨h₁,h₂⟩ := Nat.find_spec (hP s)
    have heq : Nat.nth (fun j => x s j = y s i)
        (occ (x s) (y s i) (Nat.find (hP s))) = Nat.find (hP s) := Nat.nth_count h₁
    rw [h₂] at heq
    exact heq.symm
  rw [← hF]
  exact measurable_find hP fun j =>
    (measurableSet_eq_fun ((measurable_pi_apply j).comp hx)
      ((measurable_pi_apply i).comp hy)).inter
      (measurableSet_eq_fun (occ_measurable hx ((measurable_pi_apply i).comp hy) j)
        (occ_measurable hy ((measurable_pi_apply i).comp hy) i))

theorem bench_E1_not_borelReducible_equalCountableSets : ¬ BorelReducible E1 EqualCountableSets := by
  rintro ⟨f,hf, hred⟩
  let F := repeatRows ∘ f
  have hF : Measurable F := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (Nat.unpair i).1).comp hf
  let minor (n : ℕ) (x : BenchCountableSetsRows) := Function.update x n (fun _ => false)
  have hMinor (n : ℕ) : Measurable (minor n) :=
    (continuous_update n).measurable.comp (measurable_id.prodMk measurable_const)
  have hm (n : ℕ) (x : BenchCountableSetsRows) : EqualCountableSets (F (minor n x)) (F x) := by
    change range (repeatRows _) = range (repeatRows _)
    rw [repeatRange, repeatRange]
    apply (hred _ _).mp
    exact ⟨n+1, fun i hi => Function.update_of_ne (by omega) _ _⟩
  have hInf (n : ℕ) (x : BenchCountableSetsRows) (r : Cantor) (h : r ∈ range (F x)) :
      {j : ℕ | F (minor n x) j = r}.Infinite := repeat_infinite ((hm n x).symm ▸ h)
  have hInf' (n : ℕ) (x : BenchCountableSetsRows) (r : Cantor) (h : r ∈ range (F (minor n x))) :
      {j : ℕ | F x j = r}.Infinite := repeat_infinite ((hm n x) ▸ h)
  let w (n : ℕ) (x : BenchCountableSetsRows) : Perm :=
    ⟨matchIndex (F x) (F (minor n x)), matchIndex (F (minor n x)) (F x),
      matchIndex_inverse (hInf' n x), matchIndex_inverse (hInf n x)⟩
  have hW (n : ℕ) : Measurable (w n) := by
    apply (permCode_inducing.continuous.measurable.measurableEmbedding permCode_inj).measurable_comp_iff.mp
    exact (measurable_pi_lambda _ (fun i => matchIndex_measurable hF (hF.comp (hMinor n))
      (hInf' n) i)).prodMk (measurable_pi_lambda _ (fun i =>
        matchIndex_measurable (hF.comp (hMinor n)) hF (hInf n) i))
  apply bench_E1_not_orbit_of_rowWitnesses F hF w hW
  · exact fun n x => funext fun i => (matchIndex_spec (hInf n x) i).1
  · rintro x y ⟨p, hp⟩
    apply (hred x y).mpr
    change range (f x) = range (f y)
    rw [← repeatRange (f x), ← repeatRange (f y)]
    change range (F x) = range (F y)
    rw [← hp]
    change range (F x) = range (F x ∘ p.symm)
    exact (p.symm.surjective.range_comp (F x)).symm

end

end HypersmoothCounterexamples.Comparisons
