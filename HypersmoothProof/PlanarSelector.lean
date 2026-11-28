import HypersmoothProof.PlanarProper
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace HypersmoothCounterexamples

variable {C : Set Increasing}

/-- A prefix is viable when it extends to a member of the same classifier fiber. -/
def PrefixViable (q : C → ℕ → Bool) {n : ℕ} (p : Fin n → ℕ) (x : C) : Prop :=
  ∃ y : C, q y = q x ∧ ∀ i : Fin n, y.val.val i = p i

theorem measurableSet_prefixViable (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val) {n : ℕ} (p : Fin n → ℕ) :
    MeasurableSet {x : C | PrefixViable q p x} := by
  let P : Set (C × C) := {z | q z.2 = q z.1 ∧ ∀ i : Fin n, z.2.val.val i = p i}
  have hP : IsClosed P := by
    let hp (i : Fin n) : (C × C) → ℕ := fun z => z.2.val.val i
    have hc (i : Fin n) : Continuous (hp i) := (continuous_apply (i : ℕ)).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have heq : P = {z : C × C | q z.2 = q z.1} ∩ ⋂ i : Fin n, {z | hp i z = p i} := by
      ext z
      simp [P,hp]
    rw [heq]
    exact (isClosed_eq (hq.comp continuous_snd) (hq.comp continuous_fst)).inter
      (isClosed_iInter fun i => isClosed_eq (hc i) continuous_const)
  let D (a b : ℕ×ℕ) : Set C :=
    {x | ∃ y : C, (x,y) ∈ P ∧ increasingShift a x.val = increasingShift b y.val}
  have hD (a b : ℕ×ℕ) : IsClosed (D a b) := isClosed_shiftChart_projection hC a b hP
  have heq : {x : C | PrefixViable q p x} = ⋃ a : ℕ×ℕ, ⋃ b : ℕ×ℕ, D a b := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨y,hy,hpref⟩
      obtain ⟨a,b,hab⟩ := hsub x y hy.symm
      exact ⟨a,b,y,⟨hy,hpref⟩,(increasingShift_eq_iff a b x.val y.val).mpr hab⟩
    · rintro ⟨a,b,y,⟨hy,hpref⟩,_⟩
      exact ⟨y,hy,hpref⟩
  rw [heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => (hD a b).measurableSet

theorem prefixViable_extend {q : C → ℕ → Bool} {x : C} {n : ℕ} {p : Fin n → ℕ}
    (hp : PrefixViable q p x) : ∃ d : ℕ, PrefixViable q (Fin.snoc p d) x := by
  obtain ⟨y,hy,hpref⟩ := hp
  refine ⟨y.val.val n,y,hy,fun i => ?_⟩
  refine Fin.lastCases (motive := fun i =>
    y.val.val ↑i = (Fin.snoc p (y.val.val n) : Fin (n+1) → ℕ) i) ?_ ?_ i
  · simp
  · intro j
    simpa using hpref j

def viableNext {q : C → ℕ → Bool} {x : C} {n : ℕ} {p : Fin n → ℕ}
    (hp : PrefixViable q p x) : ℕ := by
  classical
  exact Nat.find (prefixViable_extend hp)

/-- Beginning with the empty viable prefix, keep the least viable next digit. -/
def canonicalPrefixes (q : C → ℕ → Bool) (x : C) :
    (n : ℕ) → {p : Fin n → ℕ // PrefixViable q p x}
  | 0 => ⟨fun _ => 0, x, rfl, fun i => Fin.elim0 i⟩
  | n+1 => by
    classical
    let p := canonicalPrefixes q x n
    refine ⟨Fin.snoc p.val (viableNext p.property), ?_⟩
    exact Nat.find_spec (prefixViable_extend p.property)

theorem canonicalPrefixes_succ (q : C → ℕ → Bool) (x : C) (n : ℕ) :
    (canonicalPrefixes q x (n+1)).val =
      Fin.snoc (canonicalPrefixes q x n).val
        (viableNext (canonicalPrefixes q x n).property) := by
  rfl

@[simp] theorem canonicalPrefixes_castSucc (q : C → ℕ → Bool) (x : C) (n : ℕ) (i : Fin n) :
    (canonicalPrefixes q x (n+1)).val i.castSucc = (canonicalPrefixes q x n).val i := by
  rw [canonicalPrefixes_succ, Fin.snoc_castSucc]

def canonicalSeq (q : C → ℕ → Bool) (x : C) (n : ℕ) : ℕ :=
  (canonicalPrefixes q x (n+1)).val (Fin.last n)

theorem canonicalPrefixes_eval (q : C → ℕ → Bool) (x : C) (n : ℕ) (i : Fin n) :
    (canonicalPrefixes q x n).val i = canonicalSeq q x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases (motive := fun i =>
      (canonicalPrefixes q x (n+1)).val i = canonicalSeq q x i) ?_ ?_ i
    · rfl
    · intro j
      rw [canonicalPrefixes_castSucc]
      exact ih j

theorem canonicalSeq_strictMono (q : C → ℕ → Bool) (x : C) : StrictMono (canonicalSeq q x) := by
  intro i j hij
  obtain ⟨y,_,hy⟩ := (canonicalPrefixes q x (j+1)).property
  have hi : y.val.val i = canonicalSeq q x i := (hy (⟨i, by omega⟩ : Fin (j+1))).trans
    (canonicalPrefixes_eval q x (j+1) ⟨i,by omega⟩)
  have hj : y.val.val j = canonicalSeq q x j :=
    (hy (Fin.last j)).trans (canonicalPrefixes_eval q x (j+1) (Fin.last j))
  rw [← hi,← hj]
  exact y.val.property hij

def canonicalEnumeration (q : C → ℕ → Bool) (x : C) : Increasing :=
  ⟨canonicalSeq q x, canonicalSeq_strictMono q x⟩

def prefixWitness (q : C → ℕ → Bool) (x : C) (n : ℕ) : C :=
  (canonicalPrefixes q x n).property.choose

theorem prefixWitness_q (q : C → ℕ → Bool) (x : C) (n : ℕ) :
    q (prefixWitness q x n) = q x := (canonicalPrefixes q x n).property.choose_spec.1

theorem prefixWitness_eval (q : C → ℕ → Bool) (x : C) (n : ℕ) (i : Fin n) :
    (prefixWitness q x n).val.val i = canonicalSeq q x i :=
  ((canonicalPrefixes q x n).property.choose_spec.2 i).trans (canonicalPrefixes_eval q x n i)

theorem tendsto_prefixWitness (q : C → ℕ → Bool) (x : C) :
    Tendsto (fun n => (prefixWitness q x n).val) atTop (𝓝 (canonicalEnumeration q x)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (prefixWitness_eval q x n ⟨i,hn⟩).symm

theorem canonicalEnumeration_mem (hC : IsClosed C) (q : C → ℕ → Bool) (x : C) :
    canonicalEnumeration q x ∈ C :=
  hC.mem_of_tendsto (tendsto_prefixWitness q x) (Eventually.of_forall fun n => (prefixWitness q x n).property)

def canonicalSelector (hC : IsClosed C) (q : C → ℕ → Bool) (x : C) : C :=
  ⟨canonicalEnumeration q x, canonicalEnumeration_mem hC q x⟩

theorem canonicalSelector_q (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q) (x : C) :
    q (canonicalSelector hC q x) = q x := by
  have hlim : Tendsto (prefixWitness q x) atTop (𝓝 (canonicalSelector hC q x)) :=
    tendsto_subtype_rng.mpr (tendsto_prefixWitness q x)
  exact (isClosed_eq hq continuous_const).mem_of_tendsto hlim
    (Eventually.of_forall fun n => prefixWitness_q q x n)

theorem canonicalPrefixes_eq (q : C → ℕ → Bool) {x y : C} (hxy : q x = q y) (n : ℕ) :
    (canonicalPrefixes q x n).val = (canonicalPrefixes q y n).val := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [canonicalPrefixes_succ, canonicalPrefixes_succ]
    have hfind : viableNext (canonicalPrefixes q x n).property =
        viableNext (canonicalPrefixes q y n).property := by
      unfold viableNext
      apply Nat.find_congr'
      intro m
      simp only [PrefixViable, hxy, ih]
    rw [hfind, ih]

theorem canonicalSelector_eq (hC : IsClosed C) (q : C → ℕ → Bool) {x y : C} (hxy : q x = q y) :
    canonicalSelector hC q x = canonicalSelector hC q y := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  exact congrFun (canonicalPrefixes_eq q hxy (n+1)) (Fin.last n)

theorem measurableSet_prefixViable_snoc (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val)
    {n : ℕ} {P : C → (Fin n → ℕ)} (hP : Measurable P) (d : ℕ) :
    MeasurableSet {x : C | PrefixViable q (Fin.snoc (P x) d) x} := by
  have heq : {x : C | PrefixViable q (Fin.snoc (P x) d) x} =
      ⋃ p : Fin n → ℕ, {x : C | P x = p} ∩ {x : C | PrefixViable q (Fin.snoc p d) x} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨P x,rfl,h⟩, by rintro ⟨p,hp,h⟩; simpa only [hp] using h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun p => (hP (measurableSet_singleton p)).inter
    (measurableSet_prefixViable hC hq hsub (Fin.snoc p d))

theorem measurable_canonicalPrefixes (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val) (n : ℕ) :
    Measurable (fun x : C => (canonicalPrefixes q x n).val) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let g (x : C) := viableNext (canonicalPrefixes q x n).property
    have hg : Measurable g := by
      apply measurable_to_countable'
      intro d
      have heq : g ⁻¹' {d} =
          {x : C | PrefixViable q (Fin.snoc (canonicalPrefixes q x n).val d) x} ∩
          ⋂ k : ℕ, ⋂ _ : k < d,
            {x : C | PrefixViable q (Fin.snoc (canonicalPrefixes q x n).val k) x}ᶜ := by
        ext x
        simp only [g,viableNext,mem_preimage,mem_singleton_iff,Nat.find_eq_iff,mem_inter_iff,
          mem_iInter,mem_compl_iff,mem_setOf_eq]
      rw [heq]
      exact (measurableSet_prefixViable_snoc hC hq hsub ih d).inter
        (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ : k < d =>
          (measurableSet_prefixViable_snoc hC hq hsub ih k).compl)
    apply measurable_pi_lambda
    intro i
    refine Fin.lastCases (motive := fun i => Measurable
      (fun x : C => (canonicalPrefixes q x (n+1)).val i)) ?_ ?_ i
    · simpa only [canonicalPrefixes_succ, Fin.snoc_last] using hg
    · intro j
      simpa only [canonicalPrefixes_castSucc] using (measurable_pi_apply j).comp ih

theorem measurable_canonicalSelector (hC : IsClosed C) {q : C → ℕ → Bool} (hq : Continuous q)
    (hsub : ∀ x y, q x = q y → IncreasingRelation x.val y.val) :
    Measurable (canonicalSelector hC q) := by
  apply Measurable.subtype_mk
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply (Fin.last i)).comp (measurable_canonicalPrefixes hC hq hsub (i+1))

end HypersmoothCounterexamples
