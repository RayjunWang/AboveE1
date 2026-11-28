import Definitions.Def_QuadrantResidual20261127
import HypersmoothProof.Foundations

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem forward_add_eq {I A : Type*} [AddSemigroup I] (a b : I) (x : I → A) :
    forward a (forward b x) = forward (a + b) x := by
  funext v
  exact congrArg x (add_assoc v a b)

theorem commonFuture_refl {I A : Type*} [AddZeroClass I] (x : I → A) :
    CommonFuture x x :=
  ⟨0, 0, rfl⟩

theorem commonFuture_symm {I A : Type*} [Add I] {x y : I → A}
    (h : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

theorem commonFuture_trans {I A : Type*} [AddCommSemigroup I] {x y z : I → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  calc
    forward (c + a) x = forward c (forward a x) := (forward_add_eq c a x).symm
    _ = forward c (forward b y) := congrArg (forward c) hab
    _ = forward b (forward c y) := by rw [forward_add_eq, forward_add_eq, add_comm c b]
    _ = forward b (forward d z) := congrArg (forward b) hcd
    _ = forward (b + d) z := forward_add_eq b d z

theorem commonFuture_of_forward {I A : Type*} [AddMonoid I] (a : I) (x : I → A) :
    CommonFuture x (forward a x) := by
  refine ⟨a, 0, ?_⟩
  funext i
  simp [forward]

theorem commonFuture_pad {I A : Type*} [AddCommSemigroup I] {a b : I} {x y : I → A}
    (h : forward a x = forward b y) (v : I) :
    forward (a + v) x = forward (b + v) y := by
  rw [add_comm a v, add_comm b v, ← forward_add_eq, ← forward_add_eq, h]

theorem forward_continuous {I A : Type*} [Add I] [TopologicalSpace A] (a : I) :
    Continuous (forward (A := A) a) :=
  continuous_pi fun v => continuous_apply (v + a)

theorem forward_measurable {I A : Type*} [Add I] [MeasurableSpace A] (a : I) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem commonFuture_measurableSet {I A : Type*} [Add I] [Countable I]
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (I → A) × (I → A) | CommonFuture p.1 p.2} := by
  classical
  let sets (a b : I) : Set ((I → A) × (I → A)) :=
    ⋂ v : I, {p | p.1 (v + a) = p.2 (v + b)}
  have key : {p : (I → A) × (I → A) | CommonFuture p.1 p.2} = ⋃ a, ⋃ b, sets a b := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, sets, Set.mem_iInter]
    exact ⟨fun ⟨a, b, hab⟩ => ⟨a, b, congrFun hab⟩, fun ⟨a, b, hab⟩ => ⟨a, b, funext hab⟩⟩
  rw [key]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iInter fun v =>
      measurableSet_eq_fun ((measurable_pi_apply (v + a)).comp measurable_fst)
        ((measurable_pi_apply (v + b)).comp measurable_snd)

theorem shiftRel_letterMap_iff {d : ℕ} {A B : Type*} {code : A → B}
    (hinj : Function.Injective code) (x y : Quadrant d → A) :
    ShiftRel d B (code ∘ x) (code ∘ y) ↔ ShiftRel d A x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => hinj (congrFun h v)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => congrArg code (congrFun h v)⟩

theorem shiftRel_letterMap_reduces {d : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {code : A → B} (hinj : Function.Injective code) (hm : Measurable code) :
    BorelReducible (ShiftRel d A) (ShiftRel d B) :=
  ⟨fun x => code ∘ x, measurable_pi_lambda _ fun _ => hm.comp (measurable_pi_apply _),
    fun x y => (shiftRel_letterMap_iff hinj x y).symm⟩

theorem borelReducible_product_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {E : X → X → Prop} {F : Y → Y → Prop} (G : Z → Z → Prop)
    (h : BorelReducible E F) : BorelReducible (ProdRel E G) (ProdRel F G) := by
  obtain ⟨f, hmf, hred⟩ := h
  exact ⟨fun p => (f p.1, p.2), (hmf.comp measurable_fst).prodMk measurable_snd,
    fun x y => and_congr (hred x.1 y.1) Iff.rfl⟩

theorem borelReducible_to_product_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) (y : Y) (hy : F y y) :
    BorelReducible E (ProdRel E F) := by
  refine ⟨fun x => (x, y), measurable_id.prodMk measurable_const, ?_⟩
  intro a b
  exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩

theorem borelReducible_from_subtype {X : Type*} [MeasurableSpace X] (P : Set X)
    (E : X → X → Prop) :
    BorelReducible (fun x y : P => E x.val y.val) E :=
  ⟨Subtype.val, measurable_subtype_coe, fun _ _ => Iff.rfl⟩

theorem borelReducible_sum_map {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {E : X → X → Prop} {F : Y → Y → Prop} {E' : X' → X' → Prop} {F' : Y' → Y' → Prop}
    (hE : BorelReducible E E') (hF : BorelReducible F F') :
    BorelReducible (SumRel E F) (SumRel E' F') := by
  obtain ⟨f, hf, hrf⟩ := hE
  obtain ⟨g, hg, hrg⟩ := hF
  refine ⟨Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g),
    (measurable_inl.comp hf).sumElim (measurable_inr.comp hg), ?_⟩
  intro a b
  cases a <;> cases b
  · exact hrf _ _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact hrg _ _

theorem shiftRel_nat_to_cantor (d : ℕ) : BorelReducible (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  let code (n : ℕ) : Cantor := fun k => decide (k = n)
  have hInj : Function.Injective code := by
    intro n m h
    have h' := congrFun h n
    simp [code] at h'
    exact h'
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem shiftRel_bool_to_nat (d : ℕ) : BorelReducible (ShiftRel d Bool) (ShiftRel d ℕ) := by
  let code : Bool → ℕ := fun x => if x then 1 else 0
  have hInj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code]
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem strongResidual_disagreements_of_disagreements
    {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasStrongResidualDisagreements x) : HasResidualDisagreements x := by
  intro normal hn h hh _
  exact hx normal hn h hh

end HypersmoothCounterexamples.Comparisons

