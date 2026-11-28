import Definitions.Def_QuadrantBenchmarks20261127
import HypersmoothProof.Foundations

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem bench_actionRel_equivalence {d : ℕ} {X : Type*}
    [AddAction (Quadrant d) X] : Equivalence (ActionRel (d := d) (X := X)) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, e, h'⟩
    refine ⟨c + a, b + e, ?_⟩
    rw [add_vadd, h, ← add_vadd, add_comm c b, add_vadd, h', ← add_vadd]

theorem bench_actionRel_translate {d : ℕ} {X : Type*} [AddAction (Quadrant d) X]
    (a : Quadrant d) (x : X) : ActionRel (d := d) x (a +ᵥ x) :=
  ⟨a, 0, (zero_vadd (Quadrant d) (a +ᵥ x)).symm⟩

theorem bench_actionRel_cantor {d : ℕ} {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X)) (ShiftRel d Cantor) := by
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  refine ⟨fun x a => code (a +ᵥ x), measurable_pi_lambda _ (fun a => hcode.comp (hT a)), ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, funext (fun v => ?_)⟩
    change code ((v + a) +ᵥ x) = code ((v + b) +ᵥ y)
    rw [add_vadd, add_vadd, h]
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, hinj ?_⟩
    simpa [forward] using congrFun h (0 : Quadrant d)

theorem bench_eventualEq_equivalence {A : Type*} : Equivalence (@EventualEq A) := by
  refine ⟨fun x => ⟨0, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro x y ⟨n, hn⟩
    exact ⟨n, fun k hk => (hn k hk).symm⟩
  · rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun k hk =>
      (hn k ((le_max_left n m).trans hk)).trans (hm k ((le_max_right n m).trans hk))⟩

theorem bench_measurableSet_eventualEq {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} := by
  classical
  have heq : {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} =
      ⋃ n : ℕ, ⋂ k : ℕ, ⋂ _ : n ≤ k, {p : (ℕ → A) × (ℕ → A) | p.1 k = p.2 k} := by
    ext p
    simp [EventualEq]
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)

theorem bench_hypersmooth_iff_borelReducible_E1 {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} : Hypersmooth E ↔ BorelReducible E E1 := by
  constructor
  · rintro ⟨F, hF, hMono, hUnion⟩
    choose q hq hClass using hF
    refine ⟨fun x n => q n x, measurable_pi_lambda _ hq, fun x y => ?_⟩
    change E x y ↔ EventualEq (fun n => q n x) (fun n => q n y)
    rw [hUnion]
    constructor
    · rintro ⟨n, hn⟩
      have hm : Monotone (fun k => F k x y) :=
        monotone_nat_of_le_succ (fun k => hMono k x y)
      exact ⟨n, fun k hk => (hClass k x y).mp (hm hk hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (hClass n x y).mpr (hn n le_rfl)⟩
  · intro h
    apply hypersmooth_of_borelReducible h
    obtain ⟨code, hcode, hinj⟩ :=
      MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ → Cantor)
    refine ⟨fun n x y => ∀ k, n ≤ k → x k = y k, ?_, ?_, fun _ _ => Iff.rfl⟩
    · intro n
      refine ⟨fun x => code (fun k => x (n + k)), ?_, ?_⟩
      · exact hcode.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k)))
      · intro x y
        constructor
        · intro hxy
          exact congrArg code (funext (fun k => hxy _ (Nat.le_add_right _ _)))
        · intro hxy k hk
          simpa [Nat.add_sub_of_le hk] using congrFun (hinj hxy) (k - n)
    · intro n x y h k hk
      exact h k ((Nat.le_succ n).trans hk)

end HypersmoothCounterexamples.Comparisons
