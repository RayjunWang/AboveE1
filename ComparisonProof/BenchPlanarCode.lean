import ComparisonProof.BenchPlanarBasics

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

/-- Appending an initial summand bit to a Cantor real. -/
def bench_tag (b : Bool) (r : Cantor) : Cantor
  | 0 => b
  | n + 1 => r n

theorem bench_tag_measurable (b : Bool) : Measurable (bench_tag b) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

theorem bench_tag_injective (b : Bool) : Injective (bench_tag b) :=
  fun _ _ h => funext fun i => congrFun h (i + 1)

theorem bench_tag_label {b c : Bool} {u v : Cantor} (h : bench_tag b u = bench_tag c v) :
    b = c :=
  congrFun h 0

theorem bench_sumShift_to_shift (d : ℕ) :
    BorelReducible (SumRel (ShiftRel d Cantor) (ShiftRel d Cantor)) (ShiftRel d Cantor) := by
  let g (b : Bool) (x : Quadrant d → Cantor) := bench_tag b ∘ x
  refine ⟨Sum.elim (g false) (g true), ?_, ?_⟩
  · exact (measurable_pi_lambda _ (fun i => (bench_tag_measurable false).comp
      (measurable_pi_apply i))).sumElim (measurable_pi_lambda _ (fun i =>
      (bench_tag_measurable true).comp (measurable_pi_apply i)))
  intro x y
  cases x <;> cases y
  · exact (shiftRel_letterMap_iff (bench_tag_injective false) _ _).symm
  · exact ⟨False.elim, fun ⟨_, _, h⟩ => Bool.false_ne_true (bench_tag_label (congrFun h 0))⟩
  · exact ⟨False.elim, fun ⟨_, _, h⟩ => Bool.false_ne_true (bench_tag_label (congrFun h 0)).symm⟩
  · exact (shiftRel_letterMap_iff (bench_tag_injective true) _ _).symm

theorem bench_sumRankOneJump_to_jump :
    BorelReducible (SumRel (BernoulliJump (G := ℤ) E1) (BernoulliJump (G := ℤ) E1))
      (BernoulliJump (G := ℤ) E1) := by
  let g (b : Bool) (x : ℤ → ℕ → Cantor) (i : ℤ) (n : ℕ) := bench_tag b (x i n)
  have hMeas (b : Bool) : Measurable (g b) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun n =>
      (bench_tag_measurable b).comp ((measurable_pi_apply n).comp (measurable_pi_apply i))))
  have hPres (x y : ℤ → ℕ → Cantor) (b : Bool) :
      BernoulliJump (G := ℤ) E1 x y ↔ BernoulliJump (G := ℤ) E1 (g b x) (g b y) := by
    constructor
    · rintro ⟨c, h⟩
      refine ⟨c, fun i => ?_⟩
      obtain ⟨n, hn⟩ := h i
      exact ⟨n, fun k hk => congrArg (bench_tag b) (hn k hk)⟩
    · rintro ⟨c, h⟩
      refine ⟨c, fun i => ?_⟩
      obtain ⟨n, hn⟩ := h i
      exact ⟨n, fun k hk => bench_tag_injective b (hn k hk)⟩
  have hLabel {x y : ℤ → ℕ → Cantor} {b c : Bool}
      (h : BernoulliJump (G := ℤ) E1 (g b x) (g c y)) : b = c := by
    obtain ⟨_, hi⟩ := h
    obtain ⟨n, hn⟩ := hi 0
    exact bench_tag_label (hn n le_rfl)
  refine ⟨Sum.elim (g false) (g true), (hMeas false).sumElim (hMeas true), ?_⟩
  intro x y
  cases x <;> cases y
  · exact hPres _ _ false
  · exact ⟨False.elim, fun h => Bool.false_ne_true (hLabel h)⟩
  · exact ⟨False.elim, fun h => Bool.false_ne_true (hLabel h).symm⟩
  · exact hPres _ _ true

theorem bench_E1_square_to_E1 : BorelReducible (ProdRel E1 E1) E1 := by
  obtain ⟨code, hm, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Cantor × Cantor)
  let f (x : (ℕ → Cantor) × (ℕ → Cantor)) (n : ℕ) := code (x.1 n, x.2 n)
  refine ⟨f, measurable_pi_lambda _ (fun n => hm.comp
    (((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd))), ?_⟩
  intro x y
  constructor
  · rintro ⟨⟨k,hk⟩, ⟨l,hl⟩⟩
    exact ⟨max k l, fun n hn => congrArg code (Prod.ext
      (hk n ((le_max_left _ _).trans hn)) (hl n ((le_max_right _ _).trans hn)))⟩
  · rintro ⟨k,hk⟩
    exact ⟨⟨k, fun n hn => congrArg Prod.fst (hinj (hk n hn))⟩,
      ⟨k, fun n hn => congrArg Prod.snd (hinj (hk n hn))⟩⟩

theorem bench_E1_to_planarShift : BorelReducible E1 (ShiftRel 2 Cantor) := by
  obtain ⟨code, hm, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let g (x : ℕ → Cantor) (u : Quadrant 2) := code (u 0, x (u 0))
  refine ⟨g, measurable_pi_lambda _ (fun u => hm.comp
    (measurable_const.prodMk (measurable_pi_apply (u 0)))), ?_⟩
  intro x y
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun _ => n, fun _ => n, funext (fun u => ?_)⟩
    exact congrArg code (Prod.ext rfl (hn (u 0 + n) (Nat.le_add_left _ _)))
  · rintro ⟨a, b, hab⟩
    have hc (i : Quadrant 2) : ((i 0 + a 0), x (i 0 + a 0)) =
        ((i 0 + b 0), y (i 0 + b 0)) := hinj (congrFun hab i)
    have ha : a 0 = b 0 := by simpa using congrArg Prod.fst (hc 0)
    refine ⟨a 0, fun k hk => ?_⟩
    have hd := congrArg Prod.snd (hc (fun _ => k - a 0))
    simpa only [← ha, Nat.sub_add_cancel hk] using hd

end HypersmoothCounterexamples.Comparisons
