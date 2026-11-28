import ComparisonProof.FiniteClock

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def FiniteFreeCantorRel (d : ℕ) (x y : FiniteFreeCantor d) : Prop :=
  CommonFuture x.val y.val

/-- The finite-limit clock stores the parameter sequence beyond a
common index that tends uniformly to infinity in deep orthants. -/
theorem finiteFreeProduct_to_cantor {d : ℕ} (axis : Fin d) :
    BorelReducible (ProdRel (FiniteFreeCantorRel d) E1) (ShiftRel d Cantor) := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      ((Quadrant d → Cantor) × ℕ × (ℕ → Cantor))
  let X := FiniteFreeCantor d × (ℕ → Cantor)
  let clock (p : X) (u : Quadrant d) :=
    finiteTailClock axis (finiteFreeForward u p.1)
  let tuple (p : X) (u : Quadrant d) :=
    (forward u p.1.val, clock p u, fun j => p.2 (clock p u + j))
  let name (p : X) (u : Quadrant d) := code (tuple p u)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro u
    have hclock : Measurable fun p : X => clock p u :=
      (finiteTailClock_measurable axis).comp ((finiteFreeForward_measurable u).comp measurable_fst)
    have hcrop : Measurable fun p : X => forward u p.1.val :=
      (forward_measurable u).comp (measurable_subtype_coe.comp measurable_fst)
    have hseq : Measurable fun p : X => fun j => p.2 (clock p u + j) := by
      apply measurable_pi_lambda
      intro j
      exact measurable_countable_eval measurable_snd
        ((measurable_of_countable (fun n : ℕ => n + j)).comp hclock)
    exact hc.comp (hcrop.prodMk (hclock.prodMk hseq))
  refine ⟨name, hmeas, ?_⟩
  intro x y
  constructor
  · rintro ⟨⟨a, b, hab⟩, ⟨k, hk⟩⟩
    obtain ⟨m, hm⟩ := finiteTailClock_uniform_growth axis x.1 k
    let pad : Quadrant d := fun _ => m
    have he := commonFuture_pad hab pad
    refine ⟨a + pad, b + pad, ?_⟩
    funext w
    let u := w + (a + pad)
    let v := w + (b + pad)
    have states : forward u x.1.val = forward v y.1.val := by
      simpa only [u, v, forward_add_eq] using congrArg (forward w) he
    have sameClock : clock x u = clock y v :=
      congrArg (finiteTailClock axis) (Subtype.ext states)
    have deep : ∀ j, m ≤ u j := by
      intro j
      change m ≤ w j + (a j + m)
      omega
    have bound : k ≤ clock x u := hm u deep
    have sameTail : (fun j => x.2 (clock x u + j)) = fun j => y.2 (clock y v + j) := by
      funext j
      rw [← sameClock]
      exact hk _ (bound.trans (Nat.le_add_right _ _))
    change code (tuple x u) = code (tuple y v)
    exact congrArg code (Prod.ext states (Prod.ext sameClock sameTail))
  · rintro ⟨a, b, hab⟩
    have he := congrFun hab 0
    have htuple : tuple x a = tuple y b := hinj (by simpa [forward, name] using he)
    have hstates := congrArg Prod.fst htuple
    have hclock := congrArg (fun p => p.2.1) htuple
    have hsuffix := congrArg (fun p => p.2.2) htuple
    refine ⟨⟨a, b, hstates⟩, clock x a, ?_⟩
    intro t ht
    have eq := congrFun hsuffix (t - clock x a)
    change x.2 (clock x a + (t - clock x a)) =
      y.2 (clock y b + (t - clock x a)) at eq
    change clock x a = clock y b at hclock
    rwa [← hclock, Nat.add_sub_of_le ht] at eq

end HypersmoothCounterexamples.Comparisons

