import ComparisonProof.BenchFoundations

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- Only shifts lying in the image of the given subaction are used. -/
def SubactionFuture {d : ℕ} {M X : Type*} [AddMonoid M] [AddAction (Quadrant d) X]
    (e : M →+ Quadrant d) (x y : X) : Prop :=
  ∃ u v : M, e u +ᵥ x = e v +ᵥ y

/-- Code the subaction classes of named translates using a section of the
quotient. Cofinal kernel shifts allow the two witnesses to be padded. -/
theorem bench_quotient_jump_bounds {d : ℕ} {M G X : Type*}
    [AddMonoid M] [AddCommGroup G] [Countable G]
    [MeasurableSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (e : M →+ Quadrant d) (proj : Quadrant d →+ G) (sectionMap : G → Quadrant d)
    (hSection : Function.RightInverse sectionMap proj)
    (hAlign : ∀ a b : Quadrant d, proj a = proj b →
      ∃ u v : M, a + e u = b + e v)
    (hDeep : ∀ a : Quadrant d, ∃ u : M, a ≤ e u)
    (hSmall : BorelReducible (SubactionFuture (X := X) e) E1) :
    BorelReducible (ActionRel (d := d) (X := X)) (BernoulliJump (G := G) E1) ∧
      BorelReducible (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) := by
  obtain ⟨name, hName, hClass⟩ := hSmall
  let q (x : X) (g : G) := name (sectionMap g +ᵥ x)
  have hMeas (g : G) : Measurable (fun x => q x g) := hName.comp (hT (sectionMap g))
  have align {x y : X} {a b : Quadrant d} (hab : a +ᵥ x = b +ᵥ y) (g : G) :
      E1 (q x (g + (proj a - proj b))) (q y g) := by
    let A := sectionMap (g + (proj a - proj b))
    let B := sectionMap g
    have hAB : proj (A + b) = proj (B + a) := by
      rw [map_add, map_add]
      change proj (sectionMap (g + (proj a - proj b))) + proj b =
        proj (sectionMap g) + proj a
      rw [hSection, hSection]
      abel
    obtain ⟨m, n, hmn⟩ := hAlign (A + b) (B + a) hAB
    obtain ⟨v, hv⟩ := hDeep (fun i => max (a i) (b i))
    have hAv : a ≤ A + e m + e v := fun i =>
      ((le_max_left _ _).trans (hv i)).trans (by simp)
    have hBv : b ≤ B + e n + e v := fun i =>
      ((le_max_right _ _).trans (hv i)).trans (by simp)
    let c : Quadrant d := A + e m + e v - a
    have haEq : A + e m + e v = c + a := by
      ext i
      change (A i + e m i) + e v i = (A i + e m i + e v i - a i) + a i
      exact (Nat.sub_add_cancel (hAv i)).symm
    have hbEq : B + e n + e v = c + b := by
      ext i
      have hw := congrFun hmn i
      have ha := congrFun haEq i
      simp only [Pi.add_apply] at hw ha ⊢
      omega
    apply (hClass _ _).mp
    refine ⟨m + v, n + v, ?_⟩
    change e (m + v) +ᵥ (A +ᵥ x) = e (n + v) +ᵥ (B +ᵥ y)
    rw [← add_vadd, ← add_vadd, map_add, map_add]
    have hL : e m + e v + A = c + a := by
      rw [← haEq]
      ac_rfl
    have hR : e n + e v + B = c + b := by
      rw [← hbEq]
      ac_rfl
    rw [hL, hR, add_vadd, add_vadd, hab]
  have reflect (x y : X) (g h : G) (he : E1 (q x g) (q y h)) :
      ActionRel (d := d) x y := by
    obtain ⟨a, b, hab⟩ := (hClass _ _).mpr he
    exact ⟨e a + sectionMap g, e b + sectionMap h, by
      simpa only [add_vadd] using hab⟩
  constructor
  · refine ⟨q, measurable_pi_lambda _ hMeas, fun x y => ?_⟩
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨proj a - proj b, align hab⟩
    · rintro ⟨c, h⟩
      exact reflect x y (0 + c) 0 (h 0)
  · obtain ⟨enumeration, hEnumeration⟩ := exists_surjective_nat G
    refine ⟨fun x i => q x (enumeration i),
      measurable_pi_lambda _ (fun i => hMeas (enumeration i)), fun x y => ?_⟩
    constructor
    · rintro ⟨a, b, hab⟩
      let c := proj a - proj b
      constructor
      · intro i
        obtain ⟨j, hj⟩ := hEnumeration (enumeration i - c)
        exact ⟨j, by simpa [hj, c] using align hab (enumeration i - c)⟩
      · intro j
        obtain ⟨i, hi⟩ := hEnumeration (enumeration j + c)
        exact ⟨i, by simpa [hi, c] using align hab (enumeration j)⟩
    · intro h
      obtain ⟨j, hj⟩ := h.1 0
      exact reflect x y (enumeration 0) (enumeration j) hj

end HypersmoothCounterexamples.Comparisons
