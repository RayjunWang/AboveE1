import ComparisonProof.PolygonProjection

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A marker track on the quotient lattice and a real-valued clock observation. -/
def polygonCode {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) (code : (Quadrant r → Cantor) → Cantor)
    (x : Quadrant r → Cantor) (u : Quadrant (r + 2)) : Bool × Bool :=
  (marker (C.project u), code (forward (C.time u) x) (read (C.project u)))

theorem polygonCode_continuous {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Continuous code) : Continuous (polygonCode C read marker code) := by
  apply continuous_pi
  intro u
  exact continuous_const.prodMk ((continuous_apply _).comp (hc.comp (forward_continuous _)))

theorem polygonCode_injective {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Function.Injective code)
    (hr : ∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j) :
    Function.Injective (polygonCode C read marker code) := by
  intro x y h
  apply hc
  funext j
  let a := axisSite C.axis 1
  obtain ⟨n, _, hj⟩ := hr 0 (C.project a) (C.infiniteRay a C.axis_escape) j 0
  have he := congrArg Prod.snd (congrFun h (n • a))
  have step : read (C.project (n • a)) = j := by simpa only [C.project_nsmul, zero_add] using hj
  change code (forward (C.time (n • a)) x) (read (C.project (n • a))) =
    code (forward (C.time (n • a)) y) (read (C.project (n • a))) at he
  rw [step, C.axis_zero] at he
  simpa only [forward, add_zero] using he

theorem rayDepth {d : ℕ} {p : Quadrant d} (hp : ∀ i, 0 < p i)
    {k n : ℕ} (hk : k ≤ n) (a : Quadrant d) (i : Fin d) : k ≤ (a + n • p) i := by
  change k ≤ a i + n * p i
  exact hk.trans ((Nat.le_mul_of_pos_right _ (hp i)).trans (Nat.le_add_left _ _))

theorem polygonCode_commonFuture {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Function.Injective code)
    (hr : ∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j)
    (hm : ∀ g q, InfiniteRay q → ∀ t, t ≠ 0 → ∀ lower : ℕ,
      ∃ n ≥ lower, marker (g + n • q) ≠ marker (g + n • q + t))
    (x y : Quadrant r → Cantor) :
    CommonFuture x y ↔ CommonFuture (polygonCode C read marker code x) (polygonCode C read marker code y) := by
  constructor
  · rintro ⟨a, b, eq⟩
    let v := natLattice a - natLattice b
    let A := positivePart (C.embed v)
    let B := positivePart (-C.embed v)
    have diff : natLattice A - natLattice B = C.embed v := positivePart_sub_negativePart _
    obtain ⟨m, hma, hmb⟩ : ∃ m : ℕ, (∀ i, a i ≤ m) ∧ (∀ i, b i ≤ m) := by
      let ma := Finset.univ.sup a
      let mb := Finset.univ.sup b
      exact ⟨max ma mb, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _),
        fun i => (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)⟩
    obtain ⟨n, hn⟩ := C.grows m
    let p : Quadrant (r + 2) := fun _ => n
    refine ⟨A + p, B + p, funext fun u => ?_⟩
    let s := u + (A + p)
    let t := u + (B + p)
    have hd : natLattice s - natLattice t = C.embed v := by
      dsimp [s, t]
      simp only [natLattice_add]
      rw [← diff]
      abel
    have pr : C.project s = C.project t := (C.project_eq_iff _ _).mpr ⟨v, hd.symm⟩
    have htime := C.translate s t v hd
    have hs (i : Fin r) : a i ≤ C.time s i := (hma i).trans (hn s (fun j => by
      change n ≤ u j + (A j + n)
      omega) i)
    have ht (i : Fin r) : b i ≤ C.time t i := (hmb i).trans (hn t (fun j => by
      change n ≤ u j + (B j + n)
      omega) i)
    let extra : Quadrant r := fun i => C.time s i - a i
    have ra : extra + a = C.time s := funext fun i => Nat.sub_add_cancel (hs i)
    have rb : extra + b = C.time t := by
      funext i
      have h := congrFun htime i
      change (C.time s i : ℤ) - (C.time t i : ℤ) = (a i : ℤ) - (b i : ℤ) at h
      change C.time s i - a i + b i = C.time t i
      have := hs i
      omega
    have labels : forward (C.time s) x = forward (C.time t) y := by
      rw [← ra, ← rb, ← forward_add_eq, ← forward_add_eq, eq]
    change polygonCode C read marker code x s = polygonCode C read marker code y t
    rw [polygonCode, polygonCode, pr, labels]
  · rintro ⟨a, b, eq⟩
    let p := axisSite C.axis 1
    have ray := C.infiniteRay p C.axis_escape
    have pr : C.project a = C.project b := by
      by_contra ne
      let t := C.project b - C.project a
      have hne : t ≠ 0 := sub_ne_zero.mpr fun he => ne he.symm
      obtain ⟨n, _, hn⟩ := hm (C.project a) (C.project p) ray t hne 0
      apply hn
      have h := congrArg Prod.fst (congrFun eq (n • p))
      change marker (C.project (n • p + a)) = marker (C.project (n • p + b)) at h
      rw [C.project_add, C.project_add, C.project_nsmul] at h
      calc
        _ = marker (n • C.project p + C.project a) := by rw [add_comm]
        _ = marker (n • C.project p + C.project b) := h
        _ = _ := congrArg marker (by dsimp [t]; abel)
    obtain ⟨sa, na, ha⟩ := C.axis_stable a
    obtain ⟨sb, nb, hb⟩ := C.axis_stable b
    refine ⟨sa, sb, hc ?_⟩
    funext j
    obtain ⟨n, hn, hj⟩ := hr (C.project a) (C.project p) ray j (max na nb)
    have h := congrArg Prod.snd (congrFun eq (n • p))
    change code (forward (C.time (n • p + a)) x) (read (C.project (n • p + a))) =
      code (forward (C.time (n • p + b)) y) (read (C.project (n • p + b))) at h
    rw [add_comm (n • p) a, add_comm (n • p) b, ha n ((le_max_left _ _).trans hn),
      hb n ((le_max_right _ _).trans hn), C.project_add, C.project_add, C.project_nsmul, ← pr, hj] at h
    exact h

end HypersmoothCounterexamples.Comparisons
