import ComparisonProof.BenchSchneiderCropDirection

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u v

theorem synchronizedCropsOn_of_invariant_cover {d : ℕ} {A : Type u} [MeasurableSpace A]
    {J : Type v} [Countable J] [Nonempty J] (S : J → Set (FreeArray d A))
    (hS : ∀ j, MeasurableSet (S j)) (hCover : ∀ x, ∃ j, x ∈ S j)
    (hInv : ∀ x y, FreeShiftRel d A x y → ∀ j, x ∈ S j ↔ y ∈ S j)
    (hCrop : ∀ j, SynchronizedCropsOn (S j)) :
    SynchronizedCropsOn (Set.univ : Set (FreeArray d A)) := by
  classical
  let X := FreeArray d A
  let T := (Set.univ : Set X)
  obtain ⟨j,hj⟩ := exists_surjective_nat J
  have occurs (x : T) : ∃ n, x.val ∈ S (j n) := by
    obtain ⟨i,hi⟩ := hCover x.val
    obtain ⟨n,rfl⟩ := hj i
    exact ⟨n,hi⟩
  let idx (x : T) := Nat.find (occurs x)
  choose C measC hC using fun n => hCrop (j n)
  let selected (n k : ℕ) (x : T) : Quadrant d :=
    if h : x.val ∈ S (j n) then C n k ⟨x.val,h⟩ else 0
  have selectedM (n k : ℕ) : Measurable (selected n k) := by
    let W : Set T := Subtype.val ⁻¹' (S (j n))
    let f (x : W) := C n k ⟨x.val.val,x.property⟩
    have hf : Measurable f :=
      (measC n k).comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hm : MeasurableSet W := (hS (j n)).preimage measurable_subtype_coe
    exact Measurable.dite hf measurable_const hm
  let crop (k : ℕ) (x : T) := selected (idx x) k x
  refine ⟨crop,fun k => Measurable.find (f := fun n => selected n k) (selectedM · k)
    (fun n => (hS (j n)).preimage measurable_subtype_coe) occurs,?_⟩
  intro x y he
  have hx : x.val ∈ S (j (idx x)) := Nat.find_spec (occurs x)
  have hy : y.val ∈ S (j (idx y)) := Nat.find_spec (occurs y)
  have same : idx x = idx y := le_antisymm
    (Nat.find_min' _ ((hInv _ _ he _).mpr hy))
    (Nat.find_min' _ ((hInv _ _ he _).mp hx))
  let n := idx x
  have hy' : y.val ∈ S (j n) := by rw [show n = idx y from same]; exact hy
  obtain ⟨N,hN⟩ := hC n ⟨x.val,hx⟩ ⟨y.val,hy'⟩ he
  refine ⟨N,fun k hk => ?_⟩
  change forward (selected (idx x) k x) x.val.val = forward (selected (idx y) k y) y.val.val
  rw [← same]
  change forward (selected n k x) x.val.val = forward (selected n k y) y.val.val
  rw [show selected n k x = C n k ⟨x.val,hx⟩ from dif_pos hx,
    show selected n k y = C n k ⟨y.val,hy'⟩ from dif_pos hy']
  exact hN k hk

theorem UnitDirectionCropDichotomy.symm {A : Type u} [MeasurableSpace A]
    {p q : Quadrant 2} (h : UnitDirectionCropDichotomy A p q) :
    UnitDirectionCropDichotomy A q p := by
  obtain ⟨W,hW,hInv,hC,k,c,hc,hProp⟩ := h
  exact ⟨W,hW,hInv,hC,k,c,hc,fun x y he => (hProp y x he.symm).symm⟩

private theorem two_coords_ext {a b : Quadrant 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The four oriented base cases account for every disjoint zero-one crop pair. -/
theorem unitDirectionCropDichotomy_of_four_cases (A : Type u) [MeasurableSpace A]
    (h0 : UnitDirectionCropDichotomy A (Pi.single 0 1) 0)
    (h1 : UnitDirectionCropDichotomy A (Pi.single 1 1) 0)
    (hD : UnitDirectionCropDichotomy A (periodDiagonal 2 1) 0)
    (hM : UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1))
    (p q : Quadrant 2) (h : IsUnitDirection p q) : UnitDirectionCropDichotomy A p q := by
  have alternatives (i : Fin 2) :
      (p i = 0 ∧ q i = 0) ∨ (p i = 1 ∧ q i = 0) ∨ (p i = 0 ∧ q i = 1) := by
    have hh := h.2 i
    rcases hh.2.2 with hp | hq
    · by_cases hz : q i = 0
      · exact Or.inl ⟨hp,hz⟩
      · exact Or.inr (Or.inr ⟨hp,by omega⟩)
    · by_cases hz : p i = 0
      · exact Or.inl ⟨hz,hq⟩
      · exact Or.inr (Or.inl ⟨by omega,hq⟩)
  rcases alternatives 0 with ⟨p0,q0⟩ | ⟨p0,q0⟩ | ⟨p0,q0⟩ <;>
    rcases alternatives 1 with ⟨p1,q1⟩ | ⟨p1,q1⟩ | ⟨p1,q1⟩
  · exact (h.1 (two_coords_ext (p0.trans q0.symm) (p1.trans q1.symm))).elim
  · have eP : p = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = 0 := two_coords_ext q0 q1
    simpa [eP,eQ] using h1
  · have eP : p = 0 := two_coords_ext p0 p1
    have eQ : q = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using h1.symm
  · have eP : p = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = 0 := two_coords_ext q0 q1
    simpa [eP,eQ] using h0
  · have eP : p = periodDiagonal 2 1 := two_coords_ext p0 p1
    have eQ : q = 0 := two_coords_ext q0 q1
    simpa [eP,eQ] using hD
  · have eP : p = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using hM
  · have eP : p = 0 := two_coords_ext p0 p1
    have eQ : q = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using h0.symm
  · have eP : p = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using hM.symm
  · have eP : p = 0 := two_coords_ext p0 p1
    have eQ : q = periodDiagonal 2 1 := two_coords_ext q0 q1
    simpa [eP,eQ] using hD.symm

/-- All integer lags are covered once their normalized directions have the unit proofs. -/
theorem assemble_unitDirectionCropDichotomies (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    [Finite A]
    (hBase : ∀ (B : Type u) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionCropDichotomy B p q) :
    ∃ S : Set (FreeArray 2 A), MeasurableSet S ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ S ↔ y ∈ S)) ∧
      HasPlanarBoundedPalettes S ∧
      (SynchronizedCropsOn S → SynchronizedCropsOn (Set.univ : Set (FreeArray 2 A))) := by
  classical
  let X := FreeArray 2 A
  let Dir := {h : Fin 2 → ℤ // h ≠ 0}
  have dirUnit (v : Dir) : IsUnitDirection (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    ⟨directionUnits_ne v.property,directionUnits_bounds v.val⟩
  have base (v : Dir) : UnitDirectionCropDichotomy (BlockAlphabet (directionBlockSize v.val) A)
      (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    hBase _ _ _ (dirUnit v)
  choose W hWm hWi hWh hColor using fun v : Dir => lift_unitDirectionCropDichotomy A v.val (base v)
  let S : Set X := {x | ∀ v : Dir, x ∉ W v}
  have hSm : MeasurableSet S := by
    change MeasurableSet {x : X | ∀ v : Dir, x ∉ W v}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun v => (hWm v).compl
  have hSi (x y : X) (he : FreeShiftRel 2 A x y) : x ∈ S ↔ y ∈ S :=
    forall_congr' fun v => not_congr (hWi v x y he)
  refine ⟨S,hSm,hSi,?_,?_⟩
  · intro r
    let V := {v : Dir // ∀ i, (v.val i).natAbs ≤ r}
    haveI : Finite V := by
      let enc (v : V) (i : Fin 2) : Fin (2*r+1) :=
        ⟨(v.val.val i + (r : ℤ)).toNat,by have := v.property i; omega⟩
      apply Finite.of_injective enc
      intro v w e
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hEq := congrArg (fun f => (f i).val) e
      change (v.val.val i + (r : ℤ)).toNat = (w.val.val i + (r : ℤ)).toNat at hEq
      have := v.property i
      have := w.property i
      omega
    choose k c hc hSep using fun v : V => hColor v.val r
    let tag (v : V) (x : S) : ↥((W v.val)ᶜ) := ⟨x.val,x.property v.val⟩
    let name (x : S) (v : V) := c v (tag v x)
    letI : Fintype ((v : V) → Fin (k v)) := Fintype.ofFinite _
    let f := Fintype.equivFin ((v : V) → Fin (k v))
    refine ⟨_,f ∘ name,(measurable_of_countable f).comp (measurable_pi_lambda _ fun v =>
      (hc v).comp measurable_subtype_coe.subtype_mk),?_⟩
    intro x y a b ha hb hne he hEq
    let lag := cropDifference a b
    have bound (i : Fin 2) : (lag i).natAbs ≤ r := by
      change ((a i : ℤ) - (b i : ℤ)).natAbs ≤ r
      have := ha i
      have := hb i
      omega
    let v : V := ⟨⟨lag,cropDifference_ne_zero hne⟩,bound⟩
    exact hSep v (tag v x) (tag v y) a b ha rfl he (congrFun (f.injective hEq) v)
  · intro hS
    let U : Option Dir → Set X
      | none => S
      | some v => W v
    apply synchronizedCropsOn_of_invariant_cover U
    · intro v
      cases v with
      | none => exact hSm
      | some v => exact hWm v
    · intro x
      by_cases hx : x ∈ S
      · exact ⟨none,hx⟩
      · have h' : ¬ ∀ v : Dir, x ∉ W v := hx
        push Not at h'
        obtain ⟨v,hv⟩ := h'
        exact ⟨some v,hv⟩
    · intro x y he v
      cases v with
      | none => exact hSi x y he
      | some v => exact hWi v x y he
    · intro v
      cases v with
      | none => exact hS
      | some v => exact hWh v

end HypersmoothCounterexamples.Comparisons
