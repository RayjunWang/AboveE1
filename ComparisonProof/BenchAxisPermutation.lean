import ComparisonProof.BenchSchneiderCropDirection

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

universe u

def quadrantPerm {d : ℕ} (e : Fin d ≃ Fin d) : Quadrant d ≃+ Quadrant d where
  toFun a i := a (e.symm i)
  invFun a i := a (e i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp
  map_add' _ _ := rfl

theorem quadrantPerm_symm {d : ℕ} (e : Fin d ≃ Fin d) :
    quadrantPerm e.symm = (quadrantPerm e).symm := by
  ext a i
  rfl

def arrayPerm {d : ℕ} (e : Fin d ≃ Fin d) (A : Type u) :
    (Quadrant d → A) ≃ (Quadrant d → A) where
  toFun x u := x ((quadrantPerm e).symm u)
  invFun x u := x (quadrantPerm e u)
  left_inv x := by funext u; simp
  right_inv x := by funext u; simp

theorem arrayPerm_symm {d : ℕ} (e : Fin d ≃ Fin d) (A : Type u) :
    arrayPerm e.symm A = (arrayPerm e A).symm := by
  apply Equiv.ext
  intro x
  funext s
  change x ((quadrantPerm e.symm).symm s) = x (quadrantPerm e s)
  rw [quadrantPerm_symm,AddEquiv.symm_symm]

theorem arrayPerm_forward {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d) (a : Quadrant d) (x : Quadrant d → A) :
    arrayPerm e A (forward a x) = forward (quadrantPerm e a) (arrayPerm e A x) := by
  funext v
  change x ((quadrantPerm e).symm v + a) =
    x ((quadrantPerm e).symm (v + (quadrantPerm e) a))
  rw [map_add, AddEquiv.symm_apply_apply]

theorem measurable_arrayPerm {d : ℕ} (e : Fin d ≃ Fin d)
    (A : Type u) [MeasurableSpace A] : Measurable (arrayPerm e A) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem hasFreeTranslates_arrayPerm {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d)
    {x : Quadrant d → A} (hx : HasFreeTranslates x) : HasFreeTranslates (arrayPerm e A x) := by
  intro a b h
  have hf (c : Quadrant d) :
      arrayPerm e A (forward ((quadrantPerm e).symm c) x) = forward c (arrayPerm e A x) := by
    rw [arrayPerm_forward, AddEquiv.apply_symm_apply]
  change forward a (arrayPerm e A x) = forward b (arrayPerm e A x) at h
  rw [← hf, ← hf] at h
  exact (quadrantPerm e).symm.injective (hx ((arrayPerm e A).injective h))

def freeArrayPerm {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d) (x : FreeArray d A) : FreeArray d A :=
  ⟨arrayPerm e A x.val,hasFreeTranslates_arrayPerm e x.property⟩

theorem measurable_freeArrayPerm {d : ℕ} {A : Type u} [MeasurableSpace A]
    (e : Fin d ≃ Fin d) : Measurable (freeArrayPerm (A := A) e) :=
  ((measurable_arrayPerm e A).comp measurable_subtype_coe).subtype_mk

theorem freeShiftRel_arrayPerm {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d)
    {x y : FreeArray d A} (h : FreeShiftRel d A x y) :
    FreeShiftRel d A (freeArrayPerm e x) (freeArrayPerm e y) := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨quadrantPerm e a,quadrantPerm e b,?_⟩
  change forward (quadrantPerm e a) (arrayPerm e A x.val) =
    forward (quadrantPerm e b) (arrayPerm e A y.val)
  rw [← arrayPerm_forward, ← arrayPerm_forward, hab]

/-- The unit-direction splitting transports through any permutation of the two axes. -/
theorem UnitDirectionCropDichotomy.permute {A : Type u} [MeasurableSpace A]
    {p q : Quadrant 2} (h : UnitDirectionCropDichotomy A p q) (e : Fin 2 ≃ Fin 2) :
    UnitDirectionCropDichotomy A (quadrantPerm e p) (quadrantPerm e q) := by
  obtain ⟨W,hWm,hWi,hWc,k,color,hColor,hEdge⟩ := h
  let X := FreeArray 2 A
  let τ := freeArrayPerm (A := A) e.symm
  let V : Set X := τ ⁻¹' W
  have hτ : Measurable τ := measurable_freeArrayPerm e.symm
  have hRel (x y : X) (hr : FreeShiftRel 2 A x y) : FreeShiftRel 2 A (τ x) (τ y) :=
    freeShiftRel_arrayPerm e.symm hr
  have hBack (x : X) : arrayPerm e A (τ x).val = x.val := by
    change arrayPerm e A (arrayPerm e.symm A x.val) = x.val
    rw [arrayPerm_symm]
    exact Equiv.apply_symm_apply _ _
  refine ⟨V,hWm.preimage hτ,fun x y he => hWi _ _ (hRel x y he),?_,k,?_,?_,?_⟩
  · obtain ⟨C,hC,hSync⟩ := hWc
    let f (x : V) : W := ⟨τ x.val,x.property⟩
    have hf : Measurable f := (hτ.comp measurable_subtype_coe).subtype_mk
    refine ⟨fun n x => quadrantPerm e (C n (f x)), fun n =>
      (measurable_of_countable (quadrantPerm e)).comp ((hC n).comp hf),?_⟩
    intro x y he
    obtain ⟨N,hN⟩ := hSync (f x) (f y) (hRel _ _ he)
    refine ⟨N,fun n hn => ?_⟩
    have h := congrArg (arrayPerm e A) (hN n hn)
    rw [arrayPerm_forward, arrayPerm_forward] at h
    change forward (quadrantPerm e (C n (f x))) (arrayPerm e A (τ x.val).val) =
      forward (quadrantPerm e (C n (f y))) (arrayPerm e A (τ y.val).val) at h
    rwa [hBack,hBack] at h
  · exact fun x => color ⟨τ x.val,x.property⟩
  · exact hColor.comp ((hτ.comp measurable_subtype_coe).subtype_mk)
  · intro x y he
    apply hEdge
    have h := congrArg (arrayPerm e.symm A) he
    rw [arrayPerm_forward, arrayPerm_forward, quadrantPerm_symm, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply] at h
    exact h

theorem axis1_unitDirectionCropDichotomy {A : Type u} [MeasurableSpace A]
    (h : UnitDirectionCropDichotomy A (Pi.single 0 1) 0) :
    UnitDirectionCropDichotomy A (Pi.single 1 1) 0 := by
  let e := Equiv.swap (0 : Fin 2) 1
  have hAxis : quadrantPerm e (Pi.single 0 1) = Pi.single 1 1 := by
    funext i
    change (Pi.single (0 : Fin 2) 1 : Quadrant 2) (e.symm i) = (Pi.single 1 1 : Quadrant 2) i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [show e.symm (0 : Fin 2) = 1 from Equiv.swap_apply_left _ _]
      simp
    · rw [show e.symm (1 : Fin 2) = 0 from Equiv.swap_apply_right _ _]
      simp
  simpa only [hAxis,map_zero] using h.permute e

end HypersmoothCounterexamples.Comparisons
