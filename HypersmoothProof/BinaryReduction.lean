import Definitions.Def_Hypersmooth20261125
import HypersmoothProof.BinaryEncoding

set_option autoImplicit false
noncomputable section

namespace HypersmoothCounterexamples

def tagCode (d : ℕ) : ℕ × Quadrant d → ℕ :=
  Classical.choose (exists_injective_nat (ℕ × Quadrant d))

theorem tagCode_injective (d : ℕ) : Function.Injective (tagCode d) :=
  Classical.choose_spec (exists_injective_nat (ℕ × Quadrant d))

def taggedArray (d : ℕ) (s : Increasing) (v : ℕ × (ℕ × Quadrant d)) : ℕ :=
  tagCode d (planarLabel s (v.1,v.2.1), v.2.2)

theorem continuous_taggedArray (d : ℕ) : Continuous (taggedArray d) := by
  apply continuous_pi
  intro v
  exact (continuous_of_discreteTopology (f := fun n : ℕ => tagCode d (n,v.2.2))).comp
    ((continuous_apply (v.1,v.2.1)).comp continuous_planarLabel)

theorem taggedArray_reflects_translation (d : ℕ) {s t : Increasing}
    {a b : ℕ × (ℕ × Quadrant d)}
    (h : forward a (taggedArray d s) = forward b (taggedArray d t)) :
    a.2.2 = b.2.2 ∧ forward (a.1,a.2.1) (planarLabel s) = forward (b.1,b.2.1) (planarLabel t) := by
  have heq (v : ℕ × ℕ) :
      (planarLabel s (v + (a.1,a.2.1)), (0 : Quadrant d) + a.2.2) =
        (planarLabel t (v + (b.1,b.2.1)), (0 : Quadrant d) + b.2.2) :=
    tagCode_injective d (congrFun h (v.1,v.2,0))
  exact ⟨by simpa using congrArg Prod.snd (heq 0), funext fun v => congrArg Prod.fst (heq v)⟩

theorem taggedArray_commonFuture (d : ℕ) (s t : Increasing) :
    IncreasingRelation s t ↔ CommonFuture (taggedArray d s) (taggedArray d t) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨(a.1,a.2,0),(b.1,b.2,0),funext fun v => ?_⟩
    change tagCode d (planarLabel s ((v.1,v.2.1)+a), v.2.2+0) =
      tagCode d (planarLabel t ((v.1,v.2.1)+b), v.2.2+0)
    rw [h]
  · rintro ⟨a,b,h⟩
    exact ⟨(a.1,a.2.1),(b.1,b.2.1),congrFun (taggedArray_reflects_translation d h).2⟩

theorem taggedArray_free (d : ℕ) (s : Increasing) : HasFreeTranslates (taggedArray d s) := by
  intro a b h
  obtain ⟨hw,hplane⟩ := taggedArray_reflects_translation d h
  have hp := planarLabel_free s hplane
  have hi : a.1 = b.1 := congrArg (fun v : ℕ × ℕ => v.1) hp
  have hj : a.2.1 = b.2.1 := congrArg (fun v : ℕ × ℕ => v.2) hp
  exact Prod.ext hi (Prod.ext hj hw)

/-- The first three coordinates are the two planar coordinates and the marker coordinate. -/
def binaryCoordinates (d : ℕ) : Quadrant (d+3) ≃+ ℕ × (ℕ × Quadrant d) × ℕ where
  toFun v := (v 0, (Fin.tail v 0, Fin.tail (Fin.tail (Fin.tail v))), Fin.tail (Fin.tail v) 0)
  invFun v := Fin.cons v.1 (Fin.cons v.2.1.1 (Fin.cons v.2.2 v.2.1.2))
  left_inv v := by simp only [Fin.cons_self_tail]
  right_inv v := by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
  map_add' a b := rfl

theorem forward_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) (x : I → A) (a : J) :
    forward a (x ∘ e) = forward (e a) x ∘ e := by
  funext v
  change x (e (v+a)) = x (e v + e a)
  rw [map_add]

theorem commonFuture_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) (x y : I → A) :
    CommonFuture x y ↔ CommonFuture (x ∘ e) (y ∘ e) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨e.symm a,e.symm b,?_⟩
    rw [forward_reindex,forward_reindex,e.apply_symm_apply,e.apply_symm_apply,h]
  · rintro ⟨a,b,h⟩
    rw [forward_reindex,forward_reindex] at h
    refine ⟨e a,e b,funext fun v => ?_⟩
    obtain ⟨w,rfl⟩ := e.surjective v
    exact congrFun h w

theorem free_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) {x : I → A} (hx : HasFreeTranslates x) : HasFreeTranslates (x ∘ e) := by
  intro a b h
  change forward a (x ∘ e) = forward b (x ∘ e) at h
  rw [forward_reindex,forward_reindex] at h
  apply e.injective
  apply hx
  funext v
  obtain ⟨w,rfl⟩ := e.surjective v
  exact congrFun h w

def binaryReduction (d : ℕ) (s : Increasing) : BinaryFreeSpace (d+3) :=
  ⟨binaryCode (taggedArray d s) ∘ binaryCoordinates d,
    free_reindex _ (binaryCode_free (taggedArray_free d s))⟩

theorem continuous_binaryReduction (d : ℕ) : Continuous (binaryReduction d) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (continuous_apply (binaryCoordinates d v)).comp
    (continuous_binaryCode.comp (continuous_taggedArray d))

theorem binaryReduction_iff (d : ℕ) (s t : Increasing) :
    IncreasingRelation s t ↔ BinaryFreeRelation (d+3) (binaryReduction d s) (binaryReduction d t) :=
  (taggedArray_commonFuture d s t).trans ((binaryCode_commonFuture _ _).trans
    (commonFuture_reindex (binaryCoordinates d) _ _))

theorem increasing_borelReducible_binaryFree (d : ℕ) :
    BorelReducible IncreasingRelation (BinaryFreeRelation (d+3)) :=
  ⟨binaryReduction d, (continuous_binaryReduction d).measurable, binaryReduction_iff d⟩

end HypersmoothCounterexamples
