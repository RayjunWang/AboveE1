import HypersmoothProof.PlanarGeometry
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

namespace HypersmoothCounterexamples

/-- One additional coordinate codes a natural label below the diagonal marker. -/
def binaryCode {Q : Type*} (x : ℕ × Q → ℕ) (v : ℕ × Q × ℕ) : Bool :=
  if v.2.2 = v.1 then true
  else if v.2.2 < v.1 then decide (x (v.2.2, v.2.1) = v.1-v.2.2-1) else false

theorem continuous_binaryCode {Q : Type*} :
    Continuous (binaryCode : (ℕ × Q → ℕ) → (ℕ × Q × ℕ → Bool)) := by
  apply continuous_pi
  rintro ⟨p, q, t⟩
  by_cases heq : t = p
  · simpa [binaryCode,heq] using
      (continuous_const : Continuous (fun _ : ℕ × Q → ℕ => true))
  · by_cases hlt : t < p
    · simpa [binaryCode,heq,hlt] using
        (continuous_of_discreteTopology (f := fun j : ℕ => decide (j = p-t-1))).comp
          (continuous_apply (t,q) : Continuous (fun x : ℕ × Q → ℕ => x (t,q)))
    · simpa [binaryCode,heq,hlt] using
        (continuous_const : Continuous (fun _ : ℕ × Q → ℕ => false))

@[simp] theorem binaryCode_diag {Q : Type*} (x : ℕ × Q → ℕ) (p : ℕ) (q : Q) :
    binaryCode x (p,q,p) = true := by simp [binaryCode]

theorem le_of_binaryCode_true {Q : Type*} {x : ℕ × Q → ℕ} {p t : ℕ} {q : Q}
    (h : binaryCode x (p,q,t) = true) : t ≤ p := by
  by_contra! hn
  simp [binaryCode,show t ≠ p by omega,show ¬ t < p by omega] at h

theorem binaryCode_at_label {Q : Type*} (x : ℕ × Q → ℕ) (t j : ℕ) (q : Q) :
    binaryCode x (t+j+1,q,t) = true ↔ x (t,q) = j := by
  simp [binaryCode,show t ≠ t+j+1 by omega,show t < t+j+1 by omega,
    show t+j+1-t-1 = j by omega]

theorem binaryCode_forward {Q : Type*} [Add Q] (x : ℕ × Q → ℕ) (a : ℕ × Q) :
    binaryCode (forward a x) = forward (a.1,a.2,a.1) (binaryCode x) := by
  funext v
  rcases v with ⟨p,q,t⟩
  change (if t = p then true else if t < p then
      decide (x (t+a.1,q+a.2) = p-t-1) else false) =
    (if t+a.1 = p+a.1 then true else if t+a.1 < p+a.1 then
      decide (x (t+a.1,q+a.2) = (p+a.1)-(t+a.1)-1) else false)
  simp only [show (t+a.1 = p+a.1) ↔ t = p by omega,
    show (t+a.1 < p+a.1) ↔ t < p by omega,
    show (p+a.1)-(t+a.1)-1 = p-t-1 by omega]

theorem binaryCode_marker_le {Q : Type*} [AddMonoid Q] {x y : ℕ × Q → ℕ}
    {a a' c c' : ℕ} {b b' : Q}
    (h : forward (a,b,c) (binaryCode x) = forward (a',b',c') (binaryCode y)) :
    a+c' ≤ a'+c := by
  let p := c+c'
  let t := p+a-c
  have htc : t+c = p+a := by dsimp [t,p]; omega
  have hpoint := congrFun h (p,0,t)
  change binaryCode x (p+a,0+b,t+c) = binaryCode y (p+a',0+b',t+c') at hpoint
  rw [htc,binaryCode_diag] at hpoint
  have hle := le_of_binaryCode_true hpoint.symm
  omega

theorem binaryCode_reflects_translation {Q : Type*} [AddMonoid Q] {x y : ℕ × Q → ℕ}
    {a a' c c' : ℕ} {b b' : Q}
    (h : forward (a,b,c) (binaryCode x) = forward (a',b',c') (binaryCode y)) :
    a+c' = a'+c ∧ forward (a+c,b) x = forward (a+c',b') y := by
  have hmarker : a+c' = a'+c := le_antisymm (binaryCode_marker_le h) (binaryCode_marker_le h.symm)
  refine ⟨hmarker, funext fun v => ?_⟩
  rcases v with ⟨n,q⟩
  let t := n+a
  let j := x (t+c,q+b)
  let p := t+c+j+1-a
  have hpa : p+a = t+c+j+1 := by dsimp [p,t]; omega
  have hpa' : p+a' = t+c'+j+1 := by omega
  have hpoint := congrFun h (p,q,t)
  change binaryCode x (p+a,q+b,t+c) = binaryCode y (p+a',q+b',t+c') at hpoint
  rw [hpa,hpa',show t+c+j+1 = (t+c)+j+1 by rfl,show t+c'+j+1 = (t+c')+j+1 by rfl] at hpoint
  have hx : binaryCode x ((t+c)+j+1,q+b,t+c) = true :=
    (binaryCode_at_label x (t+c) j (q+b)).mpr rfl
  have hy := (binaryCode_at_label y (t+c') j (q+b')).mp (hpoint.symm.trans hx)
  change x (n+(a+c),q+b) = y (n+(a+c'),q+b')
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact hy.symm

theorem binaryCode_commonFuture {Q : Type*} [AddMonoid Q] (x y : ℕ × Q → ℕ) :
    CommonFuture x y ↔ CommonFuture (binaryCode x) (binaryCode y) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨(a.1,a.2,a.1),(b.1,b.2,b.1),
      (binaryCode_forward x a).symm.trans ((congrArg binaryCode h).trans (binaryCode_forward y b))⟩
  · rintro ⟨⟨a,b,c⟩,⟨a',b',c'⟩,h⟩
    exact ⟨(a+c,b),(a+c',b'),(binaryCode_reflects_translation h).2⟩

theorem binaryCode_free {Q : Type*} [AddMonoid Q] {x : ℕ × Q → ℕ}
    (hx : HasFreeTranslates x) : HasFreeTranslates (binaryCode x) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  obtain ⟨hmarker, hxshift⟩ := binaryCode_reflects_translation h
  have hpair := hx hxshift
  have hc : c = c' := Nat.add_left_cancel (congrArg Prod.fst hpair)
  have hb : b = b' := congrArg Prod.snd hpair
  have ha : a = a' := by omega
  rw [ha,hb,hc]

end HypersmoothCounterexamples
