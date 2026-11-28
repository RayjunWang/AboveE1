import ComparisonProof.PeriodsRational
import ComparisonProof.PeriodsCrop

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def periodRationalSpan {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : Submodule ℚ (Fin d → ℚ) :=
  Submodule.span ℚ (rationalSite '' (P : Set (Fin d → ℤ)))

theorem periodRationalSpan_to_integralMultiple {d : ℕ} (P : AddSubgroup (Fin d → ℤ))
    {x : Fin d → ℚ} (hx : x ∈ periodRationalSpan P) :
    ∃ (n : ℕ) (v : Fin d → ℤ), 0 < n ∧ v ∈ P ∧ (n : ℚ) • x = rationalSite v := by
  classical
  unfold periodRationalSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨1, v, Nat.one_pos, hv, one_smul _ _⟩
  | zero =>
    exact ⟨1, 0, Nat.one_pos, P.zero_mem, by simp [rationalSite]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,v,hm,hv,hvx⟩ := hx
    obtain ⟨n,w,hn,hw,hwy⟩ := hy
    refine ⟨m*n, n • v + m • w, Nat.mul_pos hm hn, P.add_mem (P.nsmul_mem hv n) (P.nsmul_mem hw m), ?_⟩
    funext i
    have hp := congrFun hvx i
    have hq := congrFun hwy i
    change (m : ℚ) * x i = (v i : ℚ) at hp
    change (n : ℚ) * y i = (w i : ℚ) at hq
    change (((m*n : ℕ) : ℚ)) * (x i + y i) = ((n * v i + m * w i : ℤ) : ℚ)
    push_cast
    rw [← hp, ← hq]
    ring
  | smul a x _ hx =>
    obtain ⟨m,v,hm,hv,hvx⟩ := hx
    refine ⟨a.den*m, a.num • v, Nat.mul_pos a.den_pos hm, P.zsmul_mem hv _, ?_⟩
    funext i
    have hp := congrFun hvx i
    change (m : ℚ) * x i = (v i : ℚ) at hp
    have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have hNum : (a.den : ℚ) * a = a.num := by
      have h := (eq_div_iff hd).mp a.num_div_den.symm
      rwa [mul_comm] at h
    change (((a.den*m : ℕ) : ℚ)) * (a * x i) = ((a.num * v i : ℤ) : ℚ)
    push_cast
    rw [← hp, ← hNum]
    ring

theorem periodRationalSpan_mem_iff {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) {v : Fin d → ℤ} :
    rationalSite v ∈ periodRationalSpan P ↔ ∃ n : ℕ, 0 < n ∧ n • v ∈ P := by
  constructor
  · intro hv
    obtain ⟨n,w,hn,hw,he⟩ := periodRationalSpan_to_integralMultiple P hv
    refine ⟨n, hn, ?_⟩
    have eq : n • v = w := by
      funext i
      have h := congrFun he i
      change (n : ℚ) * (v i : ℚ) = (w i : ℚ) at h
      change (n : ℤ) * v i = w i
      exact_mod_cast h
    exact eq.symm ▸ hw
  · rintro ⟨n,hn,hv⟩
    have hmem : rationalSite (n • v) ∈ periodRationalSpan P :=
      Submodule.subset_span ⟨_,hv,rfl⟩
    have hScale : rationalSite (n • v) = (n : ℚ) • rationalSite v := by
      funext i
      change ((n * v i : ℤ) : ℚ) = (n : ℚ) * (v i : ℚ)
      push_cast
      rfl
    rw [hScale] at hmem
    exact (Submodule.smul_mem_iff _ (show (n : ℚ) ≠ 0 by exact_mod_cast hn.ne')).mp hmem

theorem periodRationalSpan_monotone {d : ℕ} :
    Monotone (periodRationalSpan (d := d)) := by
  intro P Q h
  exact Submodule.span_mono (Set.image_mono h)

end HypersmoothCounterexamples.Comparisons
