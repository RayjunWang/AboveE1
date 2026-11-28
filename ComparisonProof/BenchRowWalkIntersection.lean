import ComparisonProof.Core

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- If each increasing walk takes the first row with a last change further
right, two walks in the same quadrant must land on a common row. -/
theorem rowWalk_crossing {a b c d : ℕ → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c) (hd : StrictMono d)
    (jump₁ : ∀ m n, b m < d n → a m < c n → b (m+1) ≤ d n)
    (jump₂ : ∀ n m, d n < b m → c n < a m → d (n+1) ≤ b m) :
    ∃ m n, b m = d n := by
  have cross {e : ℕ → ℕ} (he : StrictMono e) {r : ℕ} (h : e 0 < r) :
      ∃ k, e k < r ∧ r ≤ e (k+1) := by
    have ex : ∃ n, r ≤ e n := ⟨r, he.id_le r⟩
    let n := Nat.find ex
    have hn : 0 < n := by
      by_contra! hz
      have found : r ≤ e n := Nat.find_spec ex
      rw [Nat.eq_zero_of_le_zero hz] at found
      exact (not_le_of_gt h) found
    have hn' : n-1+1 = n := by omega
    refine ⟨n-1, ?_, by rw [hn']; exact Nat.find_spec ex⟩
    exact lt_of_not_ge (Nat.find_min ex (by omega))
  have ordered {a b c d : ℕ → ℕ}
      (_ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c) (hd : StrictMono d)
      (jump₁ : ∀ m n, b m < d n → a m < c n → b (m+1) ≤ d n)
      (jump₂ : ∀ n m, d n < b m → c n < a m → d (n+1) ≤ b m)
      (hStart : d 0 ≤ b 0) : ∃ m n, b m = d n := by
    rcases lt_or_eq_of_le hStart with hStart | hStart
    · obtain ⟨n, hleft, hright⟩ := cross hd hStart
      rcases lt_or_eq_of_le hright with hright | heq
      · obtain ⟨m, hlow, hhigh⟩ := cross hb hright
        have h₁ : d n < b m := hleft.trans_le (hb.monotone (Nat.zero_le _))
        have h₂ : b m < d (n+1) := hlow
        have hx : a m ≤ c n := le_of_not_gt
          (fun h => (not_le_of_gt h₂) (jump₂ n m h₁ h))
        have h := jump₁ m (n+1) h₂ (hx.trans_lt (hc (Nat.lt_succ_self n)))
        exact ⟨m+1,n+1,le_antisymm h hhigh⟩
      · exact ⟨0,n+1,heq⟩
    · exact ⟨0,0,hStart.symm⟩
  rcases le_total (d 0) (b 0) with h | h
  · exact ordered ha hb hc hd jump₁ jump₂ h
  · obtain ⟨n,m,hmn⟩ := ordered hc hd ha hb jump₂ jump₁ h
    exact ⟨m,n,hmn.symm⟩

end HypersmoothCounterexamples.Comparisons
