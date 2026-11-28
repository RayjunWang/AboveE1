import ComparisonProof.SlidesCorridorShell

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev TaggedPaddedWord (I : Finset ℕ) (r L : ℕ) :=
  PaddedSlideWord I r L × (Fin r → Cantor)

def tagPaddedWord {I : Finset ℕ} {r L : ℕ} (tags : ℕ → Cantor)
    (w : PaddedSlideWord I r L) : TaggedPaddedWord I r L :=
  (w,tags ∘ w.val.val)

def taggedPaddedOverlap {I : Finset ℕ} {r L : ℕ}
    (x y : TaggedPaddedWord I r L) : Prop :=
  paddedOverlap x.1 y.1 ∧ ∀ i j : Fin r, i.val + 1 = j.val → x.2 j = y.2 i

def taggedPaddedMove {I : Finset ℕ} {r L : ℕ} (e : ℤ)
    (x y : TaggedPaddedWord I r L) : Prop :=
  Walk taggedPaddedOverlap (unitSlideSigns e) x y

theorem tagPaddedWord_congr {I : Finset ℕ} {r L : ℕ} {τ δ : ℕ → Cantor}
    (w : PaddedSlideWord I r L) (h : ∀ q, τ (w.val.val q) = δ (w.val.val q)) :
    tagPaddedWord τ w = tagPaddedWord δ w :=
  Prod.ext rfl (funext h)

theorem tagPaddedWord_overlap {I : Finset ℕ} {r L : ℕ}
    {x y : PaddedSlideWord I r L} (τ : ℕ → Cantor) (h : paddedOverlap x y) :
    taggedPaddedOverlap (tagPaddedWord τ x) (tagPaddedWord τ y) :=
  ⟨h,fun i j hij => congrArg τ (h.1 i j hij)⟩

theorem tagPaddedWord_walk {I : Finset ℕ} {r L : ℕ} {x y : PaddedSlideWord I r L}
    {s : List Bool} (τ : ℕ → Cantor) (h : Walk paddedOverlap s x y) :
    Walk taggedPaddedOverlap s (tagPaddedWord τ x) (tagPaddedWord τ y) :=
  h.map _ (fun _ _ => tagPaddedWord_overlap τ)

theorem tagPaddedWord_macroWalk {I : Finset ℕ} {r L : ℕ} {x y : PaddedSlideWord I r L}
    {e : ℤ} {s : List Bool} (τ : ℕ → Cantor) (h : Walk (paddedMove e) s x y) :
    Walk (taggedPaddedMove e) s (tagPaddedWord τ x) (tagPaddedWord τ y) :=
  h.map _ (fun _ _ => tagPaddedWord_walk τ)

theorem turnaround_avoids_middleRank (n : ℕ) {e : ℤ} (he : e ≠ 0) (q : Fin (n+1)) :
    ((n:ℤ)+3)*e + q.val ≠ ((n/2 : ℕ):ℤ) := by
  have hq := q.isLt
  by_cases hp : 0 < e
  · have hh : (n : ℤ)+3 ≤ ((n:ℤ)+3)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    omega
  · have hh : ((n:ℤ)+3)*e ≤ -((n:ℤ)+3) := by
      simpa using mul_le_mul_of_nonneg_left (show e ≤ (-1:ℤ) by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    omega

theorem taggedCorridor_processed {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (τ δ : ℕ → Cantor) (e : ℤ) (he : -(K n:ℤ) ≤ e ∧ e ≤ K n)
    (hExcept : ∀ m ∈ I, alphabetRank I m ≠ b n + 4*(n/2) → τ m = δ m)
    (hZero : e = 0 → ∀ m ∈ I, τ m = δ m) :
    Walk (taggedPaddedMove e) (slideSigns N (n+1))
      (tagPaddedWord τ (corridorStartWord hBounds hn I hI false false))
      (tagPaddedWord δ (corridorStartWord hBounds hn I hI false false)) := by
  by_cases hz : e=0
  · have hSame := tagPaddedWord_congr (corridorStartWord hBounds hn I hI false false)
      (fun q => hZero hz _ ((corridorStartWord hBounds hn I hI false false).val.property.2 q))
    rw [hSame]
    exact tagPaddedWord_macroWalk δ (corridorWord_processed hBounds hn I hI false false e he (by simp))
  let s := slideSigns N n
  let p := n+2
  let a : ℤ := ((n:ℤ)+3)*e
  let F := initialCorridorLabel (b n) n false false
  let G := returnCorridorLabel (b n) n e
  let r := n+1
  let L := slideLength N
  let rad : ℤ := corridorRadius n K
  have hs : total s = 1 := total_slideSigns N n
  have hPrefix := prefix_slideSigns hn
  have hLeft (m : ℕ) : -rad ≤ 0+e*total ((copies s (p+1)).take m) ∧
      0+e*total ((copies s (p+1)).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    have hB : total ((copies s (p+1)).take m) ≤ (slidePeak (n+1):ℤ) := by
      change total ((copies s p.succ).take m) ≤ (slidePeak (n+1):ℤ)
      rw [slidePeak_succ]
      push_cast
      dsimp [p] at *
      omega
    simpa [rad] using radius_controls_mul_position K he ⟨hlo,hB⟩ (le_refl _)
  have hRight (m : ℕ) : -rad ≤ a+e*total ((copies (inverse s) p).take m) ∧
      a+e*total ((copies (inverse s) p).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    let z := (n:ℤ)+3 + total ((copies (inverse s) p).take m)
    have hOK : 0 ≤ z ∧ z ≤ (slidePeak (n+1):ℤ) := by
      dsimp [p,z] at *
      rw [slidePeak_succ]
      push_cast at *
      omega
    have hmul := radius_controls_mul_position K he hOK (le_refl _)
    have hReassoc : a+e*total ((copies (inverse s) p).take m) = e*z := by
      simp [a,z]
      ring
    rw [hReassoc]
    exact hmul
  have hpF : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L F x :=
    fun x ha hb => padding_initialCorridor hBounds hn hI false false x ⟨ha,hb⟩
  have hpG : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L G x :=
    fun x ha hb => padding_returnCorridor hBounds hn hI e x he ⟨ha,hb⟩
  have hTotalL : 0+e*total (copies s (p+1)) = a := by
    simp [total_copies,hs,a,p]
    push_cast
    ring
  have hTotalR : a+e*total (copies (inverse s) p) = e := by
    simp [total_copies,total_inverse,hs,a,p]
    push_cast
    ring
  let hF := initialCorridorLabel_strictMono (b n) n false false
  let hG := returnCorridorLabel_strictMono (b n) n e
  have hLeftEnd : RankPadding I r L F (0+e*total (copies s (p+1))) := hpF _
    (by simpa using (hLeft (copies s (p+1)).length).1)
    (by simpa using (hLeft (copies s (p+1)).length).2)
  have hRightStart : RankPadding I r L G a := hpG _
    (by simpa [total] using (hRight 0).1) (by simpa [total] using (hRight 0).2)
  have hRightEnd : RankPadding I r L G (a+e*total (copies (inverse s) p)) := hpG _
    (by simpa using (hRight (copies (inverse s) p).length).1)
    (by simpa using (hRight (copies (inverse s) p).length).2)
  let turnL := paddedRankWindow I r L F hF _ hLeftEnd
  let turnR := paddedRankWindow I r L G hG _ hRightStart
  have hGlue : turnL = turnR := paddedRankWindow_ext (fun q => by
    rw [hTotalL]
    exact turnaroundLabels_agree (b n) n false false hz q)
  have hTags : tagPaddedWord τ turnL = tagPaddedWord δ turnR := by
    rw [← hGlue]
    apply tagPaddedWord_congr
    intro q
    apply hExcept _ (turnL.val.property.2 q)
    have hNonneg := (hLeftEnd q).1
    change _ ≤ F (0+e*total (copies s (p+1)) + q.val) at hNonneg
    change alphabetRank I (rankWindow I r F hF _ hLeftEnd.bounds |>.val q) ≠ _
    rw [rankWindow_rank,hTotalL]
    rw [hTotalL] at hNonneg
    have hd := turnaround_avoids_middleRank n hz q
    change ((b n : ℤ)+4*(a + (q.val:ℤ))).toNat ≠ b n + 4*(n/2)
    change (L : ℤ) ≤ (b n : ℤ)+4*(a + (q.val:ℤ)) at hNonneg
    change a + (q.val:ℤ) ≠ ((n/2 : ℕ):ℤ) at hd
    omega
  have hEnd :=
    paddedRankWindow_ext (hF := hG) (hG := hF) (hI := hRightEnd)
      (hJ := padding_initialCorridor hBounds hn hI false false 0 (by constructor <;> omega))
      (fun q => by rw [hTotalR]; simpa [initialCorridorLabel] using returnedLabel_eq_initial (b n) n e q)
  have hwL := tagPaddedWord_macroWalk τ (paddedRankWindow_macroWalk hF
    0 e (copies s (p+1)) (-rad) rad hLeft hpF)
  have hwR := tagPaddedWord_macroWalk δ (paddedRankWindow_macroWalk hG
    a e (copies (inverse s) p) (-rad) rad hRight hpG)
  change Walk _ _ _ (tagPaddedWord τ turnL) at hwL
  rw [hTags] at hwL
  rw [hEnd] at hwR
  rw [slideSigns_succ hn]
  exact hwL.append hwR

theorem taggedCorridor_shell {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (e : ℤ) (he : -(K n:ℤ) ≤ e ∧ e ≤ K n) (l : ℕ) (hl : N ≤ l) :
    ∃ W : PaddedSlideWord I (n+1) (slideLength N),
      ∀ (τ δ : ℕ → Cantor),
        (∀ m ∈ I, alphabetRank I m ≠ b n + 4*(n/2) → τ m = δ m) →
        (e = 0 → ∀ m ∈ I, τ m = δ m) →
        Walk (taggedPaddedMove e) (slideSigns N l)
          (tagPaddedWord τ (corridorStartWord hBounds hn I hI false false))
          (tagPaddedWord (if n<l then δ else τ) W) := by
  classical
  by_cases hnl : n<l
  · refine ⟨corridorStartWord hBounds hn I hI false false,fun τ δ hExc hZero => ?_⟩
    rw [if_pos hnl]
    have hY := taggedCorridor_processed hBounds hn I hI τ δ e he hExc hZero
    have hX := taggedCorridor_processed hBounds hn I hI δ δ e he (by simp) (by simp)
    have hb : n+1 ≤ l := by omega
    clear hl hnl
    induction l, hb using Nat.le_induction with
    | base => exact hY
    | succ l hl ih =>
      have hloop (r : ℕ) (hr : n+1 ≤ r) :
          Walk (taggedPaddedMove e) (slideSigns N r)
            (tagPaddedWord δ (corridorStartWord hBounds hn I hI false false))
            (tagPaddedWord δ (corridorStartWord hBounds hn I hI false false)) := by
        induction r, hr using Nat.le_induction with
        | base => exact hX
        | succ r hr hr' =>
          rw [slideSigns_succ (by omega : N ≤ r)]
          exact hr'.extend (r+2)
      rw [slideSigns_succ (by omega : N ≤ l)]
      exact walk_replay_of_common_endpoint (hloop l hl) ih (l+2)
  · obtain ⟨W,hW,_⟩ := corridorWord_walk hBounds hn I hI false false e he (by simp) l hl
    exact ⟨W,fun τ δ _ _ => by simpa only [if_neg hnl] using tagPaddedWord_macroWalk τ hW⟩

end HypersmoothCounterexamples.Comparisons
