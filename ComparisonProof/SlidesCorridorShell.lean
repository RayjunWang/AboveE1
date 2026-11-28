import ComparisonProof.SlidesCorridorLabels

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem controlled_mul_position {K M : ℕ} {e z : ℤ}
    (he : -(K : ℤ) ≤ e ∧ e ≤ K) (hz : 0 ≤ z ∧ z ≤ M) :
    -((M : ℤ)*K) ≤ e*z ∧ e*z ≤ (M:ℤ)*K := by
  have hK : (0:ℤ) ≤ K := by positivity
  constructor
  · calc
      -((M:ℤ)*K) = (-(K:ℤ))*(M:ℤ) := by ring
      _ ≤ (-(K:ℤ))*z := mul_le_mul_of_nonpos_left hz.2 (by omega)
      _ ≤ e*z := mul_le_mul_of_nonneg_right he.1 hz.1
  · calc
      e*z ≤ (K:ℤ)*z := mul_le_mul_of_nonneg_right he.2 hz.1
      _ ≤ (K:ℤ)*M := mul_le_mul_of_nonneg_left hz.2 hK
      _ = (M:ℤ)*K := Int.mul_comm ..

theorem radius_controls_mul_position {n K0 : ℕ} (K : ℕ → ℕ) {e z : ℤ}
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hz : 0 ≤ z ∧ z ≤ K0) (hPeak : K0 ≤ slidePeak (n+1)) :
    -(corridorRadius n K : ℤ) ≤ e*z ∧ e*z ≤ corridorRadius n K := by
  obtain ⟨hlo,hhi⟩ := controlled_mul_position he hz
  have hle : (K0:ℤ)*K n ≤ corridorRadius n K := by
    exact_mod_cast (Nat.mul_le_mul_right (K n) (hPeak.trans (Nat.le_succ _)))
  omega

def corridorStartWord {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool) :
    PaddedSlideWord I (n+1) (slideLength N) :=
  paddedRankWindow I (n+1) (slideLength N)
    (initialCorridorLabel (b n) n useSlide marked)
    (initialCorridorLabel_strictMono (b n) n useSlide marked) 0
    (padding_initialCorridor hBounds hn hI useSlide marked 0 (by constructor <;> omega))

theorem corridorStartWord_rank {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool)
    (q : Fin (n+1)) :
    alphabetRank I (corridorStartWord hBounds hn I hI useSlide marked |>.val.val q) =
      (initialCorridorLabel (b n) n useSlide marked (q.val:ℤ)).toNat := by
  unfold corridorStartWord paddedRankWindow
  simpa only [rankWindow_rank,zero_add]

theorem corridorWord_processed {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) :
    Walk (paddedMove e) (slideSigns N (n+1))
      (corridorStartWord hBounds hn I hI useSlide marked)
      (corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hz : e=0
  · have hnmark : marked = false := by
      cases marked
      · rfl
      · exact (he0 rfl hz).elim
    subst marked
    subst e
    apply walk_of_sequence (p := fun _ => corridorStartWord hBounds hn I hI useSlide false)
    intro m hm
    cases hs : (slideSigns N (n+1))[m] <;>
      simpa [oriented,hs,paddedMove,unitSlideSigns] using
        (Walk.nil (R := paddedOverlap) (corridorStartWord hBounds hn I hI useSlide false))
  let s := slideSigns N n
  let p := n+2
  let a : ℤ := ((n:ℤ)+3)*e
  let F := initialCorridorLabel (b n) n useSlide marked
  let G := returnCorridorLabel (b n) n e
  let r := n+1
  let L := slideLength N
  let rad : ℤ := corridorRadius n K
  have hs : total s = 1 := total_slideSigns N n
  have hPrefix := prefix_slideSigns hn
  have hLeft (m : ℕ) :
      -rad ≤ 0+e*total ((copies s (p+1)).take m) ∧
        0+e*total ((copies s (p+1)).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    have hB : total ((copies s (p+1)).take m) ≤ (slidePeak (n+1):ℤ) := by
      change total ((copies s p.succ).take m) ≤ (slidePeak (n+1):ℤ)
      rw [slidePeak_succ]
      push_cast
      push_cast at hhi
      dsimp [p] at *
      omega
    simpa [rad] using radius_controls_mul_position K he ⟨hlo,hB⟩ (le_refl _)
  have hRight (m : ℕ) :
      -rad ≤ a+e*total ((copies (inverse s) p).take m) ∧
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
    fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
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
  have hwL := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
    0 e (copies s (p+1)) (-rad) rad hLeft hpF
  have hwR := paddedRankWindow_macroWalk (returnCorridorLabel_strictMono (b n) n e)
    a e (copies (inverse s) p) (-rad) rad hRight hpG
  have hLeftEnd : RankPadding I r L F (0+e*total (copies s (p+1))) := hpF _
    (by simpa using (hLeft (copies s (p+1)).length).1)
    (by simpa using (hLeft (copies s (p+1)).length).2)
  have hRightStart : RankPadding I r L G a := hpG _
    (by simpa [total] using (hRight 0).1) (by simpa [total] using (hRight 0).2)
  have hRightEnd : RankPadding I r L G (a+e*total (copies (inverse s) p)) := hpG _
    (by simpa using (hRight (copies (inverse s) p).length).1)
    (by simpa using (hRight (copies (inverse s) p).length).2)
  have hGlue :=
    paddedRankWindow_ext (hF := initialCorridorLabel_strictMono (b n) n useSlide marked)
      (hG := returnCorridorLabel_strictMono (b n) n e) (hI := hLeftEnd)
      (hJ := hRightStart) (fun q => by
        rw [hTotalL]
        exact turnaroundLabels_agree (b n) n useSlide marked hz q)
  have hEnd :=
    paddedRankWindow_ext (hF := returnCorridorLabel_strictMono (b n) n e)
      (hG := initialCorridorLabel_strictMono (b n) n useSlide false) (hI := hRightEnd)
      (hJ := padding_initialCorridor hBounds hn hI useSlide false 0 (by constructor <;> omega))
      (fun q => by
        rw [hTotalR]
        simpa [initialCorridorLabel] using returnedLabel_eq_initial (b n) n e q)
  rw [hGlue] at hwL
  rw [hEnd] at hwR
  rw [slideSigns_succ hn]
  exact hwL.append hwR

theorem walk_replay_of_common_endpoint {V : Type*} {R : V → V → Prop}
    {s : List Bool} {x y : V} (hx : Walk R s x x) (hy : Walk R s y x) (r : ℕ) :
    Walk R (extendSigns s r) y x := (hy.append (hx.repeat r)).append (hx.reverse.repeat r)

theorem corridorWord_walk {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) (l : ℕ) (hl : N ≤ l) :
    ∃ z : PaddedSlideWord I (n+1) (slideLength N),
      Walk (paddedMove e) (slideSigns N l) (corridorStartWord hBounds hn I hI useSlide marked) z ∧
      (n < l → z = corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hnl : n < l
  · refine ⟨corridorStartWord hBounds hn I hI useSlide false,?_,fun _ => rfl⟩
    have hproc (side : Bool) (hside : side = true → e ≠ 0) :=
      corridorWord_processed hBounds hn I hI useSlide side e he hside
    have hx : Walk (paddedMove e) (slideSigns N (n+1))
        (corridorStartWord hBounds hn I hI useSlide false)
        (corridorStartWord hBounds hn I hI useSlide false) :=
      hproc false (by simp)
    have hy := hproc marked he0
    have hb : n + 1 ≤ l := by omega
    clear hl hnl
    induction l, hb using Nat.le_induction with
    | base => exact hy
    | succ l hl ih =>
        have hloop (r : ℕ) (hr : n+1 ≤ r) :
            Walk (paddedMove e) (slideSigns N r) (corridorStartWord hBounds hn I hI useSlide false)
              (corridorStartWord hBounds hn I hI useSlide false) := by
          induction r, hr using Nat.le_induction with
          | base => exact hx
          | succ r hr hr' =>
              rw [slideSigns_succ (by omega : N ≤ r)]
              exact hr'.extend (r+2)
        rw [slideSigns_succ (by omega : N ≤ l)]
        exact walk_replay_of_common_endpoint (hloop l hl) ih (l+2)
  · let F := initialCorridorLabel (b n) n useSlide marked
    let rad : ℤ := corridorRadius n K
    let r := n+1
    have hB (m : ℕ) : -rad ≤ 0+e*total ((slideSigns N l).take m) ∧
        0+e*total ((slideSigns N l).take m) ≤ rad := by
      simpa [rad] using radius_controls_mul_position K he (prefix_slideSigns hl m)
        (slidePeak_monotone (show l ≤ n+1 by omega))
    have hp : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r (slideLength N) F x :=
      fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
    have hw := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
      0 e (slideSigns N l) (-rad) rad hB hp
    exact ⟨_,hw,fun h => (hnl h).elim⟩

end HypersmoothCounterexamples.Comparisons

