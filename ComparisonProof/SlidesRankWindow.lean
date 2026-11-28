import ComparisonProof.SlidesWords

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

/-- A window in an integer-indexed rank labelling fits inside the alphabet. -/
def RankWindowBounds (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ i : Fin r, 0 ≤ F (p + i.val) ∧ (F (p + i.val)).toNat < I.card

def rankWindow (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) : IncreasingWord I r :=
  ⟨fun i => rankLetter I ⟨(F (p + i.val)).toNat,(hI i).2⟩,
    fun i j hij => rankLetter_strictMono I <| by
      change (F (p + i.val)).toNat < (F (p + j.val)).toNat
      have hlt := hF (show p + (i.val : ℤ) < p + (j.val : ℤ) from by
        have hi : i.val < j.val := hij
        omega)
      have hi := (hI i).1
      omega,
    fun i => rankLetter_mem _ _⟩

theorem rankWindow_rank (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (q : Fin r) :
    alphabetRank I (rankWindow I r F hF p hI |>.val q) = (F (p + q.val)).toNat := by
  exact alphabetRank_rankLetter _ _

theorem rankWindow_ext {I : Finset ℕ} {r : ℕ} {F G : ℤ → ℤ} {hF : StrictMono F}
    {hG : StrictMono G} {p q : ℤ} {hI : RankWindowBounds I r F p}
    {hJ : RankWindowBounds I r G q}
    (h : ∀ a : Fin r, F (p + a.val) = G (q + a.val)) :
    rankWindow I r F hF p hI = rankWindow I r G hG q hJ := by
  apply Subtype.ext
  funext a
  apply congrArg (rankLetter I)
  apply Fin.ext
  exact congrArg Int.toNat (h a)

theorem rankWindow_overlap {I : Finset ℕ} {r : ℕ} {F : ℤ → ℤ} (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (hJ : RankWindowBounds I r F (p+1)) :
    Overlap (rankWindow I r F hF p hI) (rankWindow I r F hF (p+1) hJ) := by
  constructor
  · intro i j hij
    apply congrArg (rankLetter I)
    apply Fin.ext
    exact congrArg (fun x : ℤ => (F x).toNat) (by omega)
  · intro i _
    apply rankLetter_strictMono I
    change (F (p + i.val)).toNat < (F (p + 1 + i.val)).toNat
    have hlt := hF (show p + (i.val : ℤ) < p+1+i.val from by omega)
    have hi := (hI i).1
    omega

theorem rankWindowWalk (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F)
    (s : List Bool) (p : ℤ) (h : ∀ n, RankWindowBounds I r F (p + total (s.take n))) :
    Walk Overlap s
      (rankWindow I r F hF p (by simpa [total] using h 0))
      (rankWindow I r F hF (p+total s) (by simpa using h s.length)) := by
  induction s generalizing p with
  | nil =>
      simpa [total] using Walk.nil (R := Overlap) (rankWindow I r F hF p (by simpa [total] using h 0))
  | cons b s ih =>
      let q := p + step b
      have hq (n : ℕ) : RankWindowBounds I r F (q + total (s.take n)) := by
        simpa [q,total,Int.add_assoc] using h (n+1)
      have heq : q + total s = p + total (b :: s) := by simp [q,total,Int.add_assoc]
      have he := ih q hq
      have hStart : RankWindowBounds I r F p := by simpa [total] using h 0
      have hMiddle : RankWindowBounds I r F q := by simpa [total] using hq 0
      have hEnds : oriented Overlap b (rankWindow I r F hF p hStart)
          (rankWindow I r F hF q hMiddle) := by
        cases b
        · have hd : q + 1 = p := by simp [q,step]
          have hp : RankWindowBounds I r F (q+1) := hd.symm ▸ hStart
          have ht := rankWindow_overlap hF q hMiddle hp
          simpa only [hd,oriented, Bool.false_eq_true, ↓reduceIte] using ht
        · simpa [oriented, q,step] using rankWindow_overlap hF p hStart (show RankWindowBounds I r F (p+1) from hMiddle)
      have hwalk := Walk.cons hEnds he
      simpa only [heq] using hwalk

theorem headRankBounds (I : Finset ℕ) (r : ℕ) (hI : r ≤ I.card) :
    RankWindowBounds I r id 0 := by
  intro i
  simpa using i.isLt.trans_le hI

/-- At each shell the chosen head word is based at rank zero. This closed
walk persists at all later stages without requiring new ranks. -/
theorem headWord_base_loop (I : Finset ℕ) (n : ℕ)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 (n+1))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  let s := slideSigns 0 n
  let p := n+2
  let r := n+1
  let t : ℤ := n+3
  have hs : total s = 1 := total_slideSigns 0 n
  have hPrefix := prefix_slideSigns (p := 0) (l := n) (Nat.zero_le _)
  have hleft (m : ℕ) : RankWindowBounds I r id (0 + total ((copies s (p+1)).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    intro i
    simp only [zero_add,id_eq]
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [p,r] at *
    push_cast at hhi
    omega
  let G := shiftedLetters r
  have hG : StrictMono G := strictMono_shiftedLetters r
  have hright (m : ℕ) : RankWindowBounds I r G (t + total ((copies (inverse s) p).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    intro i
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [G,t,p,r] at *
    unfold shiftedLetters
    split <;> push_cast at * <;> omega
  have hLeftTot : 0 + total (copies s (p+1)) = t := by
    simp [t,p,total_copies,hs]
    omega
  have hRightTot : t + total (copies (inverse s) p) = 1 := by
    simp [total_copies,total_inverse,hs,t,p]
    omega
  have hwL := rankWindowWalk I r id strictMono_id _ 0 hleft
  have hwR := rankWindowWalk I r G hG _ t hright
  have he := rankWindow_ext (hF := strictMono_id) (hG := hG)
    (hI := (show RankWindowBounds I r id (0+total (copies s (p+1))) from by
      simpa using hleft (copies s (p+1)).length))
    (hJ := (show RankWindowBounds I r G t from by simpa [total] using hright 0))
    (fun i => by
      rw [hLeftTot]
      change t + i.val = shiftedLetters r (t + i.val)
      unfold shiftedLetters
      rw [if_neg (by dsimp [r,t]; push_cast; omega)])
  rw [he] at hwL
  have hf := rankWindow_ext (hF := hG) (hG := strictMono_id)
    (hI := (show RankWindowBounds I r G (t + total (copies (inverse s) p)) from by
      simpa using hright (copies (inverse s) p).length))
    (hJ := headRankBounds I r (by dsimp [r]; omega))
    (fun i => by
      rw [hRightTot]
      change shiftedLetters r (1+i.val) = 0+i.val
      unfold shiftedLetters
      have hi := i.isLt
      rw [if_pos (by dsimp [r] at *; omega)]
      omega)
  rw [hf] at hwR
  rw [slideSigns_succ (Nat.zero_le n)]
  exact hwL.append hwR

theorem headWord_closed_walk (I : Finset ℕ) (n N : ℕ) (hn : n < N)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 N)
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  induction N, (Nat.succ_le_of_lt hn) using Nat.le_induction with
  | base => exact headWord_base_loop I n hI
  | succ N hN ih =>
      rw [slideSigns_succ (Nat.zero_le N)]
      exact (ih (by omega)).extend (N+2)

end HypersmoothCounterexamples.Comparisons

