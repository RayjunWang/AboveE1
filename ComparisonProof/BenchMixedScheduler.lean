import ComparisonProof.BenchMixedRadius

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def mixedHorizontal {A : Type u} (n : ℕ) (x : FreeArray 2 A) := mixedCrop (mixedSite n 0) x
def mixedVertical {A : Type u} (n : ℕ) (x : FreeArray 2 A) := mixedCrop (mixedSite 0 n) x
def mixedDiagonal {A : Type u} (n : ℕ) (x : FreeArray 2 A) := mixedCrop (mixedSite n n) x

@[simp] theorem mixedHorizontal_zero {A : Type u} (x : FreeArray 2 A) : mixedHorizontal 0 x = x := by
  unfold mixedHorizontal
  rw [show mixedSite 0 0 = 0 by funext i; fin_cases i <;> rfl, mixedCrop_zero]

theorem mixedHorizontal_succ {A : Type u} (n : ℕ) (x : FreeArray 2 A) :
    mixedHorizontal (n+1) x = mixedHorizontal 1 (mixedHorizontal n x) := by
  unfold mixedHorizontal
  rw [mixedCrop_add,mixedSite_add,Nat.add_comm 1 n]

theorem mixedVertical_two {A : Type u} (x : FreeArray 2 A) :
    mixedVertical 1 (mixedVertical 1 x) = mixedVertical 2 x := by
  unfold mixedVertical
  rw [mixedCrop_add,mixedSite_add]

theorem mixedDiagonal_one {A : Type u} (x : FreeArray 2 A) :
    mixedDiagonal 1 x = mixedVertical 1 (mixedHorizontal 1 x) := by
  unfold mixedDiagonal mixedVertical mixedHorizontal
  rw [mixedCrop_add,mixedSite_add]

theorem mixedDiag_vert_comm {A : Type u} (x : FreeArray 2 A) :
    mixedDiagonal 1 (mixedVertical 1 x) = mixedVertical 1 (mixedDiagonal 1 x) := by
  unfold mixedDiagonal mixedVertical
  rw [mixedCrop_add,mixedCrop_add,mixedSite_add,mixedSite_add]

/-- A left-edge defect with a large upward change after a diagonal crop. -/
def MixedBad {A : Type u} (x : FreeArray 2 A) : Prop :=
  MixedLeft x ∧ MixedLeft (mixedDiagonal 1 x) ∧
    mixedRadius x+2 ≤ mixedRadius (mixedDiagonal 1 x)

def MixedBridge {A : Type u} (x : FreeArray 2 A) : Prop :=
  ¬ MixedBad x ∧ MixedBad (mixedVertical 1 x) ∧
    mixedRadius x+2 ≤ mixedRadius (mixedDiagonal 1 x)

def MixedLive {A : Type u} (x : FreeArray 2 A) : Prop := MixedBad x ∨ MixedBridge x

theorem measurableSet_mixedBad {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedBad x} := by
  have hD : Measurable (mixedDiagonal 1 : FreeArray 2 A → FreeArray 2 A) := measurable_mixedCrop _
  have hm : Measurable (fun x : FreeArray 2 A => mixedRadius x + 2) :=
    (measurable_of_countable (fun n : ℕ => n+2)).comp measurable_mixedRadius
  exact measurableSet_mixedLeft.inter ((measurableSet_mixedLeft.preimage hD).inter
    (measurableSet_le hm (measurable_mixedRadius.comp hD)))

theorem measurableSet_mixedBridge {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedBridge x} := by
  have hD : Measurable (mixedDiagonal 1 : FreeArray 2 A → FreeArray 2 A) := measurable_mixedCrop _
  have hm : Measurable (fun x : FreeArray 2 A => mixedRadius x + 2) :=
    (measurable_of_countable (fun n : ℕ => n+2)).comp measurable_mixedRadius
  exact measurableSet_mixedBad.compl.inter
    ((measurableSet_mixedBad.preimage (measurable_mixedCrop (mixedSite 0 1))).inter
      (measurableSet_le hm (measurable_mixedRadius.comp hD)))

theorem measurableSet_mixedLive {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedLive x} :=
  measurableSet_mixedBad.union measurableSet_mixedBridge

noncomputable def mixedSigma {A : Type u} (x : FreeArray 2 A) : FreeArray 2 A := by
  classical
  exact if MixedBad x then mixedHorizontal 1 x else mixedDiagonal 1 x

theorem measurable_mixedSigma {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedSigma : FreeArray 2 A → FreeArray 2 A) := by
  classical
  exact (measurable_mixedCrop (mixedSite 1 0)).ite measurableSet_mixedBad
    (measurable_mixedCrop (mixedSite 1 1))

private noncomputable def bridgeWeight {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact if MixedBad x then 0 else 1

private noncomputable def eastWeight {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact if MixedBad x then 1 else 0

/-- Doubling the radius lets the weight of a bridge absorb an east step
with no immediate increase of radius. The next diagonal step pays back the weight. -/
private theorem mixedSigma_rank_growth {A : Type u} (x : FreeArray 2 A)
    (h : MixedLive x) :
    2*mixedRadius x+2*eastWeight x+1+3*bridgeWeight x ≤
      2*mixedRadius (mixedSigma x)+3*bridgeWeight (mixedSigma x) := by
  classical
  by_cases hx : MixedBad x
  · have he : mixedSigma x = mixedHorizontal 1 x := by simp [mixedSigma,hx]
    by_cases hy : MixedBad (mixedSigma x)
    · have hLeft : MixedLeft (mixedHorizontal 1 x) := he ▸ hy.1
      have ht := (mixedLeft_crop_north hLeft (k := 1) (by have := hLeft.1; omega)).1
      change mixedRadius (mixedVertical 1 (mixedHorizontal 1 x)) = _ at ht
      rw [← mixedDiagonal_one] at ht
      have hg := hx.2.2
      rw [← he] at ht
      simp only [eastWeight,bridgeWeight,if_pos hx,if_pos hy]
      omega
    · have hg := mixedLeft_east_radius_ge hx.1
      change mixedRadius x ≤ mixedRadius (mixedHorizontal 1 x) at hg
      rw [← he] at hg
      simp only [eastWeight,bridgeWeight,if_pos hx,if_neg hy]
      omega
  · have hb : MixedBridge x := h.resolve_left hx
    have he : mixedSigma x = mixedDiagonal 1 x := by simp [mixedSigma,hx]
    have hg := hb.2.2
    rw [← he] at hg
    by_cases hy : MixedBad (mixedSigma x) <;>
      simp only [bridgeWeight,eastWeight,if_neg hx,hy,if_true,if_false] <;> omega

private noncomputable def mixedEastCount {A : Type u} (x : FreeArray 2 A) : ℕ → ℕ
  | 0 => 0
  | n+1 => mixedEastCount x n + eastWeight (mixedSigma^[n] x)

private theorem mixedEastCount_le {A : Type u} (x : FreeArray 2 A) (n : ℕ) :
    mixedEastCount x n ≤ n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    change mixedEastCount x n + eastWeight (mixedSigma^[n] x) ≤ n+1
    by_cases h : MixedBad (mixedSigma^[n] x) <;> simp only [eastWeight,h,if_true,if_false] <;> omega

private theorem mixedSigma_iterate_crop {A : Type u} (x : FreeArray 2 A) (n : ℕ) :
    mixedSigma^[n] x = mixedCrop (mixedSite n (n-mixedEastCount x n)) x := by
  classical
  induction n with
  | zero => simp [mixedEastCount,show mixedSite 0 0 = 0 by
      funext i; fin_cases i <;> rfl]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : MixedBad (mixedSigma^[n] x)
    · rw [show mixedSigma (mixedSigma^[n] x) = mixedHorizontal 1 (mixedSigma^[n] x) by
        simp [mixedSigma,h], ih]
      unfold mixedHorizontal
      rw [mixedCrop_add,mixedSite_add]
      congr 2
      · omega
      · simp only [zero_add,mixedEastCount,eastWeight,if_pos h]
        omega
    · rw [show mixedSigma (mixedSigma^[n] x) = mixedDiagonal 1 (mixedSigma^[n] x) by
        simp [mixedSigma,h], ih]
      unfold mixedDiagonal
      rw [mixedCrop_add,mixedSite_add]
      have hle := mixedEastCount_le x n
      congr 2
      · omega
      · simp only [mixedEastCount, eastWeight, if_neg h, add_zero]
        omega

/-- An infinite schedule would force the closest defect seen after a diagonal crop
to escape every fixed depth, putting the array in the wide-defect section. -/
theorem mixedSigma_halts {A : Type u} (x : FreeArray 2 A) (hx : ¬ MixedWide x.val) :
    ∃ n, ¬ MixedLive (mixedSigma^[n] x) := by
  by_contra! h
  have grow (n : ℕ) :
      2*mixedEastCount x n+n ≤ 2*mixedRadius (mixedSigma^[n] x)+3*bridgeWeight (mixedSigma^[n] x) := by
    induction n with
    | zero => simp [mixedEastCount]
    | succ n ih =>
      have hr := mixedSigma_rank_growth (mixedSigma^[n] x) (h n)
      rw [← Function.iterate_succ_apply' mixedSigma n x] at hr
      change 2*(mixedEastCount x n+eastWeight (mixedSigma^[n] x))+(n+1) ≤
        2*mixedRadius (mixedSigma^[n+1] x)+3*bridgeWeight (mixedSigma^[n+1] x)
      simp only [Nat.succ_eq_add_one] at hr ⊢
      omega
  apply hx (mixedRadius_diag_escapes x (fun M => ⟨2*M+4,fun n hn => ?_⟩))
  let k := mixedEastCount x n
  have hk : k ≤ n := mixedEastCount_le x n
  have he : mixedVertical k (mixedSigma^[n] x) = mixedDiagonal n x := by
    rw [mixedSigma_iterate_crop]
    unfold mixedVertical mixedDiagonal
    rw [mixedCrop_add,mixedSite_add,zero_add,Nat.add_sub_of_le hk]
  have hr := mixedRadius_le_crop (mixedSigma^[n] x) (mixedSite 0 k)
  change mixedRadius (mixedSigma^[n] x) ≤ mixedRadius (mixedVertical k (mixedSigma^[n] x)) + 0+k at hr
  rw [he] at hr
  have hg := grow n
  have hw (z : FreeArray 2 A) : bridgeWeight z ≤ 1 := by
    classical
    by_cases hz : MixedBad z <;> simp [bridgeWeight,hz]
  have hW := hw (mixedSigma^[n] x)
  change 2*k+n ≤ _ at hg
  change M < mixedRadius (mixedDiagonal n x)
  omega

theorem mixedHorizontal_exits {A : Type u} (x : FreeArray 2 A) (hx : ¬ MixedWide x.val) :
    ∃ n, ¬ MixedBad (mixedHorizontal n x) := by
  classical
  by_contra! h
  have he (n : ℕ) : mixedSigma^[n] x = mixedHorizontal n x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,mixedHorizontal_succ]
      simp [mixedSigma,h n]
  obtain ⟨n,hn⟩ := mixedSigma_halts x hx
  exact hn (Or.inl (he n ▸ h n))

end HypersmoothCounterexamples.Comparisons
