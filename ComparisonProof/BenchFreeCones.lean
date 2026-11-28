import ComparisonProof.BenchFreeBernoulli
import Mathlib.GroupTheory.FreeGroup.Reduce

set_option autoImplicit false

open Set Filter Topology
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons.BernoulliWitness

def cone (a : Letter) : Set Group := {g | g.toWord.head? = some a}

lemma letterGroup_eq_mk (a : Letter) : letterGroup a = FreeGroup.mk [a] := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [letterGroup, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

lemma toWord_letter_mul (a : Letter) (g : Group) :
    (letterGroup a * g).toWord = FreeGroup.reduce (a :: g.toWord) := by
  rw [letterGroup_eq_mk, ← FreeGroup.mk_toWord (x := g), FreeGroup.mul_mk, FreeGroup.toWord_mk]
  simp only [List.singleton_append, FreeGroup.toWord_mk, FreeGroup.reduce_toWord]

lemma cancellation_iff_reverse (a b : Letter) :
    (a.1 = b.1 ∧ a.2 = !b.2) ↔ b = reverseLetter a := by
  rcases a with ⟨i, ab⟩
  rcases b with ⟨j, bb⟩
  cases ab <;> cases bb <;> simp [reverseLetter, Prod.ext_iff, eq_comm]

lemma not_reduced_reverse_cons (a : Letter) (L : List Letter) :
    ¬ FreeGroup.IsReduced (reverseLetter a :: a :: L) := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [reverseLetter, FreeGroup.isReduced_cons_cons]

theorem cone_letter_mul_iff (a : Letter) (g : Group) :
    letterGroup a * g ∈ cone a ↔ g ∉ cone (reverseLetter a) := by
  unfold cone
  simp only [mem_setOf_eq]
  rw [toWord_letter_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases hw : g.toWord with
  | nil => simp
  | cons b L =>
      change (if a.1 = b.1 ∧ a.2 = !b.2 then L else a :: b :: L).head? = some a ↔
        (some b : Option Letter) ≠ some (reverseLetter a)
      by_cases hb : b = reverseLetter a
      · rw [if_pos ((cancellation_iff_reverse a b).mpr hb)]
        simp only [hb, ne_eq, not_true_eq_false, iff_false]
        intro hhead
        have hred : FreeGroup.IsReduced (b :: L) := by
          rw [← hw]
          exact FreeGroup.isReduced_toWord
        cases L with
        | nil => simp at hhead
        | cons c tail =>
            have hca : c = a := Option.some.inj hhead
            subst c
            rw [hb] at hred
            exact not_reduced_reverse_cons a tail hred
      · have hc : ¬ (a.1 = b.1 ∧ a.2 = !b.2) :=
          fun h => hb ((cancellation_iff_reverse a b).mp h)
        simp only [if_neg hc, List.head?_cons, true_iff, ne_eq, Option.some.injEq]
        exact hb

theorem cone_preimage_left (a : Letter) :
    (fun g : Group => letterGroup a * g) ⁻¹' cone a = (cone (reverseLetter a))ᶜ := by
  ext g
  exact cone_letter_mul_iff a g

theorem cone_disjoint {a b : Letter} (hab : a ≠ b) : Disjoint (cone a) (cone b) := by
  rw [Set.disjoint_left]
  intro g ha hb
  exact hab (Option.some.inj (ha.symm.trans hb))


/-- The two generator cones obstruct approximate invariance of finitely
additive probability masses, already on four disjoint subsets. -/
theorem no_approximately_invariant_mass (mass : ℕ → Set Group → ℝ)
    (hTotal : ∀ n, mass n univ = 1) (hPos : ∀ n S, 0 ≤ mass n S)
    (hAdd : ∀ n (S T : Set Group), Disjoint S T → mass n (S ∪ T) = mass n S + mass n T)
    (hInv : ∀ a : Letter, Tendsto (fun n =>
      mass n ((fun g : Group => letterGroup a * g) ⁻¹' cone a) - mass n (cone a)) atTop (𝓝 0)) :
    False := by
  have hComp (n : ℕ) (S : Set Group) : mass n Sᶜ = 1 - mass n S := by
    have h := hAdd n S Sᶜ disjoint_compl_right
    rw [union_compl_self, hTotal n] at h
    linarith
  have hLim (a : Letter) : Tendsto (fun n => mass n (cone a) + mass n (cone (reverseLetter a)))
      atTop (𝓝 1) := by
    have heq (n : ℕ) : mass n (cone a) + mass n (cone (reverseLetter a)) =
        1 - (mass n ((fun g : Group => letterGroup a * g) ⁻¹' cone a) - mass n (cone a)) := by
      rw [cone_preimage_left, hComp]
      ring
    simpa only [sub_zero, heq] using (tendsto_const_nhds.sub (hInv a))
  let a : Letter := (0,true)
  let b : Letter := (1,true)
  let C := cone a ∪ cone (reverseLetter a)
  let D := cone b ∪ cone (reverseLetter b)
  have ha : Disjoint (cone a) (cone (reverseLetter a)) := cone_disjoint (by decide)
  have hb : Disjoint (cone b) (cone (reverseLetter b)) := cone_disjoint (by decide)
  have hd : Disjoint C D := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) (hy | hy)
    · exact (Set.disjoint_left.mp (cone_disjoint (a := a) (b := b) (by decide))) hx hy
    · exact (Set.disjoint_left.mp (cone_disjoint (a := a) (b := reverseLetter b) (by decide))) hx hy
    · exact (Set.disjoint_left.mp (cone_disjoint (a := reverseLetter a) (b := b) (by decide))) hx hy
    · exact (Set.disjoint_left.mp (cone_disjoint (a := reverseLetter a) (b := reverseLetter b) (by decide))) hx hy
  have hBound (n : ℕ) : mass n (cone a) + mass n (cone (reverseLetter a)) +
      (mass n (cone b) + mass n (cone (reverseLetter b))) ≤ 1 := by
    rw [← hAdd n _ _ ha, ← hAdd n _ _ hb, ← hAdd n C D hd]
    have h := hComp n (C ∪ D)
    linarith [hPos n (C ∪ D)ᶜ]
  have h := le_of_tendsto ((hLim a).add (hLim b)) (Filter.Eventually.of_forall hBound)
  norm_num at h

end HypersmoothCounterexamples.Comparisons.BernoulliWitness

