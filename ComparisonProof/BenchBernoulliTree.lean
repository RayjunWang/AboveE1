import ComparisonProof.BenchFreeCones
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false

open Set Function SimpleGraph

namespace HypersmoothCounterexamples.Comparisons.BernoulliWitness

theorem letterGroup_ne_one (a : Letter) : letterGroup a ≠ 1 := by
  intro h
  have h' := congrArg FreeGroup.toWord h
  rw [letterGroup_eq_mk, FreeGroup.toWord_mk] at h'
  simp at h'

private def cayley : SimpleGraph Group where
  Adj g h := ∃ a : Letter, letterGroup a * g = h
  symm := by
    rintro g h ⟨a,rfl⟩
    exact ⟨reverseLetter a, by rw [letterGroup_reverse, inv_mul_cancel_left]⟩
  loopless := ⟨fun g ⟨a,ha⟩ => letterGroup_ne_one a
    (mul_right_cancel (ha.trans (one_mul g).symm))⟩

private theorem downward {g : Group} {a : Letter}
    (h : (letterGroup a * g).toWord.length ≤ g.toWord.length) :
    g.toWord.head? = some (reverseLetter a) := by
  rw [toWord_letter_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord] at h
  cases hw : g.toWord with
  | nil => simp [hw] at h
  | cons b L =>
    by_cases hb : b = reverseLetter a
    · simp [hb]
    · have hcancel : ¬ (a.1 = b.1 ∧ a.2 = !b.2) := fun h => hb ((cancellation_iff_reverse a b).mp h)
      simp [hw,hcancel] at h

private theorem cayley_downward_unique {g h k : Group}
    (h₁ : cayley.Adj g h) (h₂ : cayley.Adj g k)
    (hh : h.toWord.length ≤ g.toWord.length) (hk : k.toWord.length ≤ g.toWord.length) : h = k := by
  obtain ⟨a,rfl⟩ := h₁
  obtain ⟨b,rfl⟩ := h₂
  have hab := Option.some.inj ((downward hh).symm.trans (downward hk))
  have hInv : Function.Involutive reverseLetter := by
    rintro ⟨i,z⟩
    cases z <;> rfl
  rw [hInv.injective hab]

private theorem cayley_acyclic : cayley.IsAcyclic := by
  classical
  intro x c hc
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image c.support.toFinset
    (fun g : Group => g.toWord.length) ⟨x,List.mem_toFinset.mpr c.start_mem_support⟩
  have hm := List.mem_toFinset.mp hv
  let r := c.rotate v hm
  have hrc : r.IsCycle := hc.rotate hm
  have hAdj₁ := r.adj_snd hrc.not_nil
  have hAdj₂ := (r.adj_penultimate hrc.not_nil).symm
  have hS : r.snd ∈ r.support := r.getVert_mem_support 1
  have hP : r.penultimate ∈ r.support := r.getVert_mem_support (r.length - 1)
  have hm' {z : Group} (hz : z ∈ r.support) : z.toWord.length ≤ v.toWord.length :=
    hmax z (List.mem_toFinset.mpr ((c.mem_support_rotate_iff v hm).mp hz))
  exact hrc.snd_ne_penultimate (cayley_downward_unique hAdj₁ hAdj₂ (hm' hS) (hm' hP))

def treeGraph : SimpleGraph X where
  Adj x y := ∃ a : Letter, letterGroup a • x = y
  symm := by
    rintro x y ⟨a,rfl⟩
    exact ⟨reverseLetter a, by rw [letterGroup_reverse, inv_smul_smul]⟩
  loopless := ⟨fun x ⟨a,ha⟩ => letterGroup_ne_one a (smul_free _ _ ha)⟩

theorem treeGraph_measurable : MeasurableSet {p : X × X | treeGraph.Adj p.1 p.2} := by
  change MeasurableSet {p : X × X | ∃ a : Letter, letterGroup a • p.1 = p.2}
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun ((smul_measurable (letterGroup a)).comp measurable_fst) measurable_snd

theorem treeGraph_reachable (x y : X) : Orbit x y ↔ treeGraph.Reachable x y := by
  constructor
  · rintro ⟨g,rfl⟩
    have reach (g : Group) : ∀ z : X, treeGraph.Reachable z (g • z) := by
      induction g using FreeGroup.induction_on with
      | C1 => intro z; rw [one_smul]
      | of i =>
        intro z
        exact (show treeGraph.Adj z ((FreeGroup.of i) • z) from ⟨(i,true),rfl⟩).reachable
      | inv_of i _ =>
        intro z
        exact (show treeGraph.Adj z (((FreeGroup.of i)⁻¹) • z) from ⟨(i,false),rfl⟩).reachable
      | mul g h hg hh =>
        intro z
        simpa only [mul_smul] using (hh z).trans (hg (h • z))
    exact reach g x
  · rintro ⟨w⟩
    induction w with
    | nil => exact orbit_equivalence.refl _
    | cons h _ ih =>
      obtain ⟨a,ha⟩ := h
      exact orbit_equivalence.trans ⟨letterGroup a,ha⟩ ih

theorem smul_orbit_injective (x : X) : Injective (fun g : Group => g • x) := by
  intro g h he
  change g • x = h • x at he
  have ht : (h⁻¹*g) • x = x := by rw [mul_smul,he,inv_smul_smul]
  have hh := smul_free _ _ ht
  exact (inv_mul_eq_one.mp hh).symm

theorem treeGraph_acyclic : treeGraph.IsAcyclic := by
  classical
  intro x w hw
  let S := {y | Orbit x y}
  have hs (y : X) (hy : y ∈ w.support) : y ∈ S :=
    (treeGraph_reachable x y).mpr ⟨w.takeUntil y hy⟩
  let w' := w.induce S hs
  have hw' : w'.IsCycle := by
    let inc := SimpleGraph.Embedding.induce (G := treeGraph) S
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := inc.toHom) (p := w')
      inc.injective).mp
    change ((w.induce S hs).map (SimpleGraph.Embedding.induce (G := treeGraph) S).toHom).IsCycle
    rw [SimpleGraph.Walk.map_induce]
    exact hw
  let code (y : S) : Group := y.property.choose
  have hSpec (y : S) : code y • x = y.val := y.property.choose_spec
  have hInj : Injective code := by
    intro y z he
    exact Subtype.ext ((hSpec y).symm.trans ((congrArg (fun g => g • x) he).trans (hSpec z)))
  let hom : treeGraph.induce S →g cayley :=
    { toFun := code
      map_rel' := by
        rintro y z ⟨a,ha⟩
        refine ⟨a, smul_orbit_injective x ?_⟩
        change (letterGroup a * code y) • x = code z • x
        rw [mul_smul,hSpec,hSpec]
        exact ha }
  exact cayley_acyclic (w'.map hom) (hw'.map hInj)

theorem orbit_treeable : IsBorelTreeable Orbit :=
  ⟨treeGraph,treeGraph_measurable,treeGraph_acyclic,treeGraph_reachable⟩

end HypersmoothCounterexamples.Comparisons.BernoulliWitness
