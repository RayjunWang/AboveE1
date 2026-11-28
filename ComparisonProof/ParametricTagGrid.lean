import ComparisonProof.ParametricTagBoxes

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev TagGridAddress (n : ℕ) := Fin n → Bool

def SameTagAddress {n : ℕ} (m : ℕ) (a b : TagGridAddress n) : Prop :=
  ∀ i : Fin n, bitSchedule i.val = m → a i = b i

theorem SameTagAddress.refl {n : ℕ} (m : ℕ) (a : TagGridAddress n) : SameTagAddress m a a :=
  fun _ _ => rfl

theorem SameTagAddress.symm {n m : ℕ} {a b : TagGridAddress n} (h : SameTagAddress m a b) :
    SameTagAddress m b a := fun i hi => (h i hi).symm

theorem SameTagAddress.trans {n m : ℕ} {a b c : TagGridAddress n}
    (h : SameTagAddress m a b) (h' : SameTagAddress m b c) : SameTagAddress m a c :=
  fun i hi => (h i hi).trans (h' i hi)

/-- Pieces of a finite grid of independent Cantor cylinders. Each coordinate
depends only on the splitting choices made at that coordinate. -/
structure TagGrid (n : ℕ) where
  box : TagGridAddress n → TagRectangle
  coherent : ∀ m a b, SameTagAddress m a b → (box a).embed m = (box b).embed m
  separates : ∀ m a b, ¬ SameTagAddress m a b →
    Disjoint (Set.range ((box a).embed m)) (Set.range ((box b).embed m))

def TagGrid.coordinateRefines {n : ℕ} (Q P : TagGrid n) : Prop :=
  ∀ a m, Set.range ((Q.box a).embed m) ⊆ Set.range ((P.box a).embed m)

def TagGrid.start (P : TagRectangle) : TagGrid 0 where
  box _ := P
  coherent _ _ _ _ := rfl
  separates _ _ _ h := (h (fun i => i.elim0)).elim

noncomputable def TagGrid.replace {n : ℕ} (P : TagGrid n) (a : TagGridAddress n) (T : TagRectangle)
    (hT : ∀ m, Set.range (T.embed m) ⊆ Set.range ((P.box a).embed m)) : TagGrid n := by
  classical
  let e (b : TagGridAddress n) (m : ℕ) :=
    if SameTagAddress m a b then T.embed m else (P.box b).embed m
  have proof (b : TagGridAddress n) (m : ℕ) : Topology.IsEmbedding (e b m) := by
    by_cases h : SameTagAddress m a b
    · simpa [e, h] using T.embedding m
    · simpa [e, h] using (P.box b).embedding m
  have sub (b : TagGridAddress n) (m : ℕ) : Set.range (e b m) ⊆ Set.range ((P.box b).embed m) := by
    by_cases h : SameTagAddress m a b
    · simpa [e, h, ← P.coherent m a b h] using hT m
    · simp [e, h]
  refine ⟨fun b => ⟨e b, proof b⟩, ?_, ?_⟩
  · intro m b c h
    have hab : SameTagAddress m a b ↔ SameTagAddress m a c :=
      ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
    by_cases h' : SameTagAddress m a b
    · simp [e, h', hab.mp h']
    · simp [e, h', mt hab.mpr h', P.coherent m b c h]
  · intro m b c h
    exact (P.separates m b c h).mono (sub b m) (sub c m)

theorem TagGrid.replace_refines {n : ℕ} (P : TagGrid n) (a : TagGridAddress n) (T : TagRectangle)
    (hT : ∀ m, Set.range (T.embed m) ⊆ Set.range ((P.box a).embed m)) :
    (P.replace a T hT).coordinateRefines P := by
  classical
  intro b m
  change Set.range (if SameTagAddress m a b then T.embed m else (P.box b).embed m) ⊆ _
  by_cases h : SameTagAddress m a b
  · simpa [h, ← P.coherent m a b h] using hT m
  · simp [h]

theorem TagGrid.replace_box {n : ℕ} (P : TagGrid n) (a : TagGridAddress n) (T : TagRectangle)
    (hT : ∀ m, Set.range (T.embed m) ⊆ Set.range ((P.box a).embed m)) :
    (P.replace a T hT).box a = T := by
  classical
  apply TagRectangle.ext_embed
  funext m
  simp only [TagGrid.replace, if_pos (SameTagAddress.refl m a)]

theorem TagGrid.carrier_subset_of_refines {n : ℕ} {P Q : TagGrid n}
    (h : Q.coordinateRefines P) (a : TagGridAddress n) : (Q.box a).carrier ⊆ (P.box a).carrier :=
  fun _ hx m => h a m (hx m)

def previousTagAddress {n : ℕ} (a : TagGridAddress (n + 1)) : TagGridAddress n :=
  fun i => a i.castSucc

noncomputable def patchCantor (f : Cantor → Cantor) (h : Topology.IsEmbedding f)
    (n : ℕ) : Bool → Cantor → Cantor := (splitCantorEmbedding h n).choose

theorem patchCantor_spec (f : Cantor → Cantor) (h : Topology.IsEmbedding f) (n : ℕ) :
    (∀ b, Topology.IsEmbedding (patchCantor f h n b)) ∧
    (∀ b, Set.range (patchCantor f h n b) ⊆ Set.range f) ∧
    Disjoint (Set.range (patchCantor f h n false)) (Set.range (patchCantor f h n true)) ∧
    ∀ b x y i, i < n → patchCantor f h n b x i = patchCantor f h n b y i :=
  (splitCantorEmbedding h n).choose_spec

theorem patchCantor_congr {f g : Cantor → Cantor} (hf : Topology.IsEmbedding f)
    (hg : Topology.IsEmbedding g) (n : ℕ) (eq : f = g) : patchCantor f hf n = patchCantor g hg n := by
  subst g
  rfl

noncomputable def TagGrid.split {n : ℕ} (P : TagGrid n) : TagGrid (n + 1) := by
  classical
  let e (a : TagGridAddress (n + 1)) (m : ℕ) :=
    if m = bitSchedule n then
      patchCantor ((P.box (previousTagAddress a)).embed m) ((P.box (previousTagAddress a)).embedding m) (n + 1)
        (a (Fin.last n))
    else (P.box (previousTagAddress a)).embed m
  have hE (a : TagGridAddress (n + 1)) (m : ℕ) : Topology.IsEmbedding (e a m) := by
    by_cases he : m = bitSchedule n
    · simpa only [e, if_pos he] using (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) _).1 _
    · simpa only [e, if_neg he] using (P.box (previousTagAddress a)).embedding m
  have hS (a : TagGridAddress (n + 1)) (m : ℕ) : Set.range (e a m) ⊆
      Set.range ((P.box (previousTagAddress a)).embed m) := by
    by_cases he : m = bitSchedule n
    · simpa only [e, if_pos he] using (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) _).2.1 _
    · simp only [e, if_neg he, Set.Subset.rfl]
  refine ⟨fun a => ⟨e a, hE a⟩, ?_, ?_⟩
  · intro m a b h
    have prev : SameTagAddress m (previousTagAddress a) (previousTagAddress b) :=
      fun i hi => h i.castSucc hi
    have same := P.coherent m _ _ prev
    by_cases he : m = bitSchedule n
    · have last := h (Fin.last n) he.symm
      simp only [e, if_pos he, last]
      exact congrFun (patchCantor_congr _ _ _ same) (b (Fin.last n))
    · simpa only [e, if_neg he] using same
  · intro m a b h
    by_cases prev : SameTagAddress m (previousTagAddress a) (previousTagAddress b)
    · have mismatch : bitSchedule n = m ∧ a (Fin.last n) ≠ b (Fin.last n) := by
        by_contra! hc
        apply h
        intro i hi
        induction i using Fin.lastCases with
        | last => exact hc hi
        | cast i => exact prev i hi
      have same := P.coherent m _ _ prev
      have samePatch : patchCantor ((P.box (previousTagAddress a)).embed m)
          ((P.box (previousTagAddress a)).embedding m) (n + 1) =
          patchCantor ((P.box (previousTagAddress b)).embed m)
            ((P.box (previousTagAddress b)).embedding m) (n + 1) := patchCantor_congr _ _ _ same
      have spec := (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) (n + 1)).2.2.1
      simp only [e, if_pos mismatch.1.symm, ← samePatch]
      cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n) <;> simp_all [disjoint_comm]
    · exact (P.separates m _ _ prev).mono (hS a m) (hS b m)

theorem TagGrid.split_refines {n : ℕ} (P : TagGrid n) (a : TagGridAddress (n + 1)) (m : ℕ) :
    Set.range ((P.split.box a).embed m) ⊆ Set.range ((P.box (previousTagAddress a)).embed m) := by
  classical
  by_cases e : m = bitSchedule n
  · simpa only [TagGrid.split, if_pos e] using
      (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) _).2.1 (a (Fin.last n))
  · simp only [TagGrid.split, if_neg e, Set.Subset.rfl]

theorem TagGrid.split_decides {n : ℕ} (P : TagGrid n) (a : TagGridAddress (n + 1))
    {x y : Cantor} (hx : x ∈ Set.range ((P.split.box a).embed (bitSchedule n)))
    (hy : y ∈ Set.range ((P.split.box a).embed (bitSchedule n))) (i : ℕ) (hi : i < n + 1) : x i = y i := by
  classical
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  simpa only [TagGrid.split, if_pos rfl] using
    (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding (bitSchedule n)) (n + 1)).2.2.2
      (a (Fin.last n)) x y i hi

end HypersmoothCounterexamples.Comparisons
