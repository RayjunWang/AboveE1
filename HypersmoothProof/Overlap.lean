import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace HypersmoothCounterexamples

abbrev IncreasingWord (I : Finset ℕ) (r : ℕ) :=
  {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i ∈ I}

def Overlap {I : Finset ℕ} {r : ℕ} (u v : IncreasingWord I r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

namespace OverlapProof

def oriented {V : Type*} (R : V → V → Prop) (b : Bool) (x y : V) : Prop :=
  if b then R x y else R y x

inductive Walk {V : Type*} (R : V → V → Prop) : List Bool → V → V → Prop
  | nil (x : V) : Walk R [] x x
  | cons {b : Bool} {s : List Bool} {x y z : V} :
      oriented R b x y → Walk R s y z → Walk R (b :: s) x z

variable {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}

theorem Walk.append {s t : List Bool} {x y z : V} (h : Walk R s x y)
    (k : Walk R t y z) : Walk R (s ++ t) x z := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

def inverse (s : List Bool) : List Bool := s.reverse.map (! ·)

theorem Walk.reverse {s : List Bool} {x y : V} (h : Walk R s x y) :
    Walk R (inverse s) y x := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    simp only [inverse, List.reverse_cons, List.map_append, List.map_singleton]
    apply ih.append
    exact .cons (by cases b <;> simpa [oriented] using he) (.nil x)

theorem Walk.map {s : List Bool} {x y : V} (h : Walk R s x y) (f : V → W)
    (hf : ∀ a b, R a b → S (f a) (f b)) : Walk S s (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    apply Walk.cons _ ih
    cases b <;> exact hf _ _ he

theorem Walk.finiteSupport {s : List Bool} {x y : V} (h : Walk R s x y) :
    ∃ (P : Finset V) (hx : x ∈ P) (hy : y ∈ P),
      Walk (fun a b : P => R a.val b.val) s ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  induction h with
  | nil x =>
    exact ⟨{x},by simp,by simp,.nil _⟩
  | @cons b s x y z he h ih =>
    obtain ⟨P,hy,hz,hP⟩ := ih
    let Q := insert x P
    have incl : P ⊆ Q := Finset.subset_insert x P
    let f : P → Q := fun u => ⟨u.val,incl u.property⟩
    have hx : x ∈ Q := Finset.mem_insert_self x P
    have he' : oriented (fun a b : Q => R a.val b.val) b ⟨x,hx⟩ (f ⟨y,hy⟩) := by
      cases b <;> exact he
    exact ⟨Q,hx,incl hz,.cons he' (hP.map f (fun _ _ h => h))⟩

theorem Walk.eq_of_nil {x y : V} (h : Walk R [] x y) : x = y := by
  cases h
  rfl

theorem Walk.exists_middle {b : Bool} {s : List Bool} {x y : V}
    (h : Walk R (b :: s) x y) : ∃ z, oriented R b x z ∧ Walk R s z y := by
  cases h with
  | cons he hw => exact ⟨_,he,hw⟩

def copies (s : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => s ++ copies s n

theorem Walk.repeat {s : List Bool} {x : V} (h : Walk R s x x) (n : ℕ) :
    Walk R (copies s n) x x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact h.append ih

def step (b : Bool) : ℤ := if b then 1 else -1
def total (s : List Bool) : ℤ := (s.map step).sum

theorem total_append (s t : List Bool) : total (s ++ t) = total s + total t := by
  simp [total, List.sum_append]

theorem total_inverse (s : List Bool) : total (inverse s) = -total s := by
  induction s with
  | nil => simp [total, inverse]
  | cons b s ih =>
    have he : inverse (b :: s) = inverse s ++ [!b] := by simp [inverse]
    rw [he, total_append, ih]
    cases b <;> simp [total,step]

theorem total_copies (s : List Bool) (n : ℕ) : total (copies s n) = n * total s := by
  induction n with
  | zero => simp [copies,total]
  | succ n ih => simp [copies,total_append,ih,Int.natCast_succ,Int.add_mul,Int.add_comm]

theorem total_mod_two (s : List Bool) : total s % 2 = (s.length : ℤ) % 2 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (step b + total s) % 2 = ((s.length : ℤ) + 1) % 2
    cases b <;> simp [step] <;> omega

def extendSigns (s : List Bool) (r : ℕ) : List Bool :=
  copies s (r+1) ++ copies (inverse s) r

theorem total_extendSigns (s : List Bool) (r : ℕ) (hs : total s = 1) :
    total (extendSigns s r) = 1 := by
  simp [extendSigns,total_append,total_copies,total_inverse,hs]

def schedule (r : ℕ → ℕ) : ℕ → List Bool
  | 0 => [true]
  | n+1 => extendSigns (schedule r n) (r n)

theorem total_schedule (r : ℕ → ℕ) (n : ℕ) : total (schedule r n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact total_extendSigns _ _ ih

theorem Walk.extend {s : List Bool} {x : V} (h : Walk R s x x) (r : ℕ) :
    Walk R (extendSigns s r) x x :=
  (h.repeat (r+1)).append (h.reverse.repeat r)

theorem Walk.later (r : ℕ → ℕ) {j m : ℕ} (hjm : j ≤ m) {x : V}
    (h : Walk R (schedule r j) x x) : Walk R (schedule r m) x x := by
  induction hjm with
  | refl => exact h
  | @step n _ ih => exact ih.extend (r n)

abbrev IntWord (r : ℕ) := {u : Fin r → ℤ // StrictMono u}

def intOverlap {r : ℕ} (u v : IntWord r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

def window {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) : IntWord r :=
  ⟨fun i => L (p + i.val), fun i j hij => hL (by
    have hi : i.val < j.val := hij
    omega)⟩

theorem window_succ {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) :
    intOverlap (window (r := r) L hL p) (window L hL (p+1)) := by
  constructor
  · intro i j hij
    change L (p + j.val) = L (p + 1 + i.val)
    congr 1
    omega
  · intro i _
    apply hL
    change p + (i.val : ℤ) < p + 1 + i.val
    omega

theorem window_walk {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (s : List Bool) (p : ℤ) :
    Walk (intOverlap (r := r)) s (window L hL p) (window L hL (p + total s)) := by
  induction s generalizing p with
  | nil => simpa [total] using Walk.nil (R := intOverlap) (window (r := r) L hL p)
  | cons b s ih =>
    have he : oriented (intOverlap (r := r)) b (window L hL p) (window L hL (p+step b)) := by
      cases b
      · simpa [oriented,step] using (window_succ (r := r) L hL (p-1))
      · simpa [oriented,step] using (window_succ (r := r) L hL p)
    have hsum : p + step b + total s = p + total (b :: s) := by simp [total]; omega
    rw [← hsum]
    exact Walk.cons he (ih (p+step b))

def shiftedLetters (r : ℕ) (z : ℤ) : ℤ := if z < (r : ℤ)+1 then z-1 else z

theorem strictMono_shiftedLetters (r : ℕ) : StrictMono (shiftedLetters r) := by
  intro x y hxy
  unfold shiftedLetters
  split <;> split <;> omega

theorem new_int_walk (s : List Bool) (r : ℕ) (hs : total s = 1) :
    ∃ x : IntWord r, Walk intOverlap (extendSigns s r) x x := by
  let start : IntWord r := window id strictMono_id 0
  let L := shiftedLetters r
  let hL := strictMono_shiftedLetters r
  have hp : (0 : ℤ) + total (copies s (r+1)) = (r : ℤ)+1 := by simp [total_copies,hs]
  have hq : (r : ℤ)+1 + total (copies (inverse s) r) = 1 := by
    simp [total_copies,total_inverse,hs]
  have switch : window (r := r) id strictMono_id ((r:ℤ)+1) = window L hL ((r:ℤ)+1) := by
    apply Subtype.ext
    funext i
    change (r : ℤ)+1 + i.val = shiftedLetters r ((r : ℤ)+1+i.val)
    unfold shiftedLetters
    rw [if_neg (by omega)]
  have finish : window (r := r) L hL 1 = start := by
    apply Subtype.ext
    funext i
    change shiftedLetters r (1+i.val) = (0:ℤ)+i.val
    unfold shiftedLetters
    rw [if_pos (by have := i.isLt; omega)]
    omega
  have h₁ := window_walk (r := r) id strictMono_id (copies s (r+1)) 0
  have h₂ := window_walk (r := r) L hL (copies (inverse s) r) ((r:ℤ)+1)
  rw [hp,switch] at h₁
  rw [hq,finish] at h₂
  exact ⟨start,h₁.append h₂⟩

theorem increasing_in_reservoir (L : Set ℕ) (hL : L.Infinite) (bound : ℕ) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ n, e n ∈ L ∧ bound < e n := by
  classical
  choose next hn hlt using hL.exists_gt
  let e : ℕ → ℕ := fun n => (next^[n+1]) bound
  have estep (n : ℕ) : e (n+1) = next (e n) := by simp [e, Function.iterate_succ_apply']
  have hmono : StrictMono e := strictMono_nat_of_lt_succ (fun n => by rw [estep]; exact hlt _)
  refine ⟨e,hmono,fun n => ⟨?_,(hlt bound).trans_le (hmono.monotone (Nat.zero_le n))⟩⟩
  simpa [e, Function.iterate_succ_apply'] using hn ((next^[n]) bound)

theorem new_finite_walk (s : List Bool) (r bound : ℕ) (hs : total s = 1) (hr : 0 < r)
    (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : Finset ℕ, (∀ i ∈ I, i ∈ L ∧ bound < i) ∧
      ∃ x : IncreasingWord I r, Walk Overlap (extendSigns s r) x x := by
  classical
  obtain ⟨start,h⟩ := new_int_walk s r hs
  obtain ⟨P,hx,_,hw⟩ := h.finiteSupport
  let letters : Finset ℤ := P.biUnion (fun a => Finset.univ.image a.val)
  have in_letters (a : P) (i : Fin r) : a.val.val i ∈ letters :=
    Finset.mem_biUnion.mpr ⟨a.val,a.property,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hletters : letters.Nonempty := ⟨start.val ⟨0,hr⟩,in_letters ⟨start,hx⟩ ⟨0,hr⟩⟩
  let lo := letters.min' hletters
  obtain ⟨e,he,hE⟩ := increasing_in_reservoir L hL bound
  let φ (z : ℤ) := e (z-lo).toNat
  let I := letters.image φ
  have hφ {z w : ℤ} (hz : z ∈ letters) (hlt : z < w) : φ z < φ w := by
    have hlo : lo ≤ z := letters.min'_le z hz
    apply he
    omega
  let f (a : P) : IncreasingWord I r :=
    ⟨fun i => φ (a.val.val i),fun i j hij => hφ (in_letters a i) (a.val.property hij),
      fun i => Finset.mem_image_of_mem _ (in_letters a i)⟩
  refine ⟨I, ?_,f ⟨start,hx⟩,hw.map f ?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact hE _
  · intro a b hab
    exact ⟨fun i j hij => congrArg φ (hab.1 i j hij),
      fun i hi => hφ (in_letters a i) (hab.2 i hi)⟩

theorem exists_factor_walks (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      ∀ j, ∃ x : IncreasingWord (I j) (r j), Walk Overlap (schedule r (j+1)) x x := by
  classical
  have choices (j b : ℕ) := new_finite_walk (schedule r j) (r j) b (total_schedule r j) (hr j) L hL
  choose A hA roots walks using choices
  have ane (j b : ℕ) : (A j b).Nonempty :=
    ⟨(roots j b).val ⟨0,hr j⟩,(roots j b).property.2 ⟨0,hr j⟩⟩
  let bound : ℕ → ℕ := Nat.rec 0 (fun j b => (A j b).max' (ane j b))
  let I j := A j (bound j)
  have hupper {j i : ℕ} (h : i ∈ I j) : i ≤ bound (j+1) := (I j).le_max' i h
  have hbound (j : ℕ) : bound j < bound (j+1) :=
    (hA j (bound j) _ ((I j).max'_mem (ane j (bound j)))).2
  refine ⟨I,fun j _ hi => (hA j (bound j) _ hi).1, ?_,fun j => ⟨roots j (bound j),walks j (bound j)⟩⟩
  intro j k hjk i hi i' hi'
  exact ((hupper hi).trans ((strictMono_nat_of_lt_succ hbound).monotone hjk)).trans_lt
    (hA k (bound k) _ hi').2

theorem Walk.pi {J : Type*} {X : J → Type*} {R : ∀ j, X j → X j → Prop}
    {s : List Bool} {x y : ∀ j, X j} (h : ∀ j, Walk (R j) s (x j) (y j)) :
    Walk (fun a b => ∀ j, R j (a j) (b j)) s x y := by
  classical
  induction s generalizing x y with
  | nil =>
    have hxy : x = y := funext (fun j => (h j).eq_of_nil)
    subst y
    exact .nil _
  | cons b s ih =>
    have h' (j : J) : ∃ z : X j, oriented (R j) b (x j) z ∧ Walk (R j) s z (y j) :=
      (h j).exists_middle
    choose z he hw using h'
    apply Walk.cons ?_ (ih hw)
    cases b <;> exact he

theorem Walk.color_mod {s : List Bool} {x y : V} (walk : Walk R s x y)
    (c : V → Bool) (h : ∀ a b, R a b → c a ≠ c b) :
    ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 =
      (if c y then (1 : ℤ) else 0) % 2 := by
  induction walk with
  | nil => simp
  | @cons b s x y z he hw ih =>
    have hd : c x ≠ c y := by
      cases b
      · exact (h _ _ he).symm
      · exact h _ _ he
    change ((if c x then (1 : ℤ) else 0) + ((s.length : ℤ)+1)) % 2 = _
    change ((if c y then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at ih
    cases hx : c x <;> cases hy : c y <;> simp [hx,hy] at hd ih ⊢ <;> omega

theorem Walk.monochromatic {s : List Bool} {x : V} (walk : Walk R s x x)
    (hs : total s = 1) (c : V → Bool) : ∃ a b, R a b ∧ c a = c b := by
  classical
  by_contra! h
  have hpar := total_mod_two s
  rw [hs] at hpar
  have hh := walk.color_mod c h
  change ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at hh
  cases hx : c x <;> simp [hx] at hh <;> omega

end OverlapProof

open OverlapProof in
/-- Ordered finite alphabets with monochromatic synchronized overlap edges. -/
theorem exists_overlap_alphabets (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ)
    (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      (∀ j, Nonempty (IncreasingWord (I j) (r j))) ∧
      ∀ m : ℕ, 0 < m → ∀ c : (∀ j : Fin m, IncreasingWord (I j.val) (r j.val)) → Bool,
        ∃ u v, (∀ j, Overlap (u j) (v j)) ∧ c u = c v := by
  classical
  obtain ⟨I,hL,horder,hwalks⟩ := exists_factor_walks r hr L hL
  choose x hx using hwalks
  refine ⟨I,hL,horder,fun j => ⟨x j⟩,fun m _ c => ?_⟩
  have h (j : Fin m) := (hx j.val).later r (Nat.succ_le_of_lt j.isLt)
  exact (Walk.pi h).monochromatic (total_schedule r m) c

end HypersmoothCounterexamples
