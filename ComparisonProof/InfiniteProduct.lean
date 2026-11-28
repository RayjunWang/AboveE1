import ComparisonProof.OrbitLabels
import ComparisonProof.TwoTracks

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def InfiniteCantorRel (d : ℕ) (x y : InfiniteTailOrbitArray d Cantor) : Prop :=
  CommonFuture x.val y.val

def infiniteTailForward {d : ℕ} {A : Type*} [TopologicalSpace A] (u : Quadrant d)
    (x : InfiniteTailOrbitArray d A) : InfiniteTailOrbitArray d A :=
  ⟨forward u x.val, (tailOrbitLimit_forward_eq x.val u).symm ▸ x.property⟩

theorem infiniteTailForward_measurable {d : ℕ} {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (u : Quadrant d) : Measurable (infiniteTailForward (A := A) u) :=
  ((forward_measurable u).comp measurable_subtype_coe).subtype_mk

abbrev ThreeBits := Bool × Bool × Bool

def threeBitCode (a : ThreeBits) (i : Fin 3) : Bool :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2

theorem threeBitCode_injective : Function.Injective threeBitCode := by
  intro x y he
  exact Prod.ext (by simpa [threeBitCode] using congrFun he (0 : Fin 3))
    (Prod.ext (by simpa [threeBitCode] using congrFun he (1 : Fin 3))
      (by simpa [threeBitCode] using congrFun he (2 : Fin 3)))

/-- The third track reads a parameter real at each vertical level.
Every bit of that real is visible beyond any spatial crop. -/
theorem infiniteCantorProduct_to_binary (d : ℕ) :
    BorelReducible (ProdRel (InfiniteCantorRel d) E1) (ShiftRel (d + 1) Bool) := by
  obtain ⟨label, labelMeas, occur⟩ := exists_cofinal_tailLabel
    (cantorArrayProbe (d := d)) cantorArrayProbe_continuous cantorArrayProbe_separates
  obtain ⟨word, hw⟩ := exists_separatingWord
  let X := InfiniteTailOrbitArray d Cantor × (ℕ → Cantor)
  let triple (p : X) (u : Quadrant (d + 1)) : ThreeBits :=
    ((cantorTwoTracks word p.1.val u).1, (cantorTwoTracks word p.1.val u).2,
      p.2 (lastSite u) (label (infiniteTailForward (frontSite u) p.1)))
  have hmeas : Measurable triple := by
    apply measurable_pi_lambda
    intro u
    have track : Measurable fun p : X => cantorTwoTracks word p.1.val u :=
      (measurable_pi_apply u).comp ((cantorTwoTracks_continuous word).measurable.comp
        (measurable_subtype_coe.comp measurable_fst))
    have idx : Measurable fun p : X => label (infiniteTailForward (frontSite u) p.1) :=
      labelMeas.comp ((infiniteTailForward_measurable (frontSite u)).comp measurable_fst)
    exact (measurable_fst.comp track).prodMk ((measurable_snd.comp track).prodMk
      (measurable_countable_eval ((measurable_pi_apply (lastSite u)).comp measurable_snd) idx))
  have main : BorelReducible (ProdRel (InfiniteCantorRel d) E1)
      (ShiftRel (d + 1) ThreeBits) := by
    refine ⟨triple, hmeas, ?_⟩
    intro x y
    constructor
    · rintro ⟨⟨a, b, hEq⟩, ⟨n, hn⟩⟩
      refine ⟨joinSite a n, joinSite b n, ?_⟩
      funext u
      have eq : forward (frontSite u + a) x.1.val = forward (frontSite u + b) y.1.val := by
        simpa only [forward_add_eq] using congrArg (forward (frontSite u)) hEq
      have labels : label (infiniteTailForward (frontSite u + a) x.1) =
          label (infiniteTailForward (frontSite u + b) y.1) :=
        congrArg label (Subtype.ext eq)
      have xy : x.1.val (frontSite u + a) = y.1.val (frontSite u + b) := congrFun hEq (frontSite u)
      have ab := hn (lastSite u + n) (Nat.le_add_left n (lastSite u))
      simp only [forward, triple, cantorTwoTracks, frontSite_add, lastSite_add,
        frontSite_joinSite, lastSite_joinSite, xy, labels, ab]
    · rintro ⟨a, b, hEq⟩
      have tracks : forward a (cantorTwoTracks word x.1.val) =
          forward b (cantorTwoTracks word y.1.val) := by
        funext u
        exact Prod.ext (congrArg (fun p : ThreeBits => p.1) (congrFun hEq u))
          (congrArg (fun p : ThreeBits => p.2.1) (congrFun hEq u))
      obtain ⟨vEq, hfront⟩ := cantorTwoTracks_recovers_crops hw tracks
      refine ⟨⟨frontSite a, frontSite b, hfront⟩, lastSite a, ?_⟩
      intro t ht
      funext j
      obtain ⟨s, z, hs, hz, hj⟩ := occur x.1 (frontSite a) j
      let u : Quadrant d := fun i => s i - frontSite a i
      have ha : u + frontSite a = s := funext fun i => Nat.sub_add_cancel (hs i)
      have crop : forward s x.1.val = forward (u + frontSite b) y.1.val := by
        rw [← ha, ← forward_add_eq, ← forward_add_eq, hfront]
      have hx : infiniteTailForward (u + frontSite a) x.1 = z :=
        Subtype.ext (by rw [ha, hz]; rfl)
      have hy : infiniteTailForward (u + frontSite b) y.1 = z :=
        Subtype.ext (crop.symm.trans hz.symm)
      have te : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
      have te' : t - lastSite a + lastSite b = t := by rwa [← vEq]
      have bit := congrArg (fun p : ThreeBits => p.2.2) (congrFun hEq (joinSite u (t - lastSite a)))
      simpa only [forward, triple, frontSite_add, lastSite_add, frontSite_joinSite,
        lastSite_joinSite, hx, hy, hj, te, te'] using bit
  exact main.trans (markerPack_reduces (Fin.last d) threeBitCode_injective)

end HypersmoothCounterexamples.Comparisons

