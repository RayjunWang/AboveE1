import ComparisonProof.VerticalCode
import Solutions.ComparisonPolygon

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem strongResidual_absorbs_sum {d : ℕ} (axis : Fin d) :
    BorelReducible (SumRel (StrongResidualRel d) (StrongResidualRel d)) (StrongResidualRel d) := by
  let track (b : Bool) (x : StrongResidualArray d) (u : Quadrant d) := (b, x.val u)
  have strong (b : Bool) (x : StrongResidualArray d) : HasStrongResidualDisagreements (track b x) := by
    intro L hL h hn
    obtain ⟨m, hm⟩ := x.property L hL h hn
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, he, ne⟩ := hm N
    exact ⟨u, hu, he, fun eq => ne (congrArg Prod.snd eq)⟩
  let tag (b : Bool) (x : StrongResidualArray d) : StrongResidualArray d :=
    ⟨markerPack axis pairCode (track b x), markerPack_preserves_strongResidual axis pairCode_injective (strong b x)⟩
  have tm (b : Bool) : Measurable (tag b) :=
    ((markerPack_measurable axis pairCode).comp (measurable_pi_lambda _ fun u =>
      measurable_const.prodMk ((measurable_pi_apply u).comp measurable_subtype_coe))).subtype_mk
  refine ⟨Sum.elim (tag false) (tag true), (tm false).sumElim (tm true), ?_⟩
  have htag (b c : Bool) (x y : StrongResidualArray d) :
      StrongResidualRel d (tag b x) (tag c y) ↔ b = c ∧ StrongResidualRel d x y := by
    change CommonFuture (markerPack axis pairCode (track b x))
      (markerPack axis pairCode (track c y)) ↔ b = c ∧ CommonFuture x.val y.val
    rw [markerPack_commonFuture_iff axis pairCode_injective]
    constructor
    · rintro ⟨a, b', eq⟩
      exact ⟨congrArg Prod.fst (congrFun eq 0), a, b', funext (fun u => congrArg Prod.snd (congrFun eq u))⟩
    · rintro ⟨rfl, a, b', eq⟩
      exact ⟨a, b', funext fun u => Prod.ext rfl (congrFun eq u)⟩
  intro x y
  cases x <;> cases y <;> simp [SumRel, htag]

theorem strongBinary_to_successorStrong {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (StrongResidualRel d) (StrongResidualRel (d + 1)) := by
  obtain ⟨word, hw⟩ := exists_separatingWord
  let f (x : StrongResidualArray d) : StrongResidualArray (d + 1) :=
    ⟨markerPack (Fin.last d) pairCode (binaryVerticalTracks word x.val),
      markerPack_preserves_strongResidual (Fin.last d) pairCode_injective
        (binaryVerticalTracks_strong hd hw x.property)⟩
  have meas : Measurable f := ((markerPack_measurable (Fin.last d) pairCode).comp
    (measurable_pi_lambda _ fun u => ((measurable_pi_apply (frontSite u)).comp measurable_subtype_coe).prodMk
      measurable_const)).subtype_mk
  refine ⟨f, meas, ?_⟩
  intro x y
  change CommonFuture x.val y.val ↔ CommonFuture
    (markerPack (Fin.last d) pairCode (binaryVerticalTracks word x.val))
    (markerPack (Fin.last d) pairCode (binaryVerticalTracks word y.val))
  rw [markerPack_commonFuture_iff (Fin.last d) pairCode_injective]
  constructor
  · rintro ⟨a, b, eq⟩
    exact ⟨joinSite a 0, joinSite b 0, funext fun u => by
      simpa only [forward, binaryVerticalTracks, frontSite_add, frontSite_joinSite, lastSite_add,
        lastSite_joinSite, add_zero, Prod.mk.injEq, and_true] using congrFun eq (frontSite u)⟩
  · rintro ⟨a, b, eq⟩
    exact ⟨frontSite a, frontSite b, (binaryVerticalTracks_crops hw eq).2⟩

theorem strongBinaryProduct_to_successorStrong {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (ProdRel (StrongResidualRel d) E1) (StrongResidualRel (d + 1)) := by
  obtain ⟨label, labelMeas, occur⟩ := exists_cofinal_tailLabel
    (fun (u : Quadrant d) x => x u) (fun _ => continuous_apply _) (by
      intro x y he
      by_contra! e
      exact he (funext e))
  obtain ⟨word, hw⟩ := exists_separatingWord
  let X := StrongResidualArray d × (ℕ → Cantor)
  let lift (x : StrongResidualArray d) : InfiniteTailOrbitArray d Bool := ⟨x.val, strongBinary_hasInfiniteTail hd x⟩
  have liftMeas : Measurable lift := measurable_subtype_coe.subtype_mk
  let triple (p : X) (u : Quadrant (d + 1)) : ThreeBits :=
    (p.1.val (frontSite u), word (lastSite u), p.2 (lastSite u) (label (infiniteTailForward (frontSite u) (lift p.1))))
  have hmeas : Measurable triple := by
    apply measurable_pi_lambda
    intro u
    have value : Measurable fun p : X => p.1.val (frontSite u) :=
      (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst)
    have idx : Measurable fun p : X => label (infiniteTailForward (frontSite u) (lift p.1)) :=
      labelMeas.comp ((infiniteTailForward_measurable (frontSite u)).comp (liftMeas.comp measurable_fst))
    exact value.prodMk (measurable_const.prodMk
      (measurable_countable_eval ((measurable_pi_apply _).comp measurable_snd) idx))
  have hstrong (p : X) : HasStrongResidualDisagreements (triple p) := by
    intro L hL h hn
    obtain ⟨m, hm⟩ := binaryVerticalTracks_strong hd hw p.1.property L hL h hn
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, hl, hdis⟩ := hm N
    exact ⟨u, hu, hl, fun eq => hdis (congrArg (fun a : ThreeBits => (a.1, a.2.1)) eq)⟩
  let f (p : X) : StrongResidualArray (d + 1) := ⟨markerPack (Fin.last d) threeBitCode (triple p),
    markerPack_preserves_strongResidual (Fin.last d) threeBitCode_injective (hstrong p)⟩
  refine ⟨f, ((markerPack_measurable (Fin.last d) threeBitCode).comp hmeas).subtype_mk, ?_⟩
  intro x y
  change ProdRel (StrongResidualRel d) E1 x y ↔ CommonFuture
    (markerPack (Fin.last d) threeBitCode (triple x)) (markerPack (Fin.last d) threeBitCode (triple y))
  rw [markerPack_commonFuture_iff (Fin.last d) threeBitCode_injective]
  constructor
  · rintro ⟨⟨a, b, eq⟩, n, hn⟩
    refine ⟨joinSite a n, joinSite b n, funext fun u => ?_⟩
    have e : forward (frontSite u + a) x.1.val = forward (frontSite u + b) y.1.val := by
      simpa only [forward_add_eq] using congrArg (forward (frontSite u)) eq
    have labels : label (infiniteTailForward (frontSite u + a) (lift x.1)) =
        label (infiniteTailForward (frontSite u + b) (lift y.1)) := congrArg label (Subtype.ext e)
    have xy : x.1.val (frontSite u + a) = y.1.val (frontSite u + b) := congrFun eq (frontSite u)
    have ab := hn (lastSite u + n) (Nat.le_add_left n (lastSite u))
    simp only [forward, triple, frontSite_add, lastSite_add, frontSite_joinSite, lastSite_joinSite, xy, labels, ab]
  · rintro ⟨a, b, eq⟩
    have tracks : forward a (binaryVerticalTracks word x.1.val) =
        forward b (binaryVerticalTracks word y.1.val) :=
      funext fun u => congrArg (fun p : ThreeBits => (p.1, p.2.1)) (congrFun eq u)
    obtain ⟨vEq, hfront⟩ := binaryVerticalTracks_crops hw tracks
    refine ⟨⟨frontSite a, frontSite b, hfront⟩, lastSite a, ?_⟩
    intro t ht
    funext j
    obtain ⟨s, z, hs, hz, hj⟩ := occur (lift x.1) (frontSite a) j
    let u : Quadrant d := fun i => s i - frontSite a i
    have ha : u + frontSite a = s := funext fun i => Nat.sub_add_cancel (hs i)
    have crop : forward s x.1.val = forward (u + frontSite b) y.1.val := by
      rw [← ha, ← forward_add_eq, ← forward_add_eq, hfront]
    have hx : infiniteTailForward (u + frontSite a) (lift x.1) = z :=
      Subtype.ext (by rw [ha, hz]; rfl)
    have hy : infiniteTailForward (u + frontSite b) (lift y.1) = z := Subtype.ext (crop.symm.trans hz.symm)
    have te : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
    have te' : t - lastSite a + lastSite b = t := by rwa [← vEq]
    have bit := congrArg (fun p : ThreeBits => p.2.2) (congrFun eq (joinSite u (t - lastSite a)))
    simpa only [forward, triple, frontSite_add, lastSite_add, frontSite_joinSite, lastSite_joinSite,
      hx, hy, hj, te, te'] using bit

end HypersmoothCounterexamples.Comparisons
