# Ramsey reading, parity, and planar fusion

The proof shows that the concrete common-future relation on increasing
antidiagonal arrays has no increasing exhaustion by smooth Borel equivalence
relations. It formalizes the Galvin–Prikry step and the last part of the
manuscript's planar proof. For the parity step, it uses the geometry of the
specific array space to construct a Borel selector on each smooth level after
Ramsey thinning.

## Borel Ramsey sets

`RamseyBasics.lean` uses an infinite reservoir of natural labels and a
finite set of fixed labels. An infinite set of labels is represented by its
unique increasing enumeration. The first fusion construction chooses one
point at each step after thinning its remaining reservoir. The second
construction also carries an invariant of the already chosen points and the
reservoir.

In `GalvinPrikry.lean`, a reservoir accepts a stem if every infinite
extension lies in the tested set. It rejects the stem if no infinite
subreservoir accepts it. A fusion settles all one-point extensions of a
rejected stem. If infinitely many of the decisions were acceptances, an
infinite extension through their points could be classified by its first
new point, and the resulting reservoir would accept the original stem.
Consequently there is an infinite subreservoir on which all one-point
extensions are rejected. Iterating this for all finite stems proves that
open sets are completely Ramsey, using the finite-prefix basis for the
topology of increasing sequences.

For a sequence of completely Ramsey sets, one fusion settles the test at
index $n$ for every stem formed from the first $n$ selected points. Each
test then depends on boundedly many initial coordinates on the final
reservoir. In particular, the union of the tests is relatively open there.
Applying the open Ramsey theorem gives closure under countable unions.
Closure under complementation and induction on measurable sets give
`galvinPrikry`. Applying the same fusion to the coordinate tests of a
countable family of Borel Cantor-valued maps makes all these maps continuous
on the closed space of increasing enumerations through a common reservoir.

## Parity on the closed Ramsey cone

`PlanarProper.lean` proves that the projection of a closed subset of a fixed
common-future witness chart is closed. Each coordinate of a candidate witness
array is bounded by a sufficiently far coordinate that survives its shift,
and that coordinate equals one from the input array. This gives the local
compactness of the collection of possible witnesses used in the projection
argument.

`PlanarSelector.lean` uses these chart projections to test whether a finite
prefix is feasible in the fiber of a continuous classifier on the closed
cone. The test is a countable union of closed projections. Recursively
taking the smallest feasible next entry gives a measurable representative
that depends only on the classifier value. Its finite prefixes remain
feasible, so closedness of the fiber puts the representative in the fiber.
In `PlanarParity.lean`, the parity bit is the second-coordinate displacement
to that representative modulo two. Additivity and uniqueness of displacement
show that the bits of two points at a level agree exactly when the
second-coordinate displacement of the pair is even. Thus the construction
gives the eventual parity behavior required in the manuscript, using the
original topology of the increasing sequences after restriction to the cone.

## Compact products and fusion

`PlanarBlocks.lean` concatenates increasing words from ordered finite
alphabets, one word for each new antidiagonal. This is a continuous map from
the compact product of the finite word spaces. At each step of
`PlanarFusionStep.lean`, Borel Ramsey reading makes each output bit and each
test of agreement after a given index depend on a bounded prefix of the
remaining tail. Giving the two current prefixes the same infinite tail
causes eventual agreement because their displacement is zero. Compactness
of the word product makes the starting index for agreement uniformly
bounded on that product.

At one fresh index beyond the bound, the equal bits define a two-coloring
of a finite product of word spaces. The overlap theorem gives a
monochromatic directed edge. Its left and right words extend the two
prefixes and force their bits to agree at the selected index for every
permitted continuation. All newly committed shells have the required
oriented overlap. The next reservoir is the tail above those finitely many
new labels.

`PlanarFusion.lean` takes the union of the coherent prefixes. Its two
increasing enumerations overlap on every antidiagonal and give bit agreement
at arbitrarily large indices. The overlaps witness a common future obtained
by shifting the first array vertically and the second horizontally. Their
second-coordinate displacement is odd, so parity extraction says that their
bits eventually disagree. This contradiction is
`not_hypersmooth_increasingRelation` in `PlanarObstruction.lean`.
