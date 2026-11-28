# Counterexamples to hypersmoothness

This Lean project formalizes *Two commuting maps and the failure of hypersmoothness for binary quadrant shifts*. It contains Theorems A and B and the 15 declarations added to the Prove2Me mission for the comparison manuscript. Both manuscripts are included in `docs/`.

`HypersmoothCounterexamples.theoremA` proves that the two coordinate shifts on the concrete planar antidiagonal arrays are commuting and continuous, that each shift has a continuum-sized fiber, and that their common-future relation is not hypersmooth. `HypersmoothCounterexamples.theoremB` proves non-hypersmoothness on the free binary quadrant in every dimension at least three.

Lean is pinned to `v4.30.0` and Mathlib to `c5ea00351c28e24afc9f0f84379aa41082b1188f`. Build and inspect the axioms with:

```sh
lake exe cache get
lake build HypersmoothCounterexamples
lake env lean scripts/Audit.lean
```

The proof uses a Borel selector on the continuous classifier fibers of a Ramsey cone. Properness of the planar shifts establishes the needed closed projections. This gives the displacement bits used in the manuscript’s argument without appealing to a formalization of the Harrington–Kechris–Louveau dichotomy. The synchronized odd walks and Ramsey fusion are proved in the project. See `docs/ramsey-and-fusion.md`.

The comparison declarations cover the binary, countable, and Cantor shift hierarchy, periodic and residual strata, planar observation criteria, and Borel benchmark comparisons. The proof explanations in `docs/` are named after their declarations.

`Prove2Me/` contains standalone proof sources checked against the exact published statements. The local audit checks that each proof uses only Lean's three standard axioms. The service verdicts are recorded in `Prove2Me/verification.json`. Accepted entries include the checksum of the proof read back from Prove2Me. [Prove2Me mission](https://prove2.me/my-missions/9d4a60a6-0537-4148-8f45-e3c5f82d4ce5)

The Lean code is licensed under Apache 2.0. The included manuscript retains its original copyright.
