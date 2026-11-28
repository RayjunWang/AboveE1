## Motivation

For one Borel self-map, allowing two points to move forward until their images agree produces a **hypersmooth** equivalence relation. Dougherty, Jackson and Kechris proved this in 1994. Grebík and Higgins asked whether finitely many commuting self-maps satisfy the same conclusion. Schneider asked the related question for binary quadrant shifts and proved hypersmoothness in dimension two. The two counterexamples identify where these conclusions cease to hold.

## Setting

A Borel equivalence relation is hypersmooth if it is an increasing union of relations classified by Borel maps into Cantor space. For a quadrant array $x$ and a nonnegative shift vector $a$, let $(T^a x)(v)=x(v+a)$. The **common-future relation** consists of pairs $x,y$ with $T^a x=T^b y$ for some shift vectors $a,b$. An array is **free** when its forward translates are pairwise distinct.

## Formalization targets

Theorem A takes the array space formed by placing each increasing enumeration $s$ along the antidiagonals of a planar quadrant:

$$x_s(i,j)=s\bigl(\tbinom{i+j+1}{2}+j\bigr).$$

The two coordinate shifts are commuting continuous self-maps. Their common-future relation fails to be hypersmooth. Each shift has a fiber of cardinality $2^{\aleph_0}$.

Theorem B treats every integer dimension $\ell\ge 3$. The common-future relation on the free part of the binary shift on $2^{\mathbb N^\ell}$ fails to be hypersmooth.

## Significance

The planar example answers the unrestricted commuting-map question with two maps. The binary example identifies the dimensions in which Schneider's conjecture fails and locates the failure within the free configurations.

## Difficulty

A common future carries displacement information. A formal obstruction must detect a nonzero displacement bit while respecting pairs obtained by changing an initial segment. The binary construction must preserve and reflect common futures and ensure that the coded images remain free.

## Formalization scope

The natural-number alphabet and the binary alphabet carry their discrete topologies. Array spaces carry product topologies and their Borel sigma algebras. The planar domain is the actual range of the antidiagonal reindexing. The binary relation is restricted to the subtype of free configurations, with its inherited sigma algebra.

## Selected references

- R. Dougherty, S. Jackson and A. S. Kechris, *The structure of hyperfinite Borel equivalence relations*, 1994. [Article](https://doi.org/10.1090/S0002-9947-1994-1149121-0)
- J. Grebík and J. Higgins, *Complexity of finite Borel asymptotic dimension*, Question 6.2. [Article](https://doi.org/10.1017/fms.2026.10180)
- S. Schneider, *Borel combinatorics of quadrant shift actions and hypersmooth equivalence relations*, Conjectures 1.1 and 1.2 and Example 7.13. [Preprint](https://arxiv.org/abs/2611.20267v1)
- F. Galvin and K. Prikry, *Borel sets and Ramsey's theorem*, 1973. [Article](https://doi.org/10.2307/2272055)
