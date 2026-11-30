# Status: Partial

**Original question — `kupczok2008.2` (2008).**

> Find a closed formula, or a method avoiding a search over the whole tree space, for the median tree of a set of trees under the geodesic distance.

Source: Kupczok, von Haeseler and Klaere, *An Exact Algorithm for the Geodesic Distance Between Phylogenetic Trees*, Section 5, p. 589, [DOI](https://doi.org/10.1089/cmb.2008.0068). The intended domain is general BHV tree space; no book restriction is part of the original question.

## Established scope

For samples whose observed split union decomposes into a compatible common block and internally compatible branch blocks that are completely incompatible across blocks, the median problem reduces exactly to one spine SOCP and at most one page SOCP. The result permits arbitrary nonnegative weights, common-face observations and atoms, multidimensional normal orthants, exact conic certificates, and a strict-gap uniqueness condition. Published BHV support results make this a globally valid data class, not merely a local approximation.

The paper has ten numbered results, with 21 matching source-reviewed Lean targets. Lean has **not** been compiled or kernel-checked. The conic reduction is exact; floating-point solver output is not an exact symbolic median certificate by itself.

## Remaining gap

Arbitrary observed split systems do not have the required block structure. Their orthants can meet along several different faces, and several changes of topology can be needed along a geodesic. The one-spine/one-page argument does not cover them. There is no general median formula or general finite optimization reduction established by this package. The original question therefore remains open here.

## Closure route and decision

A credible route worth a time-limited novelty and feasibility audit is a general mixed-integer SOCP: restrict to observed splits using the published support theorem, bound path coordinates, encode a bounded number of straight orthant segments per data-to-median path, and enforce split compatibility with binary variables. Such a construction must prove a uniform segment bound, exact path/metric equivalence, finite optimization guarantees, and an advance over existing formulations. None of those general conclusions is claimed in this package.

The next step is that audit or a pivot to a new question, not another narrowly enlarged book class. Until a full general argument survives review, this result remains **Partial**.
