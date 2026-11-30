# Claimed: TBR neighbours are edges of the BME polytope

**Question:** `haws2011.1`, Distance-based inference. **Status: Claimed mathematical resolution.**

The manuscript gives a proof, for every number of taxa, of Conjecture 1 of Haws,
Hodge and Yoshida: two distinct unrooted binary phylogenetic trees related by a
tree-bisection-and-reconnection (TBR) move have adjacent balanced minimum
evolution (BME) vectors. It also characterizes the four-reconnection face of two
component edges: a tetrahedron when both attachment profiles change, and a
nondegenerate parallelogram otherwise. The latter case proves that the profile
condition in the broader result is sharp.

The Lean deliverable is a **source-reviewed, uncompiled draft** of the new
algebra and literal rooted-tree argument. Its final theorem is conditional on
the explicitly supplied published SPR/split certificates and the rank-one
graph-to-block bridge. It includes endpoint occurrence and distinctness and
concludes an actual `ExposedEdge`. No standalone kernel verification of the
ordinary unrooted-graph theorem, human peer review, or external submission is
claimed.

## Why the proof works

For a displayed split, write a BME vector as `(u,v,Z)`. If the two marked
components have attachment profiles `p,q`, then `Z = p qᵀ`. Because each profile
sums to one, row and column sums of `Z` recover the two marked component vectors
linearly. The published SPR theorem exposes each of the two component edges;
pulling back their objectives cuts out the four reconnections inside the
published split face.

For differing coordinates `a ≠ b` and `c ≠ d` of the two profiles, the linear
objective

\[
(a-b)(c-d)\left(4Z_{ij}-2(c+d)\sum_{j'}Z_{ij'}
-2(a+b)\sum_{i'}Z_{i'j}\right)
\]

ties the desired opposite reconnections and separates both other points by
exactly `2(a-b)²(c-d)² > 0`. A finite perturbation extends this exposing objective
to the whole polytope. Moving a root along `k > 0` edges multiplies a leaf
coordinate behind the old attachment by `2⁻ᵏ`, so genuine changes of attachment
always supply the required different coordinates. One-sided moves are already
SPR moves, covering the degenerate cases as well.

## Contents

| Path | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Seven-page manuscript, complete mathematical proof, theorem map and formal boundaries |
| [docs/RESEARCH.md](docs/RESEARCH.md) | Repository/literature novelty audit, published inputs and primary sources |
| [docs/VERIFICATION.md](docs/VERIFICATION.md) | Proof review, exact computations, assumption ledger and checks not run |
| [lean/TBRAdjacency/](lean/TBRAdjacency/) | Six Lean modules with explicit proofs and no source holes or added axiom declarations |
| [lean/palomar/TBRAdjacency/](lean/palomar/TBRAdjacency/) | Independent Challenge, Solution, Comparator configuration and v0.4 metadata |
| [checks/verify.py](checks/verify.py) | Exact rational checks on actual adjacency-list trees |
| [submission/README.md](submission/README.md) | Palomar handoff and remaining executable checks |
| [submission/palomar-package.tar.gz](submission/palomar-package.tar.gz) | Self-contained source/manuscript submission bundle |

## Verification performed

Run from this question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/build_interface.py --check
```

The independent exact-arithmetic checker passed **33,303 split checks, 594
literal graph gluing checks, 39 attachment-profile pair checks, 1,944 exact
correlation-gap/affine-rank checks, and a sharp seven-leaf parallelogram
example**. These finite computations audit conventions and the proof; the
unrestricted result follows from the manuscript's argument. A separate review
agent checked 4,128 internal-edge cuts through seven taxa with an independently
written literal-graph implementation.

The interface checker passed **24 literal statement pairs**, exact shared
definitions, independent Challenge imports, and a source-hole/axiom-declaration
scan of all seven library/Solution modules. The v0.4 metadata passed its schema.
The PDF was built and all seven pages were visually inspected.

**Not run:** Lean compilation, executable axiom/dependency audit, Comparator,
NanoDa or Palomar submission. The Challenge's 24 `sorry` placeholders are
intentional submission targets; none occur in the library or Solution.

## Published inputs and novelty

Haws, Hodge and Yoshida already proved **SPR adjacency implies BME adjacency**
([Theorem 1](https://arxiv.org/abs/1004.2073)); the split-face fact also follows
from their Appendix A. Forcey, Keefe and Sands give the equivalent split
inequality as [Lemma 6.1](https://arxiv.org/abs/1608.01622). These are cited
inputs, not new claims. The new step combines linear marked-component
projections, the four-reconnection face, a strict correlation objective and
root-profile injectivity to settle the TBR case.

Searches of main, branches and the 286 PRs available at the initial audit found
no prior repository approach to this question. Primary-source literature
searches found the published SPR result and subsequent BME polytope work, but
no proof or counterexample to the TBR conjecture. Historical novelty remains
provisional; the exact sources and search coverage are in `docs/RESEARCH.md`.

Prepared with AI assistance. The maintainer has not yet reviewed the proof line
by line. The project follows the layout of
`fischer2025-perfect.3-fixing-taxon-extremum` and retains its pinned Lean/Mathlib
toolchain. The repository's Apache-2.0 license applies.
