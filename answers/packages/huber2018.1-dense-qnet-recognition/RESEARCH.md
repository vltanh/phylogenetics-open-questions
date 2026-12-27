# Selection, novelty boundary and review record

## Priority decision

`huber2018.1` asks to improve the explicit `O(n^5)` recognition algorithm stated
after Theorem 4 of Huber, Moulton, Semple and Wu (2018). Dense arbitrary-input
recognition is the target; compatibility cannot be treated as an input promise.
The `O(n^4)` bound is linear in the number of four-taxon records and
is accompanied by an adversarial query lower bound, including randomized error.
It retains all triangle flags and outputs literal cactus edges.

Primary source checked: https://www.math.canterbury.ac.nz/~c.semple/papers/HMSW18.pdf
(DOI https://doi.org/10.1007/s11538-018-0450-2).
The raw graph representation used here is already in the proof of Theorem 2,
manuscript pp. 8–12: Claims 1–3 handle flags and circular orders independently
of representatives, and the subsequent four-type case analysis uses the two
possible patterns of quartet medians. It is explicitly credited background.
The new formal assembly reconstructs concrete hierarchy and rank coordinates,
then proves equality of the actual median/port serialization on every row.

Keijsper and Pendavingh (2014), DOI `10.1007/s11538-014-0022-z`, already gave
`O(n^3)` reconstruction from displayed quartets containing a fixed taxon.
Anchor reconstruction itself is therefore not claimed as new. Those displayed
quartets lose triangles; the source question here also requires rejection of
incompatible dense input. Frohn et al. (2025), *Reconstructing semi-directed
level-1 networks using few quarnets*, concerns promise reconstruction and a
different, semi-directed object. The scoped literature search found no earlier
triangle-preserving `O(n^4)` arbitrary-input undirected recognizer. This is a
bounded priority search, not a universal originality certification.

## Stopped route

The original candidate was `holtgrefe2025-level2.1`: extend level-two bloblet
NANUQ circularity to multiple blobs, with a possible pivot to the level-three
question `.2`. The public VibeMathed entry
https://vibemathed.com/problem/all-level-nanuq-circularity-and-exact-displayed-split-support
points to the pinned package
https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/tree/cba23504ec7c63936ab60e5c3beb65d296c2e9c5/research/nanuq-all-level-2026-09-29 .
Its result ledger explicitly covers all levels and all blobs, so its stated
scope already includes both candidates. It also explicitly leaves its full
Lean theorem incomplete. We recorded the overlap and stopped that route; no
independent duplication or claimed formal validation of that package is made.

## Completed checks and corrections

- Independent literal graph restriction agrees with the production constant-time
  median classifier on all 52,725 quartets of 3,657 networks on 4–6 taxa.
- Every one of the 759,375 five-taxon tables agrees with the complete compatible
  profile census. There are 15, 192 and 3,450 compatible profiles on 4, 5 and 6 taxa.
- The 5,070 mutation checks use the complete profile census, because a mutation
  can legitimately produce another compatible table.
- Capping the number of clusters at `2|Y|-1` is essential for the stated runtime
  on incompatible input; laminar comparisons are never run on `O(n^2)` clusters.
- The reserved parent-port label zero required strictly positive non-anchor taxon
  labels in the formal admissibility definition. Independent review found and
  corrected this condition. The executable accepts integer names and internally
  uses vertex/port identifiers; its names can be relabelled to the formal model.
- The randomized proof derives the coupling bound from actual finite weighted
  decision trees and counts distinct trace queries; it does not assume a coupling
  inequality as its final formal theorem.
- Independent agents reviewed the hierarchy, order, assembly and finite-query
  proof source. The pinned build, enforcing audit of 668 declarations and
  sandboxed default-kernel Comparator passed. The local Comparator run
  disabled NanoDa.

## Remaining questions

No claim is made about non-dense compatibility, faster full closure computation,
noise-tolerant maximum compatibility, or semi-directed orientations. Further
formal work could encode the published raw-graph representation and verify the
Python program itself. Human expert review and a broader priority search remain
appropriate before treating the proposed result as settled literature.
