# Verification and formal scope

## What was checked

The authoring research agent reviewed each new numbered manuscript result
against the corresponding Lean statement and proof. The coordinating agent
independently reviewed the gluing factorization, marginal projections,
tetrahedron argument, explicit correlation gap, root-profile injectivity,
ordinary TBR reduction, and the need for nonempty endpoint witnesses. The final
statement was strengthened to include both endpoint witnesses and distinctness.

The PDF was built with `latexmk -pdf`; all seven rendered pages were inspected.
The interface script checked 24 exact declaration pairs, byte-identical shared
definitions, independent Challenge imports, and no `sorry`, `admit` or new
`axiom` declaration in the six library modules or Solution. Metadata was
validated against the official v0.4 JSON schema.

`checks/verify.py` uses only Python's standard library and `fractions.Fraction`.
It constructs actual adjacency-list unrooted binary trees and checks:

| Check | Passed cases |
| --- | ---: |
| Split inequality, equality iff displayed split | 33,303 |
| Literal graph gluing, exact cross block and linear marginals | 594 |
| Distinct root attachments have different profiles | 39 |
| Correlation tie/gaps and exact affine rank | 1,944 |
| Seven-leaf flat-profile parallelogram | 1 |

The split checks cover designated splits across all labelled binary trees on
four through eight taxa. Graph-gluing checks use component sizes 3+3, 3+4, 3+5
and 4+4. These are exact convention and regression checks; the manuscript gives
the general proof independently of them.

The coordinating agent separately ran a distinct adjacency-list implementation
on 4,128 internal-edge cuts across all labelled binary trees through seven
taxa. Normalization, cut mass one, both projections and the cross-product
formula all passed. That independent review artifact belongs to the overall
research session; the self-contained primary checker is included here.

## Explicit formal assumptions

The final formal theorem is `TBRAdjacency.rooted_tbr_adjacency`, restated
literally in the independent Challenge and Solution. Its hypotheses are:

| Input | Meaning and mathematical justification |
| --- | --- |
| Finite family `w` | A finite set of candidate BME block vectors |
| `splitFace` | The linear objective `-crossSum` exposes exactly the displayed split, at level `-1`; published split theorem |
| `rankone` | Every split vector factors as `glue (leftProj w) (rightProj w)`; manuscript's path-count identity for actual tree BME weights |
| Literal rooted trees and nonempty spine lists | The two component root moves along the unique old-to-new edge paths |
| Disjoint end/side leaf sets | Valid labelled-tree path decomposition; supplies a coordinate strictly changed by each root move |
| `sprA`, `sprB` | Component exposing objectives, supplied by the published SPR-edge theorem |
| `oldOccurs`, `newOccurs` | The original and new trees really are present in the finite family |

The conclusion `ExposedEdge` contains **distinct endpoints, both occurrence
witnesses, and a linear objective whose maximizers are exactly those endpoints**.
It cannot be satisfied merely by an empty ambient family. Normalization,
profile change and four-reconnection split membership are derived in the
formal proof, rather than passed as final-theorem assumptions.

The generic theorem `tbr_adjacency_from_spr` is intentionally more abstract: it
accepts a split objective, rank-one factorization, normalization, component
exposures, four-in-split membership and differing profile coordinates. The
literal rooted specialization discharges the latter structural obligations
except for the clearly stated graph bridge and published inputs above.

## Boundary of the draft

The Lean sources do **not** contain a general unrooted phylogenetic graph
datatype, the graph path-isomorphism theorem producing the block encoding, a
formal proof of the published SPR/split theorems, or the standard equivalence
between this finite exposing certificate and an edge of a convex hull. The
manuscript proves the ordinary graph-to-block interpretation and uses the
published theorems normally. Its numbered new algebra and literal rooted-tree
statements have the 24 explicit formal counterparts listed in the paper.

The tetrahedron/parallelogram geometric interpretation is deduced on paper
from the formalized four-moment independence and flat-identity lemmas. The
Lean development does not silently replace the problem with Boolean labels,
assume adjacency itself, introduce new axioms, or pass the desired exposing
objective as a hypothesis.

No Lean compilation was requested or performed. Consequently elaboration,
termination checking, tactic execution and kernel checking remain unverified.
The executable audit in `lean/scripts/Audit.lean`, Comparator and NanoDa are
prepared but unrun. Source review and successful text checks are not reported
as machine-checked proofs. There has been no human peer review or Palomar
submission.
