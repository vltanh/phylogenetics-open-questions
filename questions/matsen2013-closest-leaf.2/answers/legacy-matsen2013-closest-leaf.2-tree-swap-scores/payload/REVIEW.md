# Proof and implementation review

This is a source review, not a report of Lean compilation. The requested draft
has been checked mathematically and against the exact dependency source where
API details matter. No kernel, Comparator, NanoDa, or axiom-audit run is claimed.

## Exact paper–Lean map

All declarations below are in namespace `TreeSwap`. The independent Challenge
and Solution restate them in `TreeSwapChallenge` with identical signatures.

| Numbered paper result | Lean declaration(s) | Hypotheses and scope |
| --- | --- | --- |
| Theorem 1 | `nearest_pair_exists`, `nearest_pair_cost`, `nearest_after_swap`, `singleton_change` | Finite facility set; arbitrary real dissimilarities; at least two facilities for existence, an actual nearest-pair witness for pair identities; singleton handled separately |
| Lemma 2 | `min_hinge` | Arbitrary two real numbers |
| Theorem 3 | `swap_delta_formula` | Actual nearest-pair witnesses for every demand; arbitrary real weights and dissimilarities |
| Lemma 4 | `split_distance_routes` | Distance defined by a finite sum of weighted Boolean cuts; the middle point satisfies `CutBetween` |
| Theorem 5 | `separator_cones` | Explicit `SeparatorCertificate`; arbitrary real weights and radii; the same cut distance |
| Lemma 6 | `threshold_moments` | Finite indexed family, signed real weights and real thresholds |
| Corollary 7 | `certified_swap_scores` | Actual nearest pairs plus the structural separator certificate |
| Lemma 8 | `incidence_budget` | A supplied pointwise cardinality bound on finite ancestor sets |

There is one unexported helper, `nearest_eq_of_witness`, which identifies an
attained finite minimum. It does not introduce an extra assumption into the
exported theorems. The source does not assume exchange-cost equalities, cone
equalities, or numeric routing equalities.

## Logical review

`NearestPair` requires distinct selected facilities, a global minimum for the
first, and a minimum over all other selected facilities for the second. Thus
ties are permitted, and deleting any facility other than the chosen first
leaves that first available. Inserting a facility then takes the smaller of the
remaining minimum and its distance. The code proves existence by minimizing
twice, the second time over the erased set.

The scalar hinge identity converts these actual nearest costs into the standard
gain/loss/extra formula. `ownedWeight` is zero outside the owner's class. The
proof uses that definition pointwise and finite-sum distributivity; it does not
replace nearest costs with an unconstrained user-supplied objective.

The separator interface has three geometric requirements: each excluded set is
contained in its whole component; exactly one nonexcluded ancestor accepts each
source-query pair; and the surviving hub is between the endpoints in every
Boolean cut. The routing lemma proves additive distance by the eight Boolean
cases per edge. Whole and excluded contributions cancel until one hub remains,
where that proved additivity gives the true cone value. This works with zero
lengths and even arbitrary signed edge weights in the formal identities.

The certificate does not contain a tree, adjacency relation, centroid-size
bound, or implementation trace. The paper separately constructs it using an
ordinary centroid hierarchy and explains the operation count. **Those graph,
algorithm, and runtime claims are not formalized by Lemma 8's elementary
incidence inequality.**

## Exact dependency source inspected

Lean toolchain: `leanprover/lean4:v4.37.0-rc1`.
Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pinned by `lake-manifest.json`.
The reference layout's toolchain, manifest, and public-module conventions were
retained.

The API review inspected `Mathlib/Data/Finset/Max.lean` for `min'_mem`,
`min'_le`, and the dual-generated `exists_min_image`; and
`Mathlib/Data/Finset/Card.lean` for `card_pos` and `card_erase_add_one`.
In particular `card_pos : 0 < card S ↔ S.Nonempty` requires `.mp` to turn
the arithmetic size proof into nonemptiness. The singleton minimum witness is
proved explicitly. Sum rewrites, Boolean cases, linear arithmetic, and ring
identities were inspected for the actual hypotheses rather than assumed from
the desired result.

Such inspection can miss elaboration or tactic issues. A successful build is
still required before describing the draft as kernel checked.

## Static package checks

`checks/source_audit.py` checks:

- the Challenge imports only Mathlib and copies the marked shared definitions
  verbatim;
- all 11 library, Challenge, and Solution theorem signatures agree;
- there are no `sorry`, `admit`, `axiom`, `unsafe`, or `sorryAx` tokens in
  uncommented proof-library and Solution source;
- the Challenge contains exactly its 11 intentional target placeholders;
- the comparator permits only `propext`, `Quot.sound`, and `Classical.choice`;
- the axiom audit imports every proof module and the Solution with `import all`;
- the Mathlib revision matches the pinned reference.

The textual scan is a useful integrity check, not a proof of absence of hidden
axiom dependencies. `lean/scripts/Audit.lean` is an enforcing future audit: it
collects transitive axioms for all project declarations and exported targets and
fails on anything outside the three standard axioms. It has not been run.

## Executable checks

`checks/verify.py` uses independent Floyd–Warshall distances and literal
nearest-facility minima. The exhaustive part covers every labeled tree topology
on 2–5 vertices and every nonempty selected subset, with a fixed rational weight
rule. It adds 70 deterministic sampled trees of 6–18 vertices. It checks:

- every swap delta and the selected best move;
- two distinct nearest labels, including equal distances;
- arbitrary signed cone weights and radii, including negative radii;
- actual edge-cut routing, unique surviving separators, centroid component
  membership, stored ancestor distances, balanced child sizes, and the stated
  logarithmic depth bound;
- singleton rerooting, duplicated demand records, zero lengths, internal
  demands, restricted facility lists, empty demand, and no available exchange.

Recorded counts in `checks/results.json` are 215 main trees, 4,979 selected sets,
42,273 swaps (including 3,663 singleton swaps), 26,027 nearest-pair values,
14,524 routing pairs, 1,540 cone queries, and three additional boundary fixtures.
These finite checks do not establish universal correctness or a runtime bound.

## Document review

The paper was built with `pdflatex`, then rendered and visually inspected on
every page. Equations, claim numbering, theorem map, citations, and page breaks
were checked. The build reported no overfull/underfull boxes or LaTeX warnings.
The draft is five pages. Its title page and final section identify the Partial
status, AI contribution, and uncompiled formalization.
