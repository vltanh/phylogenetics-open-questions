# Verification receipt: fourth hardness batch

Date: 29 November 2026. Base commit:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Results of review

Three agents developed separate questions in parallel. The coordinating
agent checked the primary-source models, mathematical arguments, literal
algorithm semantics, and correspondence of the manuscripts with the Lean
statements. An additional agent independently reviewed the generic
termination/diamond proof, the cluster quotient-tree bridge, and the
FastTree score, obstruction, count, and reflective proofs.

The final repository check also inspected concurrent PRs #44--#51 and
identified the overlapping cluster result in
[PR #51](https://github.com/vltanh/phylogenetics-open-questions/pull/51).
Its manuscript was compared directly. The cluster package records this
relationship: its component method improves the concurrent two-tree
minimum-search and complete-sequence bounds from quartic/quintic to
cubic/quartic, and supplies an independent weighted characterization and
diamond proof. This comparison is between research drafts, not published
priority claims.

All three manuscripts were rendered and visually inspected: **16 pages**
in total. The Palomar interfaces contain **70 targets**. Their Challenge
and Solution statements match, and the supplied proof libraries and
Solutions contain no admissions or custom axioms. The Challenge holes
are intentional and do not appear in the supplied proof implementations.

| Package | Pages | Targets | Finite evidence |
| --- | ---: | ---: | --- |
| Bounded-subset medians | 5 | 14 | 27 parameter cases; 44,306,826 metric triangles including the gap; 2,898 leaf subsets; 12,510 tied-median memberships; 33,677 literal words; 280,376 edit-DP distances; 3,377,576 word/subset comparisons. |
| Rooted-triplet FastTree | 5 | 32 | 264 literal family runs across 22 parameters; 22,473 pair weights; all 1,068 binary source trees on three through six leaves; 4,272 reflective runs; 15,324 LCA score identities; all 294 reflective tie orders through four leaves; 54 prefix/tree comparisons; seven malformed inputs. |
| Shared clusters | 6 | 24 | 66,430 partial child-map pairs; 199,290 weighted minima; 2,362 literal tree-pair solver runs and full sequences. Separately: 29,328 tree pairs; 640 common families; 3,895 partition states; 4,588 minimal choices; 2,047 diamonds. |

The independent alignment check uses an ordinary weighted-edit dynamic
program on actual words, not just the proposed cost formulas. It includes
all words of lengths zero through two when `n<=8`, all words of lengths
zero and one for larger cases, and seeded longer words. The uniform proof,
not this finite sampling, covers every finite ancestral word.

The independent cluster audit includes every unordered rooted multifurcating
tree pair with repetition through five leaves, plus 1,000 seeded six-leaf
pairs. It checks all reachable quotient states, including those reached by
nonminimal legal contractions, against unrestricted sequence optima. The
separate solver audit exercises actual nested-tree restriction and contraction,
including current-leaf cardinalities and zero weights.

The FastTree checks execute the literal sorted-pair merge algorithm and
compare its tree clusters with graph-prefix components. Sampled tie orders
in the larger experiments do not replace the all-orders proof. The source
uses the static refined score; it is unrelated to the likelihood software
with the same name.

## Static interfaces and integration

The [integration checker](checks/check_hardness_round4.py) verifies target
lists and signatures, theorem-free Challenge imports, absence of admissions
in supplied proofs, dependency pins, metadata, manuscript presence, licenses,
and catalogue references. Its report is
[checks/package_round4.json](checks/package_round4.json).

All three metadata files validate against the official Palomar v0.4 schema
whose SHA-256 is
`d046400f3cbf235aa233bbb79817b6978fbbfbe53466953481546b3efde5a155`.
Lean/Mathlib are pinned to `v4.37.0-rc1`; Mathlib's exact commit is
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Only the three selected question rows change. Their original question text,
source attribution, and published-work fields are preserved, as are the
other 6,595 question rows. Three draft records are added. The catalogue
marks the median and cluster questions **claimed**, meaning draft solutions
in the source models, and FastTree **partial**, because its tight general
finite-size worst-case bound remains open.

The source archives use fixed timestamps and canonical member order.
[Archive verification](checks/package_hardness_round4.py) compares every
member with its source bytes and checks both source and archive digests.
It is separate from the source checks to avoid checksum self-dependencies.

## Formal and mathematical boundaries

**Source-reviewed and uncompiled.** No Lean elaboration, kernel replay,
executed axiom audit, Comparator, NanoDa, or external Palomar submission
was run. The metadata records that status explicitly. These are research
drafts; neither human review nor exhaustive publication priority is asserted.

- **Medians:** the factor-two barrier concerns a restricted candidate pool
  with a growing supplied alphabet and metric. It does not establish
  fixed-biological-alphabet hardness or computational inapproximability.
  The exact star supremum is expressed by a finite upper bound and explicit
  witnesses against every smaller constant.
- **FastTree:** the general result rules out constant-factor guarantees
  for the specified heuristic, even on compatible inputs. The reflective
  case is exact. A matching general bound depending on taxon count is open.
  The paper explains the graph-tree and union-find correspondences; mutable
  pointer execution and running time are outside Lean.
- **Clusters:** the quotient-tree existence and sibling-union bridge are
  proved. The sequence theorem derives the concrete diamonds and positive
  refinements; it does not assume them. Current trees use the canonical
  quotient of the original clades. The cubic/quartic arithmetic-operation
  bounds and bit-cost discussion are paper-level analyses. This is cluster
  preprocessing, not a polynomial hybridization-number algorithm.

## Reproduction

From the repository root:

```sh
python3 checks/check_hardness_round4.py --schema /path/to/formalization-v04-schema.json
python3 ravi1998.2-small-subset-median-barrier/checks/check_reduction.py
python3 tazehkand2012.4-fasttree-approximation/checks/verify.py
python3 li2014.3-minimal-shared-clusters/checks/check_minimum.py
python3 checks/independent_round4.py
python3 checks/package_hardness_round4.py --verify
```

Per-question READMEs supply executable examples and the outstanding formal
replay commands. [PALOMAR_ROUND4.md](PALOMAR_ROUND4.md) lists the complete
submission packages.
