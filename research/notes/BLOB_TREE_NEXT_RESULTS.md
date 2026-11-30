# Tree-of-blobs research: next results

Research date: 29 November 2026. Base revision:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

This batch follows the separate work in [PR #15](https://github.com/vltanh/phylogenetics-open-questions/pull/15).
It does not duplicate that PR's root-blob positivity or quadratic oracle reconstruction.
The oldest directly relevant catalogue candidates were checked first. Several were
already covered by later publications; the new work therefore targets specific
remaining mathematical questions and useful extensions.

## Selected questions

| Priority | Question | Direction | Status |
| --- | --- | --- | --- |
| 1 | [`ectoblob.8`](../../drafts/ectoblob.8-anomaly-tolerant-quartet-score/) | The score `(3p-1)^2` favors the distinct cut-CF entry on either side of the anomaly threshold; a literal metric graft proves the global-optimum guarantee | Paper, reviewed Lean draft, exact reference solver, and Palomar package |
| 2 | [`allman2023.5`](../../drafts/allman2023.5-b-quartet-amplification/) | Sharp total-seed amplification bound `min(C(n,4), C(s+3,4))`, attained on a binary caterpillar; support kernel and sparse worklist | Paper, reviewed Lean draft, implementation, and Palomar package; the published quintic algorithm is prior work |
| 3 | [`allman2025.1`](../../drafts/allman2025.1-displayed-three-blob-obstruction/) | Full topological DT laws cannot detect an internal triangle; metric arm covariances give generic arbitrary-level three-blob detection | Paper, reviewed Lean draft, exact graph checks, and Palomar package; the metric result also yields a paper-level C4 identifiability corollary |

The three investigations ran in parallel. The first is the strongest candidate
for follow-up implementation: a new scoring criterion can be used by an optimizer,
but an exact global optimization guarantee must not be confused with a polynomial-time
algorithm or an arbitrary heuristic's guarantee. The third has the broadest
identifiability consequence: combining the new metric A-3blob argument with the
published Lemma 4.2, Propositions 5.1–5.3 and Theorem 4.5 extends the DT conclusion
from class C5 to C4, using the full metric gene-tree law. These cited graph/model
reductions are not part of the finite Lean development.

[Palomar submission manifest](PALOMAR_BLOB_TREE_SUBMISSIONS.json) records the
immutable source commit, project path, configuration, and verification status for
all **37** prepared theorem targets: 8 B-rule, 12 anomaly-score, and 17 three-blob
statements. It is a handoff package, not a record of external submission.

## Main results and their scope

**Anomaly-tolerant quartet optimization.** If a crossing quartet has CF `(p,q,q)`
with `p+2q=1`, the score advantage is exactly `3(p-q)^2`, even for `p<q`.
For singleton-replacement-invariant tables, averaging explicit feasible grafts
improves a tree by exactly its crossing-quartet deficit. Every global optimum
therefore retains each strictly preferred bridge. The paper supplies the standard
NMSC first-coalescence/exchangeability argument; the Lean draft proves the finite
metric theorem and algebra. The result includes the unique quadratic-transform
characterization, an approximate-optimization bound, and an unbiased count score.
The provided solver is exact and exponential, with an eight-taxon default limit.

**Sharp B-rule amplification.** The least closure from `s` total B seeds has at
most `C(s+3,4)` quartets, for every cherry table, including incompatible ones.
A weighted-block envelope proves the bound; a literal ordered caterpillar attains
it. Complete collapse needs at least `n-3` total seeds, and this number suffices
on that caterpillar. Closure stays within the at most `4s` initially active taxa,
giving a support-restricted worklist bound of `16s C(s+3,4)` neighbour scans.
The seed count includes correct B labels; it is not a lower bound on the number
of errors when true blobs already supply B seeds. The general worst-case quintic
complexity remains unchanged. In fact, for a tree with two unresolved sides
`L|R`, with at least two taxa on each side, one false `2+2` B label added to the
complete true B set forces every quartet to become B. This is a uniform theorem,
proved by actual three-B rule applications and pair replacements; it yields
`C(|L|,2) C(|R|,2)` total false outputs, including the initial error.

**Three-blobs under displayed trees.** A concrete binary network's actual parental
edge deletions reduce to the same rooted tree, so its full topological law agrees
with its triangle contraction. Arbitrary pendant graftings and finite mixtures
preserve this obstruction. For metric data the two non-hybrid arms have covariance
`-gamma(1-gamma)t^2`; independent pendant decorations leave this signal unchanged.
A nonzero polynomial specialization, using the published three-sunlet subnetwork
lemma, gives generic detection at arbitrary level. The broader C4 consequence is
for fixed-edge-length metric DT data with independent parental choices. It does
not apply to CF-only observations or shared random rates across loci.

## Literature corrections and stopped routes

* **`allman2023.4`:** TINNiK already develops the singular cut-model test requested
  in the earlier identifiability paper. See Allman, Baños, Mitchell and Rhodes,
  [TINNiK (2024)](https://doi.org/10.1186/s13015-024-00266-2), the testing section and
  Appendix C. We do not present that test as a new result.
* **`allman2023.5`:** the same paper's B-quartet inference algorithm explicitly
  processes each newly inferred quartet against O(n) neighbors, giving O(n^5)
  worst-case time for arbitrary input classifications. The new amplification
  analysis does not claim a faster general closure algorithm.
* **`allman2023.6`:** [Allman et al. (2024), Proposition 22](https://doi.org/10.1007/s11538-024-01339-4)
  already identifies a cut edge's length from a four-taxon witness, without a
  network-level restriction. The hard case is an edge without such a witness,
  especially next to a nontrivial blob; the older catalogue wording that nothing
  is known beyond level one was too broad.
* **`tinnik.6`:** [Allman et al. (2025), Proposition 5.1](https://doi.org/10.1007/s11538-025-01545-8)
  explicitly proves generic tree-of-blobs identifiability under the displayed-tree,
  independent-inheritance coalescent, and common-inheritance coalescent models.
  Repackaging generic model transfer would duplicate that work.
* **`holtgrefe2025-level2.1` and `.2`:** an external September 2026 research draft
  already claims the all-level, multi-blob NANUQ circularity and exact-support
  extension for binary, LSA, outer-labelled planar galled networks. Its
  [pinned source-to-result ledger](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/blob/cba23504ec7c63936ab60e5c3beb65d296c2e9c5/research/nanuq-all-level-2026-09-29/SOURCE-RESULT-LEDGER.md)
  distinguishes that claim from the unproved statistical inference and full Lean
  correspondence. Its parameter-family extension advances `.3` but leaves general
  multi-blob parameter composition open. We did not re-prove or endorse those
  external claims and did not choose them as new discoveries.
* **`xu2023.4`:** PR #15 already stopped the proposed distance-certificate route
  after locating its prior art in Dress et al. (2010). That route remains stopped.

## Evidence policy

The requested deliverables are mathematical drafts and reviewed Lean source, with
no compilation requested. Accordingly, this batch must not report a Lean build,
Lean kernel check, axiom audit, Comparator acceptance, NanoDa acceptance, or Palomar
registration. The independent Challenge files contain intentional theorem
placeholders; the proof libraries and Solutions must contain no admissions.

Each package follows the reference directory's `docs/`, `lean/`, `checks/`,
`lean/palomar/<Namespace>/`, and reproduction-script layout. The exact
paper-to-Lean scope is recorded in its README and formalization metadata. Published
background theorems and any model-to-formalization boundary are identified explicitly.
The papers receive source review and rendered-PDF inspection. Finite computations
are supporting checks, not substitutes for the stated proofs. Independent audits
include 12,387 exact-rational metric grafts across all binary trees on 4–7 taxa;
76 binomial expectation identities; all 1,024 labelled five-taxon tables and
32,768 six-taxon caterpillar seed sets and 25 two-polytomy one-error families;
and actual graph traversals for the
three-blob obstruction and metric covariance. Package scripts compare the copied
definitions and theorem headers, and scan proof sources for admissions. The
formalization metadata validates against the v0.4 schema.

## Open work

* Faster arbitrary-table B-rule closure remains open in this batch. A proposed
  structural characterization of closed overlap components is only a research
  lead until proved.
* A practical optimizer for the anomaly-tolerant score needs its own algorithmic
  analysis. A search restricted to a supplied set of topologies does not inherit
  the global theorem without a closure/completeness argument.
* A topological impossibility statement for displayed trees does not transfer to
  metric gene-tree observations, independent-inheritance coalescent data, or
  a model that routes multiple lineages independently.
* The metric covariance test needs finite-sample calibration and an explicit
  treatment of locus-wide rate variation and gene-tree estimation error.
* Lean elaboration, kernel/axiom checking, Comparator, NanoDa, specialist review,
  and final publication-priority assessment remain outstanding. The prepared
  packages have not been externally submitted to Palomar.
