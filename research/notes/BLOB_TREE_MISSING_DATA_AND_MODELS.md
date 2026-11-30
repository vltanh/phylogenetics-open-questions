# Tree-of-blobs continuation: missing data and model extensions

Research date: 2026-11-29. This batch addresses different questions from draft
PRs [15](https://github.com/vltanh/phylogenetics-open-questions/pull/15) and
[38](https://github.com/vltanh/phylogenetics-open-questions/pull/38). Each new
question has its own manuscript, Lean project, computational checks and
Palomar package. The layout follows
`drafts/fischer2025-perfect.3-fixing-taxon-extremum`.

## Selection and scope

| Priority | Question | Reason for selecting it | Scope of this draft |
| --- | --- | --- | --- |
| 1 | `huber2018.3` (2018) | The oldest reachable question in this batch; missing-data compatibility needs both an algorithmic formulation and a limit on local closure rules. | Common-anchor, cycle-only quarnets have a single-cycle normal form and an exact Betweenness characterization, including weighted optimization. A thin Fano system shows that the published closure rules do not decide sparse compatibility. |
| 2 | `xu2023.5` (2023) | A characterization for every binary topology would extend the known planar class and separate typical behavior from exceptional cancellations. | For every fixed binary topology and every fixed admissible metric, generic inheritance probabilities alone give equality of the distance split tree and reduced tree of blobs. A deterministic margin gives recovery under bounded distance error. |
| 3 | `tinnik.6` (2024) | The originally named displayed-tree and common-inheritance cases have published answers; the full correlated model gives a substantive further extension. | For every fixed vector of Dirichlet correlations and every fixed finite mixture sharing inheritance and edge parameters, generic quartet CFs identify the reduced tree of blobs. A uniform boundary witness has all three CF gaps at least `1/12`. |

The three investigations ran in parallel. The manuscript proofs and formal
statements are reviewed separately from computational examples: exhaustive
finite checks support specific certificates, not universal graph or model claims.

All three questions remain **partial** in the catalogue. Each new `drafts.tsv`
row has review status `Partial`, an empty `Settles` field, and only its own
question in `Advances`.

## Final results and proof boundaries

### `huber2018.3`: missing anchored four-cycles

The [package](../../drafts/huber2018.3-anchored-cycle-compatibility/) proves a single-cycle
normal form for common-anchor, cycle-only **undirected** quarnets: every binary
level-1 solution has an order that preserves all its displayed input cycles.
Compatibility is exactly Betweenness, and nonnegative weighted optima agree.
The paper gives NP-completeness even for thin inputs, with conflicting source
constraints reduced to a fixed thin NO instance. Approximation or optimization
claims for thin input use equally thin Betweenness input; no unrestricted
approximation-hardness transfer is asserted.

Seven anchored cycles on eight taxa form a thin, triple-consistent system
closed under all three published rules CL1–CL3, but no network displays all
seven. Its exact maximum is **five**. The standard subset dynamic program
specialized through the normal form uses `O((n+m)2^n)` arithmetic operations
and outputs an optimal order and a literal single-cycle graph certificate.

The 14 Lean targets cover constructor-based recursive binary cacti, frontier
preservation, normal form, weighted equivalence, literal closure rules, and
the exact Fano obstruction. The raw-graph/restriction dictionary, classical
complexity reduction and executable-DP refinement are paper-only. General
missing-data quarnet compatibility is not settled.

### `xu2023.5`: generic realization at arbitrary binary level

The [package](../../drafts/xu2023.5-generic-distance-split-realization/) proves that every
split satisfying the average-distance four-point conditions is an actual cut
split, generically in inheritance probabilities **for every fixed admissible
length assignment** on every fixed binary semidirected topology. Tree edges
are positive; hybrid lengths may be nonnegative, including all zero. Neither
level nor planarity is restricted. Distance-preserving degree-two-blob
replacement then supplies the realization required by Conjecture 9 on this
generic binary class.

The proof gives an explicit nonzero polynomial exception. Its characterization
of splits shared by all displayed trees extends the five-taxon predecessor in Rhodes et al.
(2025), Lemma 7.4. A pointwise companion applies whenever each induced quartet
displays at most two topologies; a cited example shows this class extends
outer-labelled planarity. With distance errors at most `epsilon`, threshold
`4epsilon` recovers equality and strict-order patterns whenever every nonzero
true pair-sum gap is at least `delta > 8epsilon`. This is a deterministic margin
guarantee, not a statistical sample-complexity claim.

The 24 Lean targets cover actual finite five-taxon faces and B-closure,
switching weights, quartet pair sums, polynomial nonvanishing, and the error
bound. Network restriction, the common-split/cut application, positive-path
interpretation, fixed-metric genericity and realization are explicit paper-only
arguments using cited graph results. Nonbinary networks and the exceptional
parameter locus remain outside the result.

### `tinnik.6`: fixed correlated laws and finite mixtures

The [package](../../drafts/tinnik.6-dirichlet-correlated-identifiability/) extends generic
tree-of-blobs identifiability to each fixed vector of Dirichlet correlations,
including mixed independent/common endpoints, and each fixed finite mixture
of such vectors. Components share their base inheritance probabilities and
edge lengths. Population reconstruction needs neither the correlation values
nor mixture weights and permits anomalous cut CFs.

The published lowest-hybrid deletion argument leaves two different strict
cuts. Each has a surviving internal cut edge that can be set to `log 4`,
forcing its matching CF to be at least `3/4`, uniformly in the component.
Their excesses lie in `[5/8,1]`; a singleton routing choice of weight `1/3`
gives three pairwise CF gaps at least **`1/12`**, also after the fixed mixture.
This boundary specialization certifies nonzero CF-difference polynomials in
the original survival and inheritance coordinates.

The 18 Lean targets cover literal exchangeable routing, endpoint laws,
finite first-merger programs, polynomial semantics and the quantitative
certificate. Network-to-program correspondence, first-processed-merger
interpretation, the published graph deletion with its surviving-cut witness,
algebraic exceptional sets and B-rule reconstruction are paper-only. The
generic set is allowed to depend on the fixed mixture law. No common
full-measure set for all laws, arbitrary latent dependence, or finite-sample
TINNiK guarantee is claimed.

## Completed literature triage and stopped routes

### `nanuq.1`: already answered by published work

[NANUQ+ (Allman, Baños, Rhodes and Wicke, 2025)](https://doi.org/10.1186/s13015-025-00274-w)
explicitly provides quantitative cycle resolution and automates the final
interpretive stage of NANUQ. The implementation returns semidirected networks
as extended Newick strings. Its `resolveCycle`, `combineCycleResolutions` and
`resolveLevel1` routines are described in the paper and the
[authors' software vignette](https://johnarhodes.r-universe.dev/MSCquartets/doc/NANUQplus.html).
The catalogue is corrected rather than presenting this as a new result.

### `nanuq.2`: a tempting route overlaps classical split-network geometry

A hexagon/rhombus-flip construction suggests nonuniqueness of circular split
drawings. However, this overlaps existing pseudoline and split-network
literature, including Bao and Bereg's *Counting Faces in Split Networks* (2009).
A bare six-cycle has a hexagonal bounded face, so it is outside the source's
comparison class requiring parallelogram faces. It cannot settle that
comparison. No new equivalence of frontier-minimality and edge-minimality was established.
The question remains open in this batch. Work moved to `huber2018.3`.

### `xu2023.5`: distinguish the generic theorem from an external counterexample claim

Xu and Ané's original [Conjecture 9](https://doi.org/10.1007/s00285-022-01847-8)
quantifies over all metric semidirected networks. A later
[SSRN record by Stan Rasschaert](https://doi.org/10.2139/ssrn.7292396),
*A six-taxon counterexample to the Xu–Ané distance-split-tree conjecture*,
claims a binary level-5 counterexample using a pentagonal cut-cone obstruction.
Only its public abstract was available for inspection; its complete proof and
verifier were not independently checked. It is recorded as an external claim,
not as an established result of this batch.

The new draft addresses generic inheritance for every fixed admissible binary
metric. It is compatible with exceptional counterexamples. The prior positive theorem for
binary outer-labelled planar networks, valid pointwise rather than merely
generically, is credited to
[Rhodes, Baños, Xu and Ané (2025)](https://doi.org/10.1016/j.aam.2024.102804).

### `ectoblob.4`: precise source theorem unavailable

The [2026 ECToBlob paper](https://doi.org/10.64898/2026.05.28.728501) asks for a
stronger combinatorial justification of T3 tests for arbitrary-level blobs.
Author pages, an abstract and simulation code were available, but the complete
text of Theorems 4.2 and 4.3 could not be retrieved. A bounded exploratory
search did not yield a counterexample. Neither that search nor the abstract
supports a new theorem, so this route was stopped. The correlated-model work
instead uses the accessible question `tinnik.6` and published proofs.

### `tinnik.6`: do not repackage known algorithms as new

[Allman, Ané, Baños and Rhodes (2025), Proposition 5.1](https://doi.org/10.1007/s11538-025-01545-8)
already gives generic tree-of-blobs identification under the displayed-tree
and common-inheritance models. [Ané et al. (2024)](https://doi.org/10.1007/s00285-024-02050-7)
already computes quartet concordance factors under Dirichlet-correlated
inheritance on arbitrary-level networks. The new contribution concerns
generic identifiability for **each fixed correlation vector and fixed finite
mixture**, supported by explicit polynomial and routing certificates. The finite program in the
package is a formalization aid, not a claim to have invented quartet-CF
computation.

## Verification and submission status

| Package | Independent Palomar targets | PDF pages | Static source audit |
| --- | ---: | ---: | --- |
| `drafts/huber2018.3-anchored-cycle-compatibility` | 14 | 5 | Shared definitions and proof/Challenge/Solution statement headers agree; 82 proof/Solution declarations; no proof admissions. |
| `drafts/xu2023.5-generic-distance-split-realization` | 24 | 9 | Shared definitions, Main/Challenge/Solution headers and metadata targets agree; no proof admissions. |
| `drafts/tinnik.6-dirichlet-correlated-identifiability` | 18 | 9 | Shared definition blocks and statement headers agree; no proof admissions or added source axioms. |

Exactly **56** independent Challenge targets are prepared. Their placeholders
are intentional submission targets; proof modules and Solution wrappers have
no admissions in the source scans. Exact computational reports record:

- **Anchored cycles:** 240 raw cactus graphs and 15,120 independent induced
  restrictions; all 5,040 Fano orders and 35,280 corresponding graph
  restrictions; 6,720 ordered five-tuples for literal CL3 with zero rule
  activations; 100 weighted instances agreeing across subset DP, branch and
  bound, and exhaustive search; 300 prefix-bound checks; 102 output-graph
  certificates, including distinct numeric/string labels.
- **Distance splits:** all 32 five-taxon colorings and 36 legal triggers;
  a literal 17-vertex, level-four network with a `K3,3` subdivision; all 16
  switchings, 80 positive-middle-path certificates and 15 pair-difference
  boundary witnesses; 261 deterministic robustness comparisons. The supplied
  rational point has minimum nonzero gap `2/45` and distance-error budget
  `1/360`. The published Xu–Ané cancellation is reproduced and credited.
- **Correlated inheritance:** 125 routing parameter/word-length cases,
  36 signed-gap cases, 150 common-inheritance comparisons against independent
  displayed-tree calculations, 450 parent-edge processing-order comparisons,
  and 150 finite-mixture comparisons. The supplied sunlet has exact CFs
  `(1/6, 1/3, 1/2)`.

All packages are research drafts. The requested workflow omits Lean
compilation. Source review, literal Challenge/Solution statement comparison,
admission scans, exact computational checks and PDF inspection are reported
separately. Lean kernel acceptance, Comparator and NanoDa are not claimed.

Each paper states which results its Lean targets express and identifies any
published graph reduction, stochastic-process correspondence or complexity
theorem used in a paper-level application. The packages must not be described
as complete machine-checked formalizations of every underlying phylogenetic
definition.

The companion `research/notes/PALOMAR_BLOB_TREE_MISSING_DATA_SUBMISSIONS.json` records the
final immutable source commits, project paths and target lists. The packages
are prepared for verification and submission; no Palomar submission or
external peer review is claimed.
