# Identifiability: second research batch

Three research drafts and one parked checkpoint, continuing
[PR #39](https://github.com/vltanh/phylogenetics-open-questions/pull/39) with different questions.
The work is collected in [draft PR #42](https://github.com/vltanh/phylogenetics-open-questions/pull/42).

## Results and priority

| Question | Result in this batch | Scope and remaining work |
| --- | --- | --- |
| [`matsen2008.3`](../../drafts/matsen2008.3-pair-disentangling/) (2008) | Adaptive reconstruction of one or two binary trees using at most **25 binomial(n−2,2)** queries on at most six taxa, **O(n²)** indexed-oracle time and **O(n)** working space. | Complete sequential-table ingestion costs **Θ(n⁶)**. Exact promised restrictions are required. Local matching and the separating-set predecessor are credited. Lean verifies the component lemmas. The manuscript gives the end-to-end composition. |
| [`thatte2006.4`](../../drafts/thatte2006.4-critical-tkf-lengths/) (2006) | Population length moments identify pair distances and the rooted tree in a critical birth–death–immigration model, including critical single-position TKF. Exact recovery code, rational error enclosures, unknown-immigration calibration, and stability bounds are supplied. | A **partial** answer for proper finite-second-moment root laws and a common immigration parameter. Fragment indels, improper/conditioned alignment laws, sequence characters, and single-long-sequence consistency remain outside the result. |
| [`mcgahan2016.4`](../../drafts/mcgahan2016.4-eigenvalue-ratio-crossings/) (2016) | The literal positive-axis crossing assertion for all **0 < r < s < 1, B > 1**. A unique ratio minimum gives an exact **0/1/2 level-solution classification**. The numerator-function limits are zero. | Also answers the analytic limit question `mcgahan2016.3` as a corollary in this primary question's package. No full discrete-gamma GTR identifiability theorem or negative-axis extension is claimed. |
| [`allman2008.1`](../../drafts/allman2008.1-gmi-rank-completion/CHECKPOINT.md) (2008) | Original-source audit and an exact-integer, 200,000-instance search on a six-taxon tree. | **No new theorem established.** The four- and five-leaf cases were already in the source. The global closure/ideal-generation problem remains open. No paper, Lean proof, or Palomar submission package is claimed for this checkpoint. |

The initial selection emphasized older problems with concrete algorithmic or
characterization payoffs. Three agents investigated distinct questions in parallel.
The invariant-generation track was parked when its tractable local calculation
overlapped known work; that agent moved to the crossing question. Independent
peer review then checked the crossing proof and the tree algorithm's local
combinatorics, insertion step, and actual operation costs.

The quadratic tree algorithm has the clearest immediate algorithmic payoff.
The critical-indel result addresses a broad but explicit model class. The crossing
result settles the stated analytic conjecture and supplies the level-count
characterization sought in its original motivation. Publication priority has
not been independently certified for these drafts.

## Deliverables and formal scope

Each of the three substantive question directories follows the reference layout:
`docs/paper.tex`, a rendered `docs/paper.pdf`, pinned Lean sources, an independent
Palomar Challenge/Solution pair, comparator configuration, `formalization.yaml`,
executable checks, review records, and a deterministic `submission.zip` with
SHA-256 manifest. The metadata validates against the official v0.4 schema.

There are **44 exported targets**: 15 critical-indel targets, 15 disentangling
targets, and 14 crossing targets. Written Challenge/Solution signatures match.
Challenge definitions are independent of the proof modules. Static scans found
no proof placeholders, added axioms, unsafe implementations, or `native_decide`
in proof-bearing sources. Challenge holes are intentional.

The manuscripts explicitly map their statements to the formal targets:

- **Critical indels:** the formal core derives generator identities, moment-flow
  uniqueness, a covariance identity from explicit tower identities, inverse maps,
  calibration, and deterministic error/order bounds. The CTMC construction,
  conditional-independence bridge, arbitrary-tree cluster argument, strong law,
  and Python refinement remain mathematical prose or external background.
- **Tree disentangling:** formal local determinacy and phase transport, observable
  bounded-learner detection, actual largest-leaf insertion and its query bound,
  and clade recovery. The generic learner theorem has explicit correctness
  hypotheses. Repeated restriction/insertion, the graph-to-local-code dictionary,
  relabeling, and the complete oriented-learner composition remain external.
- **Ratio crossings:** the proof starts with the actual inverse transport
  and derives curvature, asymptotics, the unique elasticity peak, single crossing,
  and exact level fibres. No shape theorem is assumed as an input. Numerical
  root-finding is illustrative and has no formal finite-precision refinement.

All three pinned Lake builds and axiom audits passed. Lean and NanoDa accepted
all **44 public targets** in Comparator replay. The audits covered 104 Critical
TKF declarations, 352 Pair Disentangling declarations, and 306 Ratio Crossings
declarations. Each manuscript records the earlier source review. Package-level
verification records document the machine checks. Palomar submission is pending.

## Executed checks

- Critical indels: 48 exact PGF moment checks, 15 rooted reconstructions, 10
  unknown-immigration calibrations, 18 square-root enclosures, and 8 rejected
  invalid or excluded inputs.
- Tree disentangling: all 5,692 unordered pairs through six taxa; 1,150 seeded
  pairs through forty taxa; 636 disjoint-quartet alignments; 600 five-leaf cases.
  Cached representatives remove the repeated-subtree-walk cost issue found in review.
- Ratio crossings: 600 assertions, including six exact symbolic identities,
  70-digit inverse/shape/crossing calculations, level-root examples, and statement
  synchronization. Finite samples are not presented as a proof of the analytic theorem.
- Allman checkpoint: 200,000 exact sparse tensors; 15,579 selected-minor solutions;
  no conflicting nondegenerate completion certificate. This is exploratory evidence.

Package-specific commands and limitations are in each README. Shared source and
metadata checks are reproduced with:

```sh
python scripts/check_identifiability_round2.py --schema /path/to/v0.4.schema.json
python scripts/package_identifiability_round2.py
```

The archive builder checks every archived byte and includes a source fingerprint.
The schema file's audited SHA-256 is
`25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.
