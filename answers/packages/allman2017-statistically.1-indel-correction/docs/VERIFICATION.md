# Verification and formal coverage

Updated on 2026-12-01. **Original question: Partial. Scoped results: Claimed.**

## Mathematical result

The finite Bernoulli channel now has no positive internal-variance restriction.
The inverse recovers the rooted quotient obtained by contracting pure-substitution
internal edges, its retained insertion/survival parameters, the unknown fixed
root length, and the full original pure-substitution metric. A separate normalized
sign metric recovers the reduced unrooted topology. Full-identity internal
branches and the degree-two root split remain invisible; no complete sequence-law
equivalence is inferred from a selected-moment ambiguity.

Root and independent agent source review checked the zero-variance classification,
lexicographic strictness/equality, pure-component means/intercepts, original-law
quotient edge inverses, the survival cancellation, normalized sign factorization,
and the identity-edge equality boundary. The contracted sign process is never
assumed to be a new independent star. Sensitive pinned Mathlib declarations were
inspected. The pinned build and independent kernel checks now pass; current repair details and evidence are in [AUDIT.md](AUDIT.md).

## Exact executable checks

`checks/verify_tree.py` enumerates finite literal-string transitions with exact
fractional weights. Its inputs are not generated from the inverse formulas.
The 17 cases include stars, balanced trees, caterpillars, multifurcations,
root lengths one/two, insertion probability one, pure internal branches/chains,
deterministic internal doubling/chains, full-identity contraction and an all-zero
metric. The output `checks/tree_results.json` records:

- 192 distinct transition calls and 19,908 weighted emitted strings.
- 467 edge-regression checks and 364 conditional-fork records.
- 94 pair-moment checks and 17 exact reconstructions.
- 164 retained indel parameters, 94 original substitution paths and 77 reduced
  substitution edges, matched by unrooted leaf bipartitions.
- Eight pure internal contractions, one full-identity internal contraction,
  and seven new zero-variance/zero-metric boundary cases.
- A binary-root selected-moment gauge and rejection of incompatible sign-path
  factorization and noncomposing mixed intercepts.

The indel topology is checked against an independently contracted ground-truth
tree. The separate metric topology and both edge-weight systems are compared by
leaf bipartitions, independent of implementation node names. Zero pendant edges
retain their labels. Every inferred path is checked against its observed input.
Independent reviewer checks additionally passed deterministic internal doubling with all substitution correlations one, and a case with coincident tips plus positive branches. These were review experiments, outside the 17-case recorded counts.
These are necessary compatibility checks; no full characterization of arbitrary
input-moment feasibility is claimed. Floating logarithms are display values only.

The older suites remain unchanged: 82 original channel cases, 56,914 weighted
emitted-string outcomes, 33,825 slot/string identities and 1,872 inverse triples;
then 66 two-leaf cases, 169,752 conditional strings, 768 labeling cases and nine
star inversions from 74,556 additional records.

## Formal correspondence

The literal-string probability modules and observed inverses remain in place.
The hierarchy recovery now works over any linearly ordered label type. New modules:

- `TreeIndelQuotient`: exact zero-variance classification; lexicographic path
  monotonicity with equality exactly on pure paths; pure-component invariance;
  quotient-edge indel inverses; original substitution distance after pure-factor
  erasure.
- `TreeLexTopologyObserved`: actual joint-law ancestral labels, symmetry,
  structural pure-tail placement, and `recover_quotient_from_actual_tree`.
- `TreeNormalizedMetric`: actual joint-law normalized sign factorization,
  positive factors bounded by one, equality exactly for full identity.

The structural quotient certificate gives original routes/contexts, pure-tail
extensions to component representatives and nonpure nested extensions. No
moment identity or recovered-clade conclusion is assumed. Automatic construction
of the certificate from arbitrary biological tree syntax, global edge-witness
selection, classical additive-tree uniqueness and refinement of the Python
program remain outside the formal source. The manuscript maps every new
stochastic/hierarchy claim to the corresponding source targets and credits the
classical reconstruction ingredient.

The independent Mathlib-only Challenge contains **178 targets**, preserving all
39 original targets, and **142 unchanged definition commands relocated from 13 original blocks to common Defs**. Current Solution headers match the Challenge and full original library types. Five malformed original generated headers, truncated at let assignments, were restored; the other 173 and all 279 original library headers are unchanged. No
Solution/library proof admissions or new axiom declarations were found. Metadata
passes the official v0.4 schema. `checks/palomar-audit.json` and
`checks/formal-coverage.json` record the current inventory.

The current PDF was rebuilt; the executed build log is included in portable evidence.
The deterministic archive builder compares every bundled file byte for byte
with its source and writes checksums.

## Current machine verification and remaining review

The full 178-target build, exhaustive 1,233-declaration standard-axiom audit and actual con-ron, NanoDa and Lean checks passed. Human peer review and Palomar submission were not performed.
The package is prepared for submission, not submitted or accepted. Finite exact
checks supplement the proof and do not establish finite-sample phylogenetic
accuracy. No universal novelty certification is claimed; the final full text of
Xue–Legried–Fan (2026) was unavailable for detailed comparison.
