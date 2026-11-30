# Verification and formal coverage

Updated on 2026-11-29.

## Mathematical result

The new manuscript gives an explicit arbitrary-tree population inverse for the
finite Bernoulli indel channel with a hidden iid uniform root of unknown fixed
length. It recovers the rooted topology, all insertion/survival parameters,
and a pure substitution path metric under positive internal offspring variance.
The root may have length one; insertion probability one and multifurcations are
included. The binary-root correlation ambiguity concerns the selected moments.

Independent source review checked the one-edge regressions, uniform conditional
string law, arbitrary-path recurrences, actual whole-tree marginalization, all
four fork moments, the degree-four root/LCA mean inverse, mixed intercepts,
local edge inverses, hierarchy thresholds, and substitution cross ratios.
Sensitive Mathlib declarations were inspected where needed. No compilation ran.

## Exact executable checks

`checks/verify_tree.py` computes from actual finite laws of emitted strings with
exact rational weights; it does not generate its moment inputs from the inverse
formulas. The ten cases include stars, balanced trees, a caterpillar,
multifurcation, root lengths one/two, two insertion-probability-one boundaries,
and a binary-root gauge pair. Results in `checks/tree_results.json`:

- 146 distinct transition calls and 19,490 weighted emitted strings.
- 331 edge regression checks and 249 conditional fork records.
- 55 pair-moment checks and 10 exact tree reconstructions.
- 102 recovered indel parameters, 55 substitution paths and 45 substitution edges.
- One binary-root selected-moment gauge check.
- Rejection of incompatible path correlation factorization and noncomposing
  mixed-moment intercepts.

Review found and fixed two validation omissions: the code now checks every
supplied path correlation against all inferred edge correlations, and recomputes
every supplied path intercept from the recovered edge parameters. Floating
logarithms also avoid underflow from converting tiny positive fractions to floats.
All inverse quantities remain exact rational numbers.

The previous overlapping-window checks remain unchanged: 82 original channel
cases, 56,914 weighted emitted-string outcomes, 33,825 slot/string identities,
1,872 inverse triples; then 66 two-leaf cases, 169,752 conditional emitted-string
records, 768 labeling cases, and nine star inversions from 74,556 further records.

## Formal correspondence

The new modules use genuine literal lists and finite probability laws:

- `TreeLaw`, `TreeChannel`: normalized finite edge distributions and conditional
  regressions of L, S, Q, LS, and L².
- `TreeUniform`: conditional iid-uniform output, composition, and exact moments
  through degree four.
- `TreeMarginal`, `TreeFork`: the full joint leaf distribution, integration of
  unobserved branches, and actual selected-fork expectations.
- `TreeRecovery`, `TreeObservedRecovery`: inverse algebra composed with those
  actual observable laws, including root length, local indel parameters and
  the corrected tree distance.
- `TreeTopology`, `TreeTopologyObserved`: arbitrary-size hierarchy recovery
  composed with length moments of one common generated tree. A structural
  certificate supplies only route/context/path identities and parameter
  conditions; covariance identities and strict heights are derived.

The actual stochastic-to-topology theorem is now
`recoverHierarchy_from_actual_tree`. Its structural certificate is not an input
to the reconstruction algorithm. The draft does not automatically construct
that certificate from arbitrary biological tree syntax or select every local
edge-inverse witness into one global executable correctness declaration. The
paper's statement map records this boundary. All inverse moment equations are
derived from the literal channel law. Independent review caught and corrected
an ordered-route certificate issue by allowing either pair orientation and
proving covariance symmetry; the resulting certificate is not vacuous.

The independent Palomar Challenge imports only Mathlib and copies 128 definition
commands byte for byte across 10 source blocks. All 132 targets have matching Solution headers;
Solution imports the proof modules. Static audit output and the exact current
target/coverage inventory are in `checks/palomar-audit.json` and
`checks/formal-coverage.json`. Metadata is checked against the official v0.4 schema.
The archive builder checks all bundled files against source byte for byte.

## Not performed

Lean compilation, kernel axiom auditing, Comparator, NanoDa, external peer review,
and Palomar submission were not performed. Elaboration errors may remain. The
package is prepared for submission, not submitted or accepted. Exact finite
checks supplement the mathematical proof; they do not replace it or establish
finite-sample phylogenetic accuracy. No universal novelty claim is made.
