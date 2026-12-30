# Weighted site consistency: verification and scope

The package supplies our **Claimed** complete mathematical answer to `gusfield2004-fine.1`: a raw binary n-by-m matrix promised to derive on a zero-rooted galled tree admits minimum-site-deletion optimization in O(nm) time for word-sized score sums. The argument also covers every common-interval matrix and positive weights, and gives exact optimal-set and per-column counts in O(nm) arithmetic operations. Formalization boundaries below are stated separately from the mathematical claim.

## Actual verification

The unchanged Lean 4.37.0-rc1 / Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` project passes its full original Lake build (batch 7119), all **12 original targets**, and an enforcing import-all audit of **347 public/private/generated declarations**, including the Solution. Only `propext`, `Classical.choice` and `Quot.sound` occur. Actual con-ron verifies **5,323** exported declarations; NanoDa and Lean also accept the original Challenge/Solution comparison. The original Comparator configuration is unchanged; the portable configuration changes only checker selection to run both independent kernels. Deliberate Challenge placeholders are specifications and are excluded from proof-bearing audits.

The route extraction/check finds all three numbered paper results and **zero route differences** under `--all`. The unnumbered conflict predicate is an additional elementary target. Exact complete build, target audit, whole audit, checker verdicts and routes are in [portable evidence](../checks/integration-evidence).

## Original target map

| Original target | Scope and proved route |
| --- | --- |
| `tail_order` | Arm-tail order decomposition by original Tail induction. |
| `gain_interval`, `arm_interval` | Original mutual Gain/ArmGain induction, expressed through explicit recursors and both motives. |
| `conflict_iff` | Three nonempty regions exactly characterize conflict. |
| `endpoint_order` | Strictly increasing endpoint maps preserve compatibility. |
| `cut_dichotomy` | Maximal proper left-rooted interval partitions every compatible choice. |
| `forced_whole` | Positive outer block belongs to every optimum. |
| `value_rec` | Strip outer block; skip or split at longest proper root; converse child union. |
| `table_correct` | Fuel induction through the original table recurrence. |
| `count_rec` | Disjoint skip/split constructors, complete inverse and injectivity, finite sums. |
| `marginal` | Membership indicator over the same bijection, disjoint child occurrence, marked-context induction. |
| `table_bound` | Original endpoint/table-size arithmetic inequality. |

All original types, shared definition equations, hypotheses, computational models, target list and pins are preserved. The first seven original results moved unchanged in type to `Geometry.lean`; `Results.lean` retains the remaining five original targets. New DP modules package the manuscript's finite decomposition, bijection, count and context steps. The old Lean mutual theorem elaboration failed with an implicit-index mismatch; explicit recursors fix the proof mechanics. Two invalid doc comments before mutual declarations became ordinary comments; exposed definitions make their equations available across Lean modules. No theorem was weakened or supplied with additional assumptions. See [source fidelity](../checks/source-fidelity.json).

## Mathematical source and literature

The original question is the final conjecture in Section 4.1, p. 469 of Gusfield, Eddhu and Langley, [The Fine Structure of Galls in Phylogenetic Networks](https://csiflabs.cs.ucdavis.edu/~gusfield/informs.pdf), DOI 10.1287/ijoc.1040.0099. It asks for linear-time site consistency when the input matrix derives on a galled tree. Taking unit weights in this package's O(nm) dense-matrix algorithm gives the requested answer in the dense input-size measure. Positive-cost identical columns are kept together in an optimum; empty columns are always kept. The original theorem and proof environments remain in the manuscript.

Asano, Evans, Uehara and Valiente's 2006 chapter reports a linear-time result ([author bibliography](https://www.jaist.ac.jp/~uehara/pub/books.html)). The accessible primary follow-up, [Efficient Computation of Template Matrices](https://bioinfo.uib.es/~cesc/recerca/publicacions/jmda-template.pdf), p. 2, explicitly separates conflict-graph construction from the O(nm) site-consistency bound once that graph is known. We did not obtain and verify the complete chapter's original input assumptions and runtime proof. Consequently the historical report is qualified background; this packet does **not** certify `Solved` or verified complete `Literature`. Our weighted/raw-matrix contribution remains Claimed. No second package or distinct question ID for this whole contribution was found in the current catalogue.

## Formalization boundary and executable checks

Lean proves the original recursive gall/arm support model and the finite interval mathematical core. It does not formalize the disk embedding for an arbitrary network, raw-matrix recognition/extraction, repeated labelled columns, imperative memoization, traceback implementation, or a machine-level O(nm) clock. The manuscript supplies those arguments, using the classical PQ-tree bound for worst-case recognition. The C++ adapter uses PC-trees; its benchmarked union-find implementation is not substituted for a formal worst-case recognition proof.

The unchanged independent checker compares exact optimum scores, witnesses, numbers of optima and every marginal to exhaustive subsets for all **1,024 interval families** on four rows and **140 weighted/shuffled/repeated/empty instances**, including both empty dimensions. A fresh build of the original adapter against the pinned PC-tree source checks all **512 binary 3-by-3 matrices**, agreeing with exhaustive row orders (**506 accepted**). These finite checks supplement the universal Lean core and the manuscript analysis.

## Reproduce and artifacts

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`, and `python3 scripts/sync_challenge_defs.py --check`. The formalize-math-paper skill's route checker accepts `docs/paper_routes.tsv` and the generated `.lake/route_deps.tsv` with `--all`. From the package directory run `python3 checks/verify.py --order-tool /path/to/row_order`, `python3 checks/verify_package.py`, and `python3 checks/make_submission.py`. Schema validation uses the included official v0.4 schema and PyYAML/jsonschema.

The PDF was rebuilt from the original manuscript with a qualified literature paragraph and an explicit verification/boundary section; every original numbered statement and proof remains. The deterministic ZIP and manifests include all current sources and portable evidence. No human peer review, author endorsement, or external registry acceptance is claimed.
