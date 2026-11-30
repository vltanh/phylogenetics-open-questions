# Full closure of sparse quartet subsets

**Question:** [alon2014.3](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), Alon–Snir–Yuster (2014).

**Status: Claimed.** The mathematical draft answers the original question for the small subsets in ASY Theorem 6.3. The Lean draft is source-reviewed and uncompiled. Its semantic theorems explicitly assume the published slim-compatibility theorem; that background theorem is not proved by this package. There are no solution holes or custom axioms in the source. Kernel verification, Comparator, Nanoda, and Palomar submission have not been run.

## Result

If every nonsingleton subfamily S of a quartet family Q covers at least |S| + 4 taxa, then Q and every subfamily of Q are compatible and fully closed. On any four-taxon support absent from such a subfamily, all three quartet resolutions occur in completions.

This condition follows from the two properties already established together in ASY's construction: small subfamilies have twofold coverage, and distinct supports intersect in at most two taxa. Thus the original construction's subsets of order n/log n are fully closed. The same global family retains its Θ(n log n) cardinality and its bound of at most a (1/3 + ε) fraction satisfiable by any tree.

Consequently, arbitrary sound rules using at most the guaranteed number of premises cannot add a quartet, even when applied adaptively for any finite number of steps.

A separate [threshold note](docs/threshold-note.md) proves a stronger mathematical guarantee of order n/√log n by a random-support estimate. **That note has Partial formalization and is outside the submitted main-paper claim.** Its deterministic support condition is included in the Lean targets; its probability proof is not.

## What is new and what is background

The new deduction is a support criterion for full semantic closure and its application to the unresolved closure question. Compatibility of slim families is Grünewald's published Theorem 1.1 (2012). The proof adjoins one quartet on a new support, checks that slimness survives, and applies that theorem. It does not claim a new proof of slim compatibility.

The formal definition uses actual finite binary trees, cluster-counting path distances, and the strict four-point criterion for displaying a quartet. The published theorem in this encoding is the explicit proposition SlimCompatibilityTheorem. All six semantic comparison targets keep it as a hypothesis. It is neither an axiom nor a discharged proof obligation.

The question concerns the small subsets in ASY's theorem. No claim is made about every larger compatible subset of the globally incompatible family.

## Files

| File | Purpose |
|---|---|
| [docs/paper.tex](docs/paper.tex) | Main mathematical draft; its fourteen deterministic statements match the Lean targets |
| [docs/paper.pdf](docs/paper.pdf) | Rendered main draft |
| [docs/threshold-note.md](docs/threshold-note.md) | Stronger threshold proof; outside the formal submission |
| [literature-search.md](literature-search.md) | Repository, branch, PR, and primary literature audit |
| [STATUS.md](STATUS.md) | Exact claim, dependencies, and remaining work |
| [VERIFICATION.md](VERIFICATION.md) | Statement map and reproducible check record |
| [lean/ClosedQuartets](lean/ClosedQuartets) | Concrete definitions and complete deterministic proof scripts |
| [lean/palomar/ClosedQuartets](lean/palomar/ClosedQuartets) | Independent Challenge, Solution, comparator, metadata |
| [SUBMISSION.md](SUBMISSION.md) | Prepared submission paths and future verification steps |
| [checks](checks) | Exact finite tests and static source checks |

## Evidence

The static check passes with fourteen exact matching targets, byte-for-byte copied Challenge definitions, zero solution holes, and zero custom axioms. The independent graph checker enumerates all unrooted binary trees on four through seven taxa and checks all 43,732 assignments on support families satisfying the criterion. It verifies 4,182,018 missing-support completion requests and confirms exact semantic closure in every case.

These checks provide source and finite mathematical evidence. They do not assert that Lean accepts the draft. The user requested no compilation.

Run from this directory:

    python checks/static.py
    python checks/verify.py --output checks/results.json

## Prior work and provenance

The audit covered main at 0960bcc7ac47dc7e28b8be676aaefecac5665507, all 286 PR records, 307 branch names, and sixteen broad branch root inventories on 29 November 2026, with final literature checks on 30 November. No earlier repository attempt at alon2014.3 or located literature resolution of this full-closure question was found. The separate sibling question alon2014.4 already had PR #198 and was excluded.

An AI agent drafted the argument, Lean source, paper, and tests. Another agent independently checked the source-paper scope, mathematical argument, and formal core. No human expert has checked the proof line by line. The reference directory fischer2025-perfect.3-fixing-taxon-extremum supplied the layout and pinned toolchain, not the mathematical argument. See the structured metadata for attribution and limitations.
