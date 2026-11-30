# Post-2000 research batch: priorities and scope

This batch selects three theoretical questions from `questions.tsv`, dated
2010–2012. Each question has a separate directory following the
`drafts/fischer2025-perfect.3-fixing-taxon-extremum` layout. Three agents developed the
results in parallel and cross-reviewed the mathematical scope.

## Priority order

| Priority | Question | Reason for selection | Result and boundary |
| --- | --- | --- | --- |
| 1 | [Jansson–Lemence–Lingas, 2012](https://doi.org/10.1137/100811489), `jansson2012-complexity.5` | An explicit counterexample can settle a broad approximation claim without a complexity assumption. | [Optimal-coloring BUILD](../../drafts/jansson2012-complexity.5-unbounded-color-build/) has an unbounded ratio for every coloring tie choice. Exact worst-case growth remains open. |
| 2 | [Asano et al., 2012](https://doi.org/10.1016/j.ins.2012.01.038), `asano2012.2` | The authors identify compact intervals and hashing as a route to a practical faster algorithm. | [Certified interval comparison](../../drafts/asano2012.2-certified-interval-rf/) proves exact multiset RF output, finite collision/retry bounds, and a rectangle-query bound. The optimized implementation and network preprocessing still need a formal runtime refinement. |
| 3 | [Allman–Holder–Rhodes, 2010](https://doi.org/10.1016/j.jtbi.2009.12.001), `allman2010.3` | The five-taxon model permits exact elimination and a characterization of a whole exceptional family. | [Filtered five-taxon fibres](../../drafts/allman2010.3-filtered-five-taxon-fibres/) characterizes all positive-fidelity interior preimages when both cherries have equal pendant parameters. Exactly one equal cherry remains outside the proved result. |

Age, a concrete proof route, and impact were considered together. The first
priority resolves the original constant-factor question; the other two packages
record substantial progress without marking their broader questions solved.

## Verification and reproduction

Every package contains a LaTeX manuscript and PDF, a pinned Lean/Mathlib project,
standalone Palomar Challenge and Solution modules, metadata and comparator
configuration, a full-library axiom audit, and independent exact Python checks.
The source definitions copied into each Challenge are checked for equality with
the library. Only the standalone Challenges contain intentional proof placeholders.

The [PR](https://github.com/vltanh/phylogenetics-open-questions/pull/10) runs a
separate verification job for each package. The jobs build the actual modules,
audit all project declarations, check metadata and copied definitions, run the
independent checks, and compare/replay the proofs in Lean, NanoDa and con-ron.
Per-package `checks/verification-status.md` records the checked revisions and
actual results. A diagnostic concatenation used while fixing the fibre project
never substitutes for these normal verification gates.

## Recorded continuations

The BUILD README records a possible recursive amplification, explicitly
unverified and excluded from its paper and Palomar statements. The RF paper
separates its proved certificate/query results from the proposed fast refinement.
The fibre package records candidate algebra for exactly one equal cherry in
`research/UNVERIFIED-single-cherry.md`, outside the paper and Challenge.

The submission files are prepared for Palomar; no registry submission or
independent human review is claimed.
