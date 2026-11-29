# Sequence alignment estimation: research record

Date: 2026-11-29. Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection

This pass prioritizes explicit mathematical questions from the alignment hub. The
repository stores `questions.tsv` and its research directories at the root; the
requested `random-notes/` paths refer to that layout before the repository split.
The package reference is `fischer2025-perfect.3-fixing-taxon-extremum/`.

| Priority | Question | Reason for selection | Delivered scope |
| --- | --- | --- | --- |
| 1 | `waterman1984.1` | A 1984 conjecture with a concrete algorithmic obstruction. | Exact worst-case growth of the literal, unpruned candidate set; pruned and average-case versions remain open. |
| 2 | `kececioglu1993.5` | A 1993 approximation question about an explicitly specified heuristic. | A complete obstruction for general graphs; the original pairwise-trace promise remains open. |
| 3 | `zhai2017.2` | An explicit missing exact algorithm with a useful statistical output. | Exact marginalization over all segmentations of a fixed alignment, including unbounded empty blocks. |

Three agents develop the problems independently; the integrating agent checks
the source interpretation, mathematical arguments, paper-to-Lean statements,
and packaging. A failed direction is recorded rather than renamed as a solution.

## Outcomes and next choices

The highest immediate practical value is the GeoPIP likelihood evaluator: it
implements the original authors' proposed reduction, uses no empty-block cutoff,
and provides posterior latent-block counts. The oldest selected question,
Waterman's candidate-growth conjecture, admits an exact worst-case
characterization. The trace investigation reaches a precise partial result and
stops at the original input promise, rather than spending an unbounded effort
on an unsupported stronger claim.

| Directory | Result | Remaining question |
| --- | --- | --- |
| `waterman1984.1-candidate-growth/` | Exact prefix costs, candidate membership and cardinality for identical inputs and constant pairing-cost inputs, including fully mismatching homopolymers; a fixed strictly concave gap law produces maximal raw historical sets and cubic retrospective enumeration. | Distribution-specific expected growth and the separately pruned/suspended algorithm. |
| `kececioglu1993.5-greedy-trace-obstruction/` | With three rows and weights in `{1,2,4}`, every complete least-loss run scores 8 while the exact optimum is `max(2n+4,8)`. | A guarantee or counterexample satisfying the original pairwise-trace promise and source-component restriction; simple variants. |
| `zhai2017.2-exact-segmentation-marginal/` | Exact infinite-segmentation resummation, a finite `O(m n²)` arithmetic algorithm after PIP pruning inputs, and posterior count moments. | Integration with tree/alignment search, empirical performance, and correlated categories. |

The catalogue marks the first two as `partial` and GeoPIP as `claimed`, following
the repository's draft-result convention. All three verification entries are
`Partial`: complete proof scripts have been reviewed, but no Lean kernel has
accepted them in this pass. These are separate mathematical-scope and
machine-verification assessments.

For a further pass, first run the supplied kernel and Comparator checks, then
benchmark GeoPIP within the published inference pipeline. A new theoretical
trace attempt should preserve the pairwise promise from its first construction.
An average-case Waterman theorem needs an explicit input distribution before
either an upper bound or a counterexample can answer it.

## Prior work and exclusions

- [PR #17](https://github.com/vltanh/phylogenetics-open-questions/pull/17)
  already develops homogeneous-GTR likelihood separation, uniform-cost edit
  normalization, and metric/hypermetric alignment bounds. This pass does not
  reproduce those projects.
- [PR #22](https://github.com/vltanh/phylogenetics-open-questions/pull/22)
  records stalled metric-alignment and binary-indel hardness approaches. They
  are not the starting point of this pass.
- Longest-common-subsequence asymptotics and unrestricted model-consistency
  programs remain important, but have no credible short route to a complete
  theorem identified in this pass.

## Source audit

### Waterman

[Waterman (1984), pp. 335–336](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-053.pdf)
defines the raw candidate set by the optimality of a newly introduced unit
deletion. The later paragraph separately proposes deleting or suspending
candidates. Those are different objects.

[Miller and Myers (1988), p. 98](https://publications.mpi-cbg.de/Miller_1988_5426.pdf)
already report empirical cubic behavior, particularly on similar sequences, and
give improved algorithms. Accordingly, an exact counterexample here is a
formal worst-case analysis, not the first observation of poor behavior. An
average-case statement requires an input distribution; the raw-set result alone
does not settle `waterman1984.2` for the further pruned algorithm.

### Maximum weight trace

[Kececioglu (1993)](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf)
specifies the heuristic in Section 4.2 and asks about its approximation factor
in Section 6. Page 108 defines immediate sequence precedence, and pages 109–110
restrict the developed algorithm to pairwise alignment graphs. The source
supercomponent restriction is material.

An initial pairwise-trace family defeats unrestricted global least-loss but
fails against the original source restriction: exact computations find optimal
outputs. That route was rejected. Adding explicit guards defeats both rules,
but violates the pairwise-trace promise. The final paper and Lean statements
therefore concern the general-graph extension only. This does not rule out all
variants or all constant-factor algorithms (`kececioglu1993.4`).

### GeoPIP

[Zhai and Bouchard-Côté (2017)](https://doi.org/10.1093/sysbio/syx033),
Equation (3) and the discussion of efficient inference, define a positive
geometric number of independently generated segments. They explicitly propose
eliminating empty blocks before dynamic programming and leave that calculation
to future work. The intended contribution here completes that route. Generic
geometric-series resummation and sum-product dynamic programming are prior
mathematics, not new claims.

## Verification policy

The three independent Challenge/Solution pairs contain 60 targets: 22 for
Waterman, 12 for trace alignment, and 26 for GeoPIP. Static checks synchronize
copied definitions and theorem signatures. The metadata follows the v0.4 schema.
The papers include maps from their numbered statements to Lean declarations.
All 17 PDF pages were rendered and visually inspected. Each question directory
includes a deterministic submission archive with its pinned project and metadata.

Exact computations cover 1,524 identical-input and 66 mismatching-homopolymer
Waterman cases; all optimal and greedy tie outcomes on 24 trace graphs;
5,461 GeoPIP raw-history codec examples, 63 rational finite models, 248
truncated raw-series checks with geometric tail bounds, 21 PIP-interface
checks, and 756 optional segment-posterior comparisons. Each package records
the detailed counts and runnable checks. These checks corroborate the
mathematics; they do not prove unrestricted claims or establish kernel acceptance.

The requested deliverables are reviewed Lean drafts. Lean compilation,
Comparator, and alternate-kernel checking are not run in this pass. Static
source checks and independent finite computations do not establish kernel
acceptance. Each package must state that boundary and give reproduction
commands for the remaining checks. Intentional theorem placeholders are
restricted to the independent Palomar Challenge; proof libraries and Solutions
must contain complete proof terms without admitted results.

Research papers and code are AI-written drafts. No human peer review,
exhaustive novelty certification, Palomar registration, or submission acceptance
is claimed.
