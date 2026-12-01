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
| `kececioglu1993.5-greedy-trace-guarded/` | With three rows and weights in `{1,2,4}`, every complete least-loss run scores 8 while the exact optimum is `max(2n+4,8)`. | A guarantee or counterexample satisfying the original pairwise-trace promise and source-component restriction; simple variants. |
| `zhai2017.2-exact-segmentation-marginal/` | Exact infinite-segmentation resummation, a finite `O(m n²)` arithmetic algorithm after PIP pruning inputs, and posterior count moments. | Integration with tree/alignment search, empirical performance, and correlated categories. |

Updated2026-12-01: the catalogue marks Waterman1984.1 Solved from verified Altschul1987 literature, the trace contribution Partial, and GeoPIP Claimed. Our Waterman generalization and constant-pairing extension remain Claimed. PR31 remains open for its other Partial packages. The
pinned Lean builds, transitive axiom audits, and both Comparator kernels
passed for all six packages in this round.

Benchmarking GeoPIP within the published inference pipeline. A new theoretical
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

Altschul’s [1987 thesis, Chapter III pp44–45](https://hdl.handle.net/1721.1/102708), already gives the identical-homopolymer construction and linear historical candidate counts. The source and actual-alignment proof have now been verified; the literal historical question is Solved / Literature. Strict unit-subadditivity is explicit in our exact post-diagonal formula, avoiding affine-equality degeneracy in the source wording. Our broader characterization and constant-pairing extension remain Claimed. The fresh Waterman replay passes all22 targets, an enforcing182-declaration audit and both actual kernels. The mixed PR stays open for the genuine Partial questions.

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

## First-pass verification and shared policy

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

The package archives contain the audited sources and pinned manifests.
Comparator accepted all 144 targets with Lean and NanoDa. The independent
Challenge files retain their intended theorem placeholders.

Research papers and code are AI-written drafts. No human peer review,
exhaustive novelty certification, Palomar registration, or submission acceptance
is claimed.

## Second pass: different questions

The continuation adds three different question directories to the same draft
PR. Three agents again work independently, with the integrating agent reviewing
the mathematics, source interpretation, implementation, and proof interfaces.
The oldest selected question is from 1993. Problems already covered by other
open PRs, and questions with a published resolution found during source review,
are excluded from new research claims.

| Priority | Question | Result and reason to pursue it | Boundary |
| --- | --- | --- | --- |
| 1 | `gusfield1993.1` | An inexpensive input-specific certificate: if terminal MST weight is `M` and terminal diameter is `D`, every evolutionary tree costs at least `(M+D)/2`. Thus the MST ratio is at most `2M/(M+D)`, improving the original worst-case factor. A star family makes the bound sharp using only these summaries. | Metric tree measure; pairwise distances must satisfy the stated distance laws. Stronger endpoint-path bounds can use more of the distance matrix. |
| 2 | `akutsu2000.2` | A relative-entropy inequality and feasible clone rounding give a PTAS reduction for background-proportional pseudocounts. Fixed rational mass and effectively sublinear rational schedules of polynomial numerical height inherit the published no-PTAS result. | The original question covers more scoring conventions. Linear or larger mass, non-background priors, and integrated Bayesian scores remain open here. Complexity-theory machinery is a paper argument, with its exact analytic and combinatorial premises supplied in Lean. |
| 3 | `zhai2017.7` | Finite-state Markov rate categories admit exact empty-block elimination, fixed-alignment likelihood evaluation, a posterior count moment, and joint MAP history reconstruction. | The alignment, phylogeny, and category parameters are supplied. The complexity claim counts arithmetic operations after block likelihoods are available. |

### Strengthening and rejected shortcuts

The MST development constructs covering walks from arbitrary labelled trees;
it does not assume the desired traversal bound as an input. Sharp examples
include literal insertion/deletion distances between homopolymers. That string
realization allows the alphabet to grow with the number of terminals; it is
not a fixed-DNA-alphabet sharpness claim. A distance matrix having an abstract
additive-tree representation alone does not prove that its internal vertices
are realizable as strings, so no such shortcut is used for an alignment
optimality assertion.

The stronger MST certificate accepts a supplied family of weighted terminal
cuts dominated by the distance matrix. If their total weight is `L` and the
residual matrix has MST weight `N` and maximum entry `R`, it gives
`OPT >= L + (N+R)/2`. The residual need not satisfy the triangle inequality:
shortcutting occurs only in the original metric. Exact additive-tree splits
give the tree's total weight, while optimality among actual ancestral strings
requires a string-valued realization. A rational certificate checker verifies
every input inequality and the resulting bound. Optional numerical LP weight
selection affects strength only; the separation-based polynomial claim is for
a supplied polynomial-size cut family, not an implicit enumeration of all cuts.

The pseudocount reduction lets duplicate input rows choose their starts
independently. Convex rounding produces an actual feasible original alignment.
The multiplicative entropy bound avoids requiring a positive constant lower
bound on the optimum. Exact integer-product comparisons supply the polynomial
rounding algorithm on the binary uniform-background hardness instances; an
unspecified exact-real oracle is not used. The extension to effective sublinear
mass schedules uses a replication factor depending only on the requested PTAS
tolerance. Its dependence on inverse tolerance need not be polynomial.

The Markov-category development sums actual category-labelled block histories,
including leading, interior, and trailing empty segments. It also records why
deleting all empty segments is invalid for MAP with correlated categories:
an empty segment can supply a necessary category transition. The implementation
uses constant-size next-hop updates during max-product closure, preserving the
claimed cubic dependence on category count instead of copying whole witness
paths inside that loop.

### Second-pass source audit

- [Gusfield (1993), Section 3.2](https://csiflabs.cs.ucdavis.edu/~gusfield/multmaster.pdf)
  asks for an input-specific bound under the evolutionary tree measure with
  the optimal topology unknown. Later fixed-topology tree-alignment work is a
  distinct problem. Edge doubling, metric shortcutting, and general Steiner
  bounds are classical ingredients, not asserted discoveries of this draft.
- [Akutsu, Arimura, and Shimozono (2007), Sections 4 and 6](https://www.jstage.jst.go.jp/article/imt/2/2/2_2_514/_pdf)
  supplies the binary uniform-background hardness theorem and repeats the
  pseudocount question from the 2000 paper. The draft states precisely which
  plug-in pseudocount convention its reduction covers.
- [Zhai and Bouchard-Côté (2017), discussion](https://www.stat.ubc.ca/~bouchard/pub/Zhai2017Poissonian.pdf)
  explicitly proposes dependence of each segment category on the preceding
  category. Resolvent and max-product elimination are established methods;
  the result here instantiates them with complete raw-history bookkeeping for
  this model.
- `waterman1992.2` is a literature correction, not a new result. The original
  two-parameter `O(nm × number of regions)` target is explicitly matched by
  [Pachter and Sturmfels (2004), Section 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC528961/),
  which also credits XPARAL. The
  [XPARAL documentation](https://www.cs.ucdavis.edu/~gusfield/xparall/xparalhtml/node2.html)
  gives the corresponding amortized per-region bound. The catalogue is marked
  `solved` with these sources, without creating a new proof package for an
  already addressed question.

### Continuation status

The new mathematical-scope entries are `claimed` for the MST certificate and
Markov-category GeoPIP, and `partial` for the pseudocount classification.
Verification remains `Partial` for all three: independent statement packages,
source review, and finite computations do not establish Lean kernel acceptance.
Each directory contains its own source audit, exact formal-coverage map,
remaining questions, and reproducible package checks. The continuation also
corrects the first GeoPIP package's metadata author name to Yongliang Zhai and
rebuilds its archive; its mathematics is unchanged.

The continuation adds **84 independent targets**: 27 MST, 22 pseudocount, and
35 Markov-category GeoPIP, bringing the six-directory PR to **144 targets**.
Its three papers total 20 PDF pages, all rendered and visually inspected.
Static audits check independent definitions, theorem signatures, and source
replay where used; all metadata is checked against the official v0.4 schema,
and archives are checked against the final source files.

Independent computations include 225 indel distances, 70 extremal homopolymer
families, 1,160 enumerated spanning trees across 32 nonnegative graph cases,
and 54 weighted-tree cut decompositions for MST certificates; 23,040 copied-row
alignments, 69,120 exact group comparisons, 360 optimum comparisons and 38,144
approximation-transfer checks for pseudocounts; and 54 full augmented systems,
108 raw-series layers, 18 complete raw MAP enumerations, and 15 iid reductions
for Markov GeoPIP. The exact four-terminal cut example improves the lower bound
from 6 to 7 and certifies the MST optimum. These are finite checks of the code
and formulas, not substitutes for the general proofs or for kernel acceptance.
