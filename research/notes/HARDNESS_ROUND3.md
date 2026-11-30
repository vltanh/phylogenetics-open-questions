# Hardness research: third batch

## Selection

This batch continues the hardness work with different questions. The base is
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. Open pull requests through #40 were
screened before selection, including both earlier hardness continuations (#28
and #37). Work already covered there was excluded. The repository now stores
`questions.tsv` and research directories at its root; the older `random-notes/`
prefix is absent.

Three agents investigated separate questions in parallel. The 1992 alignment
question received first priority for age. The 2012 triplet question offered a
concrete approximation question left after a published hardness result. The
2021/2022 network question offered a short route to a constructive
characterization and a restricted hardness boundary.

| Question | Direction selected | Prior result that must be credited |
| --- | --- | --- |
| `pevzner1992.2` | Hardness for one-letter strings and a supplied metric arbitrarily close to uniform | General guide-selection intractability was already described in the later literature; this is a restriction of the input model. |
| `jansson2012-complexity.6` | Exact common-outgroup optimization and the worst-case performance of BUILD | General MinIS NP-hardness and exponential algorithms were published in 2016/2018. |
| `wawerka2021.2`, repeated as `wawerka2022.2` | Joint switching-pruning feasibility and optimization of surviving marked vertices | The authors already distinguish leaf pruning from degree-two contraction and identify the failure of their general-network DP. |

## Results and next boundaries

| Directory | Established in the draft | What remains beyond it |
| --- | --- | --- |
| [pevzner1992.2-one-letter-star-hardness](../../drafts/pevzner1992.2-one-letter-star-hardness/) | For every fixed `l>=4`, exact guide selection is NP-complete on length-one strings with supplied costs `D,D+1,D+2`, for any fixed `D>=2`. The metric can be arbitrarily close to uniform. Every optimum uses the distinguished hub, and its excess over an explicit baseline equals the optimal within-block nonedge count. | The alphabet and metric table grow. Fixed-alphabet hardness and multiplicative approximation hardness are not established; the quadratic baseline prevents a direct ratio transfer. |
| [jansson2012-complexity.6-common-outgroup](../../drafts/jansson2012-complexity.6-common-outgroup/) | Every common-outgroup input has an exact linear-time solution with `OPTtotal=C(m,2)` and `OPTextra=C(m,2)-|R|`. BUILD has a total-triplet ratio `N/4-3/[4(N-2)]` on a linear-size input family, and additional-triplet ratio `(N-3)/2` on a dense family. The dense family is the common triplet set of two nonbinary trees. | These are worst-case losses for BUILD, not inapproximability of all algorithms. General MinIS approximability remains open in this package; no binary-input consensus extension is claimed. |
| [wawerka2021.2-switching-pruning](../../drafts/wawerka2021.2-switching-pruning/) | Prescribed simultaneous pruning is equivalent to root-to-taxon reachability after deletion, with a linear witness algorithm. An explicit binary, stack-free, reticulation-visible network has jointly prunable marked sets exactly equal to the independent sets of a cubic graph, with exact weighted optimum and approximation correspondences. | Marked optimization is auxiliary to the source's reconciliation score. Unary suppression and a corrected general-network deep-coalescence DP remain open. Independent optional-vertex flags cannot encode the exhibited dependencies. |

The alignment construction was strengthened from an empty distinguished row
to a one-letter row, from a single threshold to every additive threshold,
and down to the boundary metric costs `{2,3,4}`. The tree result was strengthened
from one counterexample to a complete tractable subclass, sparse instances,
and two-tree local consensus. The network result was strengthened from a
single-vertex test to arbitrary prescribed sets, literal binary promises,
all-switching correspondence, weights, and approximation transfer.

The three packages contain fifteen manuscript pages and fifty matching
Palomar targets. All finite enumerators, static interfaces, and metadata
checks passed; [VERIFICATION_ROUND3.md](VERIFICATION_ROUND3.md) records their
scope. [PALOMAR_ROUND3.md](PALOMAR_ROUND3.md) gives submission project paths
and reproducible source archives.

## Scope rules

All research claims are drafts. The Lean sources are mathematically and
textually reviewed without compilation, as requested. No Lean kernel,
Comparator, NanoDa, axiom-audit, publication-priority, or Palomar-acceptance
claim follows from the static checks. External hardness theorems are cited,
not inserted as custom Lean axioms. Each manuscript states its formalization
boundary and maps its formal statements to declarations.

## Other routes screened and parked

- **`gramm2003-consensus.31` (OPSM).** A row-anchor reduction gives three-element
  deletion conflicts, and hence a bounded-search algorithm in the deletion
  budget. However, Hochbaum and Levin (2013), Section 2.1, already give exactly
  that fixed-order covering formulation and the reduction to row-induced
  orders. A straightforward parameterized corollary was not promoted as a new
  research result. The source is
  <https://hochbaum.ieor.berkeley.edu/html/pub/Order-PreservingTransAlgorithms2013.pdf>.
- **`didier2011.1` (parametric parsimony).** Aggregating edges incident with
  observed vertices into unary costs compresses fixed-parameter optimization
  to the unknown vertices. An attempted monotone-cut argument assumed all
  unknown vertices were internal branching vertices. The original paper
  explicitly permits unknown leaves and known internal vertices, so that
  argument does not establish the requested general threshold bound. No new
  algorithmic complexity theorem is claimed from this route. Source:
  <https://doi.org/10.1007/s11538-010-9574-8>.
- **`vaniersel2008.1` / `.3` (restricted haplotyping).** A local finite-state
  approach did not resolve global haplotype sharing. The network agent moved
  to the switching-pruning problem rather than assert a local-to-global
  equivalence without proof.
- **`asano2012.6` (minimum spread).** Existing literature already attributes
  general hardness to a consecutive-ones reduction. It was excluded as a
  fresh hardness discovery.

The directories contain source notes, precise results, stopped approaches,
and remaining questions. A final verification receipt accompanies this ledger.
