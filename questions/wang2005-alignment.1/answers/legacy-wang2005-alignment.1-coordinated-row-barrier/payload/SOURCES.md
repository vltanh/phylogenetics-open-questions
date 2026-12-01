# Primary sources, related work and scope

| Source inspected | What it establishes here |
| --- | --- |
| Wang and Li (2005), [primary PubMed abstract](https://pubmed.ncbi.nlm.nih.gov/15852503/), [DOI 10.1142/S021972000500103X](https://doi.org/10.1142/S021972000500103X) | EGMA starts with progressive alignment and exhaustively tests gap insertion, deletion and shuffling, accepting the best improving operation. It explicitly lacks a global guarantee. Full article retrieval failed; the catalogue supplies the specific multirow suggestion. |
| Repository [`questions.tsv`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), row `wang2005-alignment.1` | The selected theoretical question asks for moves such as simultaneous insertions in several rows. The present result studies a stronger, precisely defined arbitrary-row-realignment neighborhood. |
| Kececioglu and Starrett (2004), [Aligning alignments exactly](https://doi.org/10.1145/974614.974626), primary abstract | Exact profile alignment and its hardness are established. This package does not claim either as new; its family is easy to optimize globally. |
| Zhang (2003), [A Local Improvement Algorithm for Multiple Sequence Alignment](https://etd.ohiolink.edu/acprod/odb_etd/r/etd/search/10?clear=10&p10_accession_num=ohiou1049485762), Ohio University thesis, primary abstract | Local-search portions of unbounded size, approximation and simulated annealing were already proposed. The full thesis was not inspected; no absence-of-results claim is inferred from its abstract. |
| Soto et al., [Heuristics for multiobjective multiple sequence alignment](https://pmc.ncbi.nlm.nih.gov/articles/PMC4959375/) (2016), primary full text | Describes neighborhood and perturbation heuristics and empirical performance; no matching sharp coordinated-row metric theorem was found in the retrieved text. |
| [Repository PR 107](https://github.com/vltanh/phylogenetics-open-questions/pull/107), `berger1991.1-bipartition-refinement` | Previously worked four-singleton bipartition-refinement counterexamples and score-cone classification. Read to avoid reproducing its question or claiming novelty for local traps generally. |
| Lenhof, Morgenstern and Reinert (1999), *An exact solution for the segment-to-segment multiple sequence alignment problem*, [DOI 10.1093/bioinformatics/15.3.203](https://doi.org/10.1093/bioinformatics/15.3.203), retrieved primary text | Direct branch-and-cut answer to the alternative-optimization direction in `dialign2.3`; excluded from new theorem work. |

Searches included exact question IDs across repository branches and PRs, and
combinations of “multiple sequence alignment”, “local search”, “local optimum”,
“row”, “realignment”, “neighborhood”, “approximation ratio”, “k-row” and the
original article title. They found no identical formula, but are a bounded
bibliographic screen rather than an exhaustive novelty certificate.

## Proposed contribution and what is background

The proposed contribution is the full row-budget characterization for the
separated two-homopolymer family with positive metric costs and arbitrary
multiplicity and length. Literal profile preservation, all output widths,
imbalance, endpoint optimality and an explicit attaining move are included.

Sum-of-pairs scoring, local-search limitations, column-set representations,
finite-set counting, and exact arithmetic are established ingredients. No new
generic complexity theorem, general aligner, or biological performance finding
is claimed. The original article's fine implementation details and defaults are
not inferred from the available abstract.
