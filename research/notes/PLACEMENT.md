# Theoretical placement questions

Source audit and research priorities, 29 November 2026. The starting catalogue
contains 167 theoretical entries in the `placement` hub. This selection favors
older questions with a precise mathematical objective and an identifiable use in
placement analysis. Dates below are the dates of the source questions, not claims
of priority for the mathematics in these drafts.

## Selected questions

| Priority | Question | Source year | Target and reason |
| --- | --- | ---: | --- |
| 1 | `mccoy2013.1` | 2013 | Exact rarefaction expectations for balance-weighted phylogenetic diversity. A finite-sample formula would remove Monte Carlo error from the expectation calculation and address the authors' stated obstacle with fractional moments. |
| 2 | `pplacer.1` | 2010 | Integrate positional uncertainty in EDPL. The useful target is continuous placement uncertainty: pplacer already integrates positions when computing posterior edge probabilities. |
| 3 | `matsen2013-closest-leaf.3` | 2013 | Identify a broad class in which PAM cannot stop at a suboptimal reference subset, and obtain a quantitative stopping certificate. The initial leaf-supported target was strengthened to arbitrary finite interior placements on ultrametric trees. |

The directories for these questions record the precise verified scope and the
remaining questions. A result for piecewise-uniform densities is not a proof for
every likelihood density; a result for ultrametric trees is not a classification
of all phylogenetic trees. General identities and earlier algorithms are credited
to their sources. Formal verification alone does not establish novelty.

## Draft results and remaining work

| Package | Result | Remaining scope |
| --- | --- | --- |
| [BWPD rarefaction](../../drafts/mccoy2013.1-bwpd-rarefaction/) | Exact finite-sample expectations for arbitrary edge-additive split-count scores; concave-score depth monotonicity; exponent-one unbiasedness exactly when every positive-length edge has twice its smaller-side population count at most the sample depth. | Compact fractional-moment formulas, variance and error bounds, probabilistic placement generation, and extrapolation. |
| [Continuous EDPL](../../drafts/pplacer.1-continuous-edpl/) | Exact integration for uniform segments and vertex atoms; midpoint loss `(1/3) sum_e length_e mass_e^2`; a sharp `h/3` raw error bound and a postorder evaluation prototype. | Likelihood-derived nonuniform densities, certified histogram approximation, and biological calibration. |
| [Ultrametric PAM](../../drafts/matsen2013-closest-leaf.3-ultrametric-pam/) | A one-swap local optimum is global for nonnegative finite placement demand, including interior points, on arbitrary finite ultrametric dendrograms; the quantitative gap is at most `abs(S minus O) times epsilon`, with a uniform scoring-error extension. | Nonclock trees, continuous demand measures, and a complete characterization of local traps. |

Each package follows the reference layout: a manuscript and PDF in `docs/`, a pinned
Lean project in `lean/`, independent computations in `checks/`, and a standalone
Palomar Challenge, Solution, comparator configuration, and metadata. The repository
workflow builds the proofs and submission targets, enforces the axiom allowlist,
checks statement alignment, runs the computations, and runs the comparator with
NanoDa. Verification status is recorded in each package.
The workflow pins NanoDa commit `8de7e0c4ed3052745a7f8725164efd9e76d84c56`
and Rust `1.90.0`; reproducing the comparator locally requires `nanoda_bin` on
`PATH` and working bubblewrap support.

## Source corrections and alternatives

| Question | Finding | Decision |
| --- | --- | --- |
| `pplacer.1` | The paper's equation (1) already integrates attachment position and pendant length. Its unpursued extension follows the EDPL formula, equation (4). | Correct the question's scope and work on continuous-position EDPL. |
| `matsen2013-edge-pca.2` | The authors' software documents `guppy lpca`, including invariance to edge subdivision. | Record the existing implementation; do not present length PCA as a new algorithm. |
| `matsen2013-closest-leaf.1` | The catalogue already records the reduction to tree p-median and the polynomial-time algorithm, with PARNAS as a later application. | Do not reprove tractability as an open-problem solution. |
| `matsen2013-closest-leaf.2` | PARNAS provides a practical exact algorithm; further speed improvements require a specific comparison and computational model. | Defer until there is a concrete improvement over that baseline. |
| `munch2008-barcoding.2` | Correcting for species absent from a database requires a specified model for unsampled species. | Defer model selection; age alone does not supply a well-defined theorem. |
| `misa.7` | Identifiability of mixture constituents is a precise alternative, but the observation model and unavoidable symmetries need a separate audit. | Reserve as a next target if a selected track stalls. |

## Primary sources

- Matsen, Kodner and Armbrust (2010), [pplacer](https://doi.org/10.1186/1471-2105-11-538),
  especially equations (1)--(4) and the sentence following equation (4).
- Evans and Matsen (2012), [The phylogenetic Kantorovich--Rubinstein metric for
  environmental sequence samples](https://pmc.ncbi.nlm.nih.gov/articles/PMC3405733/),
  for spread placements and tree-distance integral identities.
- McCoy and Matsen (2013), [Abundance-weighted phylogenetic diversity measures
  distinguish microbial community states and are robust to sampling
  depth](https://doi.org/10.7717/peerj.157), Discussion and Appendix.
- Matsen, Gallagher and McCoy (2013), [Minimizing the Average Distance to a
  Closest Leaf in a Phylogenetic Tree](https://doi.org/10.1093/sysbio/syt044).
- Matsen and Evans (2013), [Edge Principal Components and Squash
  Clustering](https://doi.org/10.1371/journal.pone.0056859), and the authors'
  [length-PCA implementation documentation](https://matsen.github.io/pplacer/generated_rst/guppy_lpca.html).
- Markin et al. (2023), [PARNAS: Objectively Selecting the Most Representative
  Taxa on a Phylogeny](https://doi.org/10.1093/sysbio/syad028).
- Draganov et al. (2025), [Ultrametric Cluster Hierarchies: I Want 'em
  All!](https://proceedings.neurips.cc/paper_files/paper/2025/hash/ba1293b663ddd4a29c6854e4d3bf766a-Abstract-Conference.html),
  for prior optimal ultrametric clustering algorithms.
