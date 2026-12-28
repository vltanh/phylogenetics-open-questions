# Source and scope audit

Reviewed on 29 November 2026. This is a focused primary-source audit, not an exhaustive novelty or priority search.

## Exact catalogue question

`zhai2017.7` asks for the rate category of a segment to depend on the preceding segment's category, yielding a phylogenetic-HMM-like extension without losing computational efficiency. It is **not** `zhai2017.1`, which concerns long indels, and is distinct from `zhai2017.2`, the iid-category segmentation marginal.

The proposal appears in the discussion, journal p. 710. The [author manuscript](https://www.stat.ubc.ca/~bouchard/pub/Zhai2017Poissonian.pdf), dated 17 January 2017, gives it on manuscript p. 32, lines 619–623. The authors already anticipate an efficient extension. Our claim is an explicit completion at their block-likelihood interface, including invisible rate transitions and an exact joint MAP algorithm.

## Primary sources inspected

1. **Yongliang Zhai and Alexandre Bouchard-Côté (2017), “A Poissonian Model of Indel Rate Variation for Phylogenetic Tree Inference.”** [DOI](https://doi.org/10.1093/sysbio/syx033); [author manuscript](https://www.stat.ubc.ca/~bouchard/pub/Zhai2017Poissonian.pdf). Its generative model uses a geometric segment count on the positive integers and conditional PIP blocks. The discussion explicitly proposes dependence between consecutive segment categories. The independent-category MAP discussion says empty segments may be ignored; that argument does not extend when deleting an empty segment changes the intervening category transitions.

2. **Original source implementation:** [yzhai220/geopip](https://github.com/yzhai220/geopip), inspected snapshot `2efd83a97fd277537fd9a518da1e722e18bd9200` (2017-12-16). The inspected `src/geopip_msa.py` implements the independent-category maximization route. This observation concerns that source snapshot, not every later implementation or unpublished project.

3. **Alexandre Bouchard-Côté and Michael I. Jordan (2013), “Evolutionary inference via the Poisson Indel Process.”** [DOI](https://doi.org/10.1073/pnas.1220450110); [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3557041/). PIP pruning and the normalized block law are supplied background. They are not rebuilt as a stochastic-process formalization here.

4. **Mehryar Mohri (2002), “Generic Epsilon-Removal and Input Epsilon-Normalization Algorithms for Weighted Transducers.”** [DOI](https://doi.org/10.1142/S0129054102000996); [author-affiliated publication record](https://research.google/pubs/generic-e-removal-and-input-e-normalization-algorithms-for-weighted-transducers/). General weighted epsilon elimination, semiring path methods, and all-pairs closure are classical. This manuscript proves the particular contractive sum and max statements it uses; it does not claim those ideas are new.

Focused searches for subsequent Markov-category GeoPIP work did not identify a specific matching published implementation. That search result does not establish absence or historical priority. The paper retains the source authors' credit for proposing the extension.

## Fidelity decisions

- `A` is an arbitrary finite row-stochastic transition matrix; `alpha` is any initial distribution. No stationarity or irreducibility restriction is added.
- A category transition occurs after **every** continued block, including an empty block. Labels are not redrawn only at visible boundaries.
- Segment count remains geometric on `Z ≥ 1`. The zero-column observation is therefore `alpha R rho e`, not the weight of a zero-block history.
- The source's fixed-alignment, fixed-tree block distributions are retained. Category dependence changes the label prior along segments; it does not introduce rate changes along phylogenetic branches.
- The normalized block-prefix row condition is explicit. Each row contains probabilities of disjoint exact outputs, so its sum is at most one. It is not assumed for arbitrary nonnegative scores.
- Sum-product output is the likelihood after summing all category and segmentation histories. Max-product output is joint MAP over those histories; category-marginal segmentation MAP is outside this claim.
- The PIP counterexample uses normalized Poisson length laws with three distinct positive means, a valid stochastic transition matrix, and a letter probability in `(0,1]`. Its strict inequalities are analytic, not inferred from numerical experiments.

## Established and remaining

The draft supplies exact infinite-history elimination, a unique finite recurrence, posterior latent-block first moments, a finite max closure with raw-history witnesses, and a concrete obstruction to discarding empty segments. The operation count retains quadratic dependence on alignment length for fixed category count and displays the extra category-matrix costs explicitly.

Joint alignment/tree inference, model fitting or biological-data performance studies, lineage-wise heterotachy, and a machine-checked executable refinement are not established. Lean compilation and Comparator execution were intentionally not performed for this reviewed draft.
