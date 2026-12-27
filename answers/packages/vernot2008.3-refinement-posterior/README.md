# Conditional duplication probabilities on shared polytomy refinements

The draft addresses `vernot2008.3`. It conditions on fixed gene and species trees and uses the daughter occupancy sets of Vernot et al. to track each duplication call on a shared random resolution. An exact subset algorithm computes the normalizer, event marginals and samples under a uniform labelled or Yule–Harding–Kingman prior. Optional split weights account for binary LCA duplications and losses inside the resolution. The model does not generate dated gene trees through a birth–death or coalescent process.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Draft theorem statements](lean/RefinementPosterior/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 checks/solve.py checks/example.json --sample 3` to see posterior masses and topology draws. The JSON input lists the polytomy's `children` and the queried `events`. The `left` and `right` sets in each event are the two daughters' occupied child labels. Optional `like_dup` and `like_sort` values are likelihoods in `[0,1]` and may be exact fraction strings. With no annotation, leave both at one. The model is either `PDA` or `YHK`.

For optional binary LCA cost weighting, use `projected_genes` with each gene leaf named by its immediately ancestral child of the polytomy. A leaf outside the polytomy's descendants is `null`. Gene forks are two-element lists. Set `duplication_weight` and `loss_weight` to the desired per-event factors. The solver reports zero evidence mass for incompatible constraints and then omits marginals and samples.

`python3 -B checks/verify.py` compares the inference and weights against independent enumeration of labelled trees. Eight Lean targets have explicit unfinished proofs. Lean and Comparator compilation were deferred.
