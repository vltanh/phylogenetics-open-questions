# Calibrated distance tests for ECToBlob

Draft answer to [ectoblob.6](../../../questions/ectoblob.6.json). It gives finite-valid p-values for mean-distance and log-det star and positive-gap cut tests, and proves consistency for Bonferroni ECToBlob when the population contrast geometry holds. A grafted ultrametric example supplies an obstruction to unrestricted four-point log-det cuts.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and verification record](docs/RESEARCH.md)
- [Distance tests](src/distance_tests.py) and [synthetic checks](checks/verify.py)
- [Lean verification](lean/README.md) and [standalone Palomar source](SUBMISSION.md)

Run `python -B checks/verify.py`. The distance input ordering is ab, cd, ac, bd, ad, bc. Use the star score without a gap or supply a positive gap for the specified cut score. Weighted log-det takes six tables from the same loci and weights, plus the effective sample size computed from those weights. The prototype uses rational matrix elimination and floating-point score evaluation. The calibration applies to exact scores under the sampling assumptions and the consistency theorem uses the paper's post-star selection.

Lean proves the cut cone characterization, the deterministic radius inversion and the outgroup sum identities. The manuscript contains the probabilistic calibration, determinant perturbation bound, reconstruction proof and population examples.
