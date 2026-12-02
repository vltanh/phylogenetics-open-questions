# A sharp scalar calibration for Weighbor's additivity score

For a prespecified true cherry of original leaves under independent JC69 sites, the limiting law of twice Weighbor's additivity score is a weighted sum of independent $\chi^2_1$ variables. Its largest weight $\lambda_{\max}$ gives the largest scalar $1/\lambda_{\max}$ whose scaled null score has conservative $\chi^2_{N-3}$ upper tails. This scalar applies to the same weighted residuals as the original score. [Bruno, Socci, and Halpern (2000), Eq. (3) and Appendices 1–2](https://doi.org/10.1093/oxfordjournals.molbev.a026231)

The paper proves $\lambda_{\max}\le N-3$. Positive binary trees can come arbitrarily close to equality, which makes the original $1/(N-3)$ factor the largest uniformly conservative choice under this criterion. Near a star, the tree-specific factor approaches one. Sample covariance of the aligned-site mismatch contrasts gives a consistent estimate using the original variance weights. These claims concern the first-step Add score for a prespecified cherry. The combined score with Pos and later, adaptive joins remain open.

The replay checks 36 path covariances by exact state enumeration and compares three six-taxon examples using 200,000 Gaussian limit draws. At the 5% chi-square cutoff, the calibrated near-star score rejected about 5% and the original factor about 0.004%. The unscaled score rejected about 10.2% in the clustered example. A separate simulated alignment tests the empirical fit.

- [Draft PDF](docs/paper.pdf), [TeX](docs/paper.tex), and [primary-source comparison](docs/sources.md)
- [Initial-stage calibration](checks/calibrate.py), [replay](checks/verify.py), and [recorded results](checks/results.json)
- [Draft Lean](lean/WeighborGamma/Core.lean) and [standalone Palomar source archive](palomar-source.zip)

The Python reference requires the pinned NumPy version in `requirements.txt`. Run `python3 -B checks/verify.py` from the package directory. The callable `fit_pair` accepts an integer taxon-by-site array with common nucleotide encoding 0–3 and two distinct candidate row indices. It returns the original Add, the estimated contrast spectrum, and the proposed factor with and without clipping at one.

Seven Lean proofs remain unfinished. They state the kernel identity, centering, cancellation, the eigenvalue bound, tail calibration, the equality criterion, and the clustered limit. The manuscript supplies the JC69 probability limit, the strictly positive binary refinement of the cluster, and the consistency argument. Lean and the Comparator have not been compiled.

Bruno, Socci, and Halpern posed the question and supplied the score. Bulmer and the work he cites give the distance covariance formulas. OpenAI Codex derived and documented the calibration under The-Anh Vu-Le’s direction.
