# Four-point signal, noise and quartet recovery

Under a strict-clock multispecies coalescent and Jukes–Cantor model, the two raw Hamming gaps determine the unrooted quartet decision. The manuscript gives the signal-to-noise ratio, rate limits, finite error bounds, a nondegenerate bivariate Gaussian limit, and a joint generating function that integrates each locus’s shared genealogy before combining loci. [Question](../../../questions/aliatimis2025.4.json) · [Manuscript](docs/paper.pdf)

Run `python -B checks/verify.py` for exact fixed-genealogy and star checks and numerical checks on balanced and comb species trees. The nonstar reference uses double precision. Lean verifies the finite site support, decision, covariance projection and covariance identities. [Source archive](submission.zip) · [Verification instructions](SUBMISSION.md)
