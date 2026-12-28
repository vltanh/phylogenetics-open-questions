# A unique CFN quartet likelihood crossing for small heterogeneity

For the equal mixture in Figure 2 of Štefankovič and Vigoda, fix any mean pendant probability \(C\) in \((0,1/2)\). For sufficiently small positive heterogeneity \(x\), the full optimized scores on \(T_1=12\mid34\) and \(T_3=14\mid23\) agree only at \(\alpha_c=x^2/(1/4-C+C^2+x^2)\). The strict comparison has the expected sign throughout the entire internal edge probability range. The fitted scores optimize all five edges of each candidate tree.

The proof combines a constrained Fisher profile near the star, analytic score maximizers near the crossing, and a quartet invariant away from the crossing. The equality itself follows by the source's leaf relabeling. The theorem leaves unrestricted admissible \(x\) open. Exploratory multistart fits sometimes gave asymmetric pendant values, so the draft uses the symmetric star only as the common limiting point.

## Source and prior work

- The exact question is Supplementary Remark 4, p. 121. The exact equality is Supplementary Section 2.1, Theorem 5. The fraction in main-text p. 116 uses the plus sign on \(C^2\), as does the derivation from Theorem 5. Supplementary Equation (1) prints a minus sign. [Štefankovič and Vigoda, main text and supplement](https://www.cs.rochester.edu/~stefanko/Publications-new/J11.pdf)
- The source's Section 2.3 works with leading terms near the star. The new proof controls the exact optimized crossing there and the rest of the internal probability range.
- An exact-ID and semantic search covered the repository and open and closed PRs. PRs #449 and #832 concern the separate common-composition and tempering questions. PR #1023 covers a generic fixed-input CFN quartet solver. Hill and Rodriguez's algebraic critical-point method gives fixed-data computations, while uniqueness here concerns a continuous family of symmetric data distributions and every internal probability. [PR #1023](https://github.com/vltanh/phylogenetics-open-questions/pull/1023) · [Hill and Rodriguez](https://doi.org/10.1145/3712023.3712028)

## Files and checks

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Draft Lean definitions](lean/CfnCritical/Defs.lean) and [eight target statements](lean/CfnCritical/Main.lean). Each proof body is unfinished. The abstract Fisher argument is represented by its explicit coefficients and bounds.
- [Exact rational checks](checks/verify.py) for the folded mixture, the invariant, the swap, and the Fisher coefficients and signs. Run with `python3 checks/verify.py`.
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) with [SHA-256 checksum](submission/SHA256SUMS). It pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean elaboration, kernel verification and Comparator are deferred.

Daniel Štefankovič and Eric Vigoda posed the question and proved the exact equality. The-Anh Vu-Le directed the investigation. OpenAI Codex developed the small-heterogeneity proof and prepared the draft and checks.
