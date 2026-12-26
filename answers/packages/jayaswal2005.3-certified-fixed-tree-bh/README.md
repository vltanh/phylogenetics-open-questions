# Certified fixed-tree likelihood maximization in the Barry–Hartigan model

[Jayaswal, Jermiin and Robinson](https://doi.org/10.1177/117693430500100005) ask for a global search over the edge-joint Q matrices of a fixed topology. The package uses the equivalent unrestricted rooted stochastic parameterization and maps the results back to Q, including zero marginals.

Normalized upper row corners give a simultaneous multiplicative bound on all pattern probabilities. An exact rowwise pruning bound and a capped-simplex likelihood relaxation sharpen it. Rational branch-and-bound yields a certified score interval at any stopping point and reaches any positive requested per-site tolerance. Exact algebraic optimization gives a closed-domain maximizer in principle. A strictly positive global fit is fixed by the published BH update. A boundary optimizer may give a supremum on the strictly positive domain. This does not describe the basins of the original iteration.

Separate binary and four-state tripod constructions give strict local maxima with unequal likelihoods. Each leaf uses all four letters in the four-state example. Small rational smoothing of the observed frequencies gives full-support data that still have local optima of different values.

    python checks/verify.py
    python checks/package.py

The exact reference verifies the caps and row extrema, a globally certified two-leaf fit, 32 budgeted search splits on a binary tripod, the inward derivative signs, and the four-state likelihood ordering and hidden-label symmetry. It uses rational products and is intended for small inputs. The exact real-algebraic step and the full-support perturbation are mathematical arguments in the paper.

The package pins Lean v4.37.0-rc1, Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, and Palomar schema v0.4 at 99c678e569c7c4c0772db297c5ddd5e4c9b6322e with SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.

[TeX](docs/paper.tex) · [PDF](docs/paper.pdf) · [Theorem map](docs/theorem-map.tsv) · [Palomar source](submission/palomar-source.zip)

Seven draft Lean proofs remain unfinished. Lean and Comparator execution were deferred.

Vivek Jayaswal, Lars S. Jermiin and John Robinson posed the question. The-Anh Vu-Le directed this work for Formal Phylogenetics. OpenAI Codex developed the arguments, exact checks, and draft Lean statements.
