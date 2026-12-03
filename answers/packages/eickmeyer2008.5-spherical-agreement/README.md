# Spherical NJ–BME agreement and disagreement for every tree shape

Every unrooted binary topology with at least five leaves has a strictly positive spherical region of neighbor-joining agreement inside its balanced minimum evolution cone, and a strictly positive region of disagreement. An exact five-leaf witness for each outcome lifts through any sequence of cherry expansions. The proof applies both to the ambient positive orthant and to the uniform sphere after removing the pendant-shift subspace.

Certified integer classifications and finite-sample confidence comparisons also separate the caterpillar from every other shape at seven and eight leaves under both conventions. For example, the orthant intervals at seven leaves are [0.77577, 0.80359] for the caterpillar and [0.80905, 0.84054] for the three-cherry shape. At eight leaves, the caterpillar upper bound is 0.63465 and every competitor's lower bound is at least 0.65765. The joint interval failure bound is below 1/16384 under independent uniform random words. The theorem about positive volumes is deterministic. The finite-sample rankings use the confidence guarantee, and a deterministic ranking at these or larger leaf counts remains open here.

## Source and prior work

- Conjecture 6.3, p. 10, concerns more than six leaves. Section 5 and Table 3 report the ambient positive-orthant sampling convention. Sections 3 and 4 quotient the common leaf-shift lineality for geometric descriptions. Taking the orthogonal projection of orthant samples gives a different measure from the uniformly distributed quotient direction. [Eickmeyer, Huggins, Pachter and Yoshida](https://doi.org/10.1186/1748-7188-3-5)
- The original Table 3 gives sample estimates for seven and eight leaves. The present package adds an exact integer classification scheme with cell uncertainty, a total variation bound for sampling discretization, and simultaneous probability intervals. It also proves outcome positivity for every individual topology.
- Exact-ID and semantic searches of the repository and open and closed PRs found related NJ cone computations and Gaussian reconstruction probabilities. PR #806 addresses centered or specified-mean Gaussian reconstruction-error probabilities for a different question. The conditional BME agreement comparison here uses zero-mean sampling and counts both algorithms' output. [PR #806](https://github.com/vltanh/phylogenetics-open-questions/pull/806)

## Files and checks

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Integer sampler](checks/sample.cpp), stored counts, and [rational verifier](checks/verify.py). The runs draw random words from the operating system. Recorded counts are included and the original random stream is not archived. A fresh run draws a new sample. Compile with `g++ -O3 -std=c++20 -o sample checks/sample.cpp` and run `./sample 7 120000 orthant /dev/urandom`; the mode can also be `quotient`. The recorded runs used GCC 16.2.1, with no third-party numerical libraries.
- [Lean definitions](lean/SphericalAgreement/Defs.lean) and [eight draft statements](lean/SphericalAgreement/Main.lean) for shift invariance, cherry expansion, the strict five-leaf witnesses, the conditional error bound and the recorded interval separations. The paper connects the local statements to all topologies and to the confidence model. All eight proof bodies remain unfinished.
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean elaboration, kernel verification and Comparator are deferred.

Kord Eickmeyer, Peter Huggins, Lior Pachter and Ruriko Yoshida posed the conjecture and supplied the original numerical estimates. The-Anh Vu-Le directed the investigation. OpenAI Codex developed the cherry lifting proof and sampling certificate and prepared the draft and checks.
