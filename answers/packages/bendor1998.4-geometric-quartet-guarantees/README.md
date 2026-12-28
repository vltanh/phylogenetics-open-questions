# What the geometric quartet objective retains

**Claimed.** Ben-Dor et al. (1998), §7, p. 388 ask what score their SDP embedding followed by nearest-centroid clustering guarantees. Every deterministic implementation that uses only the aggregated objective coefficients, labels and record count has worst-case approximation ratio zero. This holds on unit-confidence inputs with at most one observation on each four-set and with every taxon represented.

A randomized estimator with this information has worst-case expected ratio at most one third. A uniformly relabelled tree attains one third in the full class of such estimators. For the uncapped geometric algorithm the paper also proves exact recovery on sign-consistent input and gives a signed-Laplacian certificate for recovering a split from an approximately optimal embedding.

The construction places observations on two binary prefix hierarchies. All aggregate pair coefficients cancel, yet one caterpillar agrees with almost all observations and another agrees with a vanishing fraction. The proof places copies of these profiles inside whatever tree the deterministic algorithm selects. Implementations that consult individual quartets to resolve ambiguities have additional information.

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex)
- [Exact executable checks](checks/verify.py). Run `python3 checks/verify.py` from this directory.
- [Lean definitions](lean/QuartetGeometry/Defs.lean) and [verified proof bodies](lean/QuartetGeometry/Results.lean)
- [Palomar metadata](lean/palomar/QuartetGeometry/formalization.yaml), [Challenge](lean/palomar/QuartetGeometry/Challenge.lean) and [Solution](lean/palomar/QuartetGeometry/Solution.lean)

The checks enumerate base quartet profiles for parameters one and two, exhaust all generating directions and pair coefficients for parameter three, and enumerate all 1,296 unit-weight lifted four-sets for parameter one. All 14 original Lean targets compile and pass con-ron, NanoDa and Lean comparison. The whole-library audit checks 82 public/private/generated declarations with only standard axioms. Lean covers XOR permutations of binary shells, scalar coefficient cancellation, finite color fibers, score identities, limiting ratio arithmetic, the packing inequality, the local objective identity and the rounding threshold. The manuscript supplies the prefix-tree realization, induced-caterpillar packing, label-symmetry argument and spectral proof. The full estimator and recovery theorems are reviewed manuscript arguments, not claimed as complete Lean formalizations. No external registry submission or human peer review is recorded.

The 1998 algorithm and the catalogue question are linked below. Symmetry averaging and the signed SDP certificate have classical precedents. Prior work proves general approximation resistance under the Unique Games Conjecture, and other algorithms give positive results for sampled quartets. The obstruction here is unconditional for the published coefficient projection.

[Catalogue question](https://github.com/vltanh/phylogenetics-open-questions/tree/main/questions/bendor1998.4) · [Ben-Dor et al.](https://doi.org/10.1089/cmb.1998.5.377) · [Chatziafratis and Makarychev, Appendix C](https://arxiv.org/abs/2212.12765) · [Arvanitakis et al.](https://arxiv.org/abs/2604.17461)

[Verification and scope report](docs/REPORT.md) · [Measured receipts](checks/kernel-verification.json) · [Attribution](docs/CREDITS.md) · [Reproducible submission](SUBMISSION.md)
