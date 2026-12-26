# Literature · Confidence sets for more than four taxa

Steel's 1989 thesis answered Cavender's 1978 question. Theorem 8.7 establishes finite-sample confidence collections converging to the true binary tree for fixed interior parameters. Theorem 8.15 combines quartet confidence sets on arbitrary taxon sets and gives polynomial-time membership tests. [Cavender (1978)](https://doi.org/10.1016/0025-5564(78)90089-5) · [Steel, Section 8](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/msteel_thesis.pdf)

This package supplies two further procedures under the original independent binary-character model.

- **Validate one independently proposed tree.** A binary tree on n taxa has a defining collection of n−3 quartets, the smallest possible size. Fit a candidate and choose these quartets on training sites. Require all calls to pass on independent validation sites at the full nominal level. Any incorrect proposal contains at least one false call. Cavender's parsimony margin and a consistent paired-character sign test are both available. The procedure reports the candidate or abstains.
- **Evaluate many trees on all observations.** Simultaneous pair bands define a full confidence collection. Each candidate has a linear feasibility test in edge lengths. With rational endpoints, at most 2n−2 rows suffice to certify exclusion; verification uses integer coefficients and rational products. The optional time budgets give simultaneous coverage over all sample sizes.

A five-taxon worked example recovers the proposed tree using 200 training and 900 independent validation sites, with a paired validation p-value of 1.51 × 10⁻⁷. A separate noiseless example supplies a four-row exact certificate against an incorrect topology. [Manuscript](docs/paper.pdf) · [LaTeX](docs/paper.tex)

## Reproduction

Run the following command in this directory with Python 3.9 or later.

```sh
python3 checks/verify.py
```

The check enumerates all 1,068 binary topologies on four through seven taxa, verifies uniqueness and minimality after each possible certificate deletion, checks a 243-point quartet parameter grid, and exercises exact rational binomial tails and path witnesses. The reference code accepts signs +1 and −1 and uses taxon zero as the anchor. The exact infeasibility fallback enumerates circuits and is intended for small examples. [Candidate inference](checks/confidence.py) · [Full-data bands and certificates](checks/bands.py)

## Draft status

The 17 Palomar targets have **uncompiled** Lean sources. Four direct proof holes remain in the minimal-witness theorem, binomial composite-null calibration, local power bound, and sparse Farkas certificate. The formalization represents tree topologies by their rooted clade sets after designating a reference leaf. The publication includes the rendered paper, reviewed derivations, code, static source and schema checks, and a standalone package. Formal elaboration and kernel verification remain pending. [Audit](docs/REPORT.md) · [Metadata](lean/palomar/ManyTaxa/formalization.yaml)

The standalone ref is `packages/cavender1978.1`. The Lean project root is `lean`, and the Comparator configuration and metadata are under `palomar/ManyTaxa`.
