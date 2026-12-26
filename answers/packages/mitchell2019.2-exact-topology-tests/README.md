# Exact topology tests with a least-favorable star

**Question:** `mitchell2019.2`, Mitchell–Allman–Rhodes (2019), Section 8.

**Result:** for the likelihood-ratio test of one specified MSC topology against the union of the three tree topologies, the star maximizes every null upper-tail probability at every finite sample size. A single exact multinomial calculation therefore calibrates the whole composite null. The proof extends to independent, nonidentically distributed observations: each of the two rival probabilities may differ, provided each is at most `1/3`.

This gives exact finite-sample tests for both comparisons proposed in Section 8. Section 8 also suggests using Theorem 3.1 for an approximation. The draft’s mathematical contribution is the exact calibration, with novelty and specialist review still open.

## Use

```sh
python checks/exact_tests.py 6 24 0 --alpha 1/20
python checks/verify.py
python checks/audit.py
```

The command returns exact rational inclusive-tail p-values for each specified topology and for the star, plus a retained-topology confidence set. Counts must be nonnegative integers from the stated independent categorical model. For `(6,24,0)`, the first and third topology p-values are approximately `4.1803e-7`, the second is `1`, and the star p-value is approximately `6.2705e-7`. For `(4,4,4)`, all are `1`.

The tests compare topologies **within** the three-ray model. The source’s `T1/T3` goodness-of-fit tests use the whole simplex as the encompassing model. Failure to reject the star leaves both resolved and unresolved relationships possible.

## Paper and proof

- [Draft paper](docs/paper.pdf), [LaTeX source](docs/paper.tex).
- [Definitions](lean/ExactTopology/Defs.lean) give the actual finite independent-observation expectation recursion and the continuous likelihood supremum.
- [Lean proofs](lean/ExactTopology/Main.lean) proves the uniform probability bound, profile monotonicity, and discrete calibration.
- [Palomar files](lean/palomar/ExactTopology/) include an independent Challenge, matching Solution, comparator configuration, and v0.4 metadata.
- [Submission archive](submission.zip) contains the full package and license.
- [Verification record](VERIFICATION.md) records the independent rational checks and machine validation.

All four numbered new results and the hard-test identity have explicit Lean counterparts in the paper. The closed-form MLE is credited to equation (4) of the source paper, and the multinomial aggregation identity is classical background. Neither is hidden as a hypothesis of the new likelihood-ratio domination theorem. The Python implementation is independently checked and is not claimed to be extracted verified code.

## Verification status

The pinned Lean build, ten canonical and Solution axiom checks, and independent Lean Comparator passed. The exact checker reproduced 1,330 states, 2,280 replacements, 3,731 likelihood comparisons, 400 null-tail comparisons, 216 calibration checks, and nine nonidentical schedules.

Reproduce the pinned build from `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ExactTopology/comparator.json
```

The local Comparator run disabled NanoDa in a temporary configuration because the executable was unavailable. The distributed configuration retains NanoDa.

The submission project path is `mitchell2019.2-exact-topology-tests/lean`; the metadata is `palomar/ExactTopology/formalization.yaml` relative to that project. Run `python checks/package.py` from this directory to recreate and byte-check the archive.

## Selection and scope

The statistics catalogue contains 574 entries, including 434 theoretical entries whose status is not `solved`. Existing work was checked against open PRs. The first priorities in this batch were the older `yang1994-statistical.3` and `mckenzie2000.1`; this 2019 problem was selected because a full finite-sample argument removes the branch-length nuisance parameter and yields an executable exact test. `davidson2020.1` was selected separately for its counting algorithm and extremal characterization. Each question is packaged in its own directory and PR.

The result includes all sample sizes, zero counts, and the ray endpoints. It excludes dependent loci and fractional quartet weights. It also does not cover the larger class in which the nominated probability is merely the largest but a rival can exceed `1/3`. Large-sample computational optimization and power comparisons remain further work.

## Sources and credits

- Mitchell, Allman and Rhodes (2019), [doi:10.1214/19-EJS1576](https://doi.org/10.1214/19-EJS1576), full text and Eq. (4) inspected.
- Sayyari and Mirarab (2018), [doi:10.3390/genes9030132](https://doi.org/10.3390/genes9030132), existing polytomy tests.
- MSCquartets documents the T1/T3 goodness-of-fit tests and the Pearson chi-square star test. [MSCquartets reference manual](https://cran.rstudio.org/web/packages/MSCquartets/refman/MSCquartets.html)

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed and reviewed the mathematical argument, code and manuscript. No independent human line-by-line review is claimed. Apache-2.0; see [LICENSE](LICENSE).
