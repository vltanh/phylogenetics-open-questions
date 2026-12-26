# Sharp costs of correcting Haar tree proposals to the Yule law

**Result status: Partial.** This package addresses catalogue question **bhatt2026.2** with an exact limitation of one specified tropical topology proposal. It also records existing literature that already supplies direct biologically meaningful sampling constructions.

## Result

Draw `n` independent Haar-distributed coordinates in the 2-adic integers, form the binary prefix tree, and suppress unary vertices. Retain the labelled, nonplane rooted topology. This proposal is the normalized-matrix variant `(a_i, 1)`; **it is not identified with the source paper's general random-matrix Algorithm 2 or finite-integer implementation**. Branch-length distributions are outside this result.

For the Haar proposal `Q_n` and Yule–Harding target `P_n`, the largest likelihood ratio is

\[
M_n=\max_T\frac{P_n(T)}{Q_n(T)}
=\frac{2^{n-1}\prod_{j=1}^{n-1}(2^j-1)}{n!(n-1)!}.
\]

**The maximizers are exactly the caterpillar topologies.** This gives the following costs.

- The optimal exact rejection rule has overall acceptance probability **`1/M_n`**, requiring `M_n` independent proposals on average.
- Independence Metropolis–Hastings started at any labelled caterpillar has exact total-variation error `(1 − p_n)(1 − 1/M_n)^t`, where `p_n = 2^(n−1)/(n!(n−1)!)`.
- Importance-weight second moments are at least `p_n M_n`. Summing over all maximizing states strengthens this to `2^(n−1) M_n / (2(n−1)!)` for the usual labelled state space. The stronger formal corollary assumes the classical `n!/2` caterpillar count explicitly.
- The envelope has the explicit lower bound `2^(n(n−1)/2)/(n!(n−1)!)`, so this correction cost is `2^(n²/2 − O(n log n))`.

At **20 leaves**, `M_n ≈ 8.0284 × 10^26` and the optimal rejection acceptance is approximately **`1.2456 × 10^−27`**. The all-caterpillar importance second-moment bound exceeds **`1.7301 × 10^15`**. These are rounded displays of exact rational values, available in [reference-values.json](checks/reference-values.json).

This result applies to the stated proposal and correction methods. Direct Yule generators remain available.

## Exact importance cost

On labelled topologies the second moment divided by the contribution of all caterpillars tends to a limit between 9.31069473180 and 9.31069473182. The proof splits at the root, counts unordered label splits and bounds the reciprocal tail of the normalized second moment. The rational checker computes the enclosure and compares the recurrence with independent enumeration. This asymptotic statement is in the paper. The Lean result covers the lower bound under the explicit caterpillar-count hypothesis.

## Prior work and remaining question

[Skums (2026), Theorems 2–3](https://arxiv.org/abs/2610.23963) gives the Haar topology mass formula and a direct random-measure construction of all Aldous beta-splitting topology laws with `beta > −1`, including Yule. That positive sampling subproblem is already answered in the literature. [Crane (2013), Section 3.6](https://doi.org/10.1214/ECP.v18-2872) supplies the finite-versus-infinite dislocation distinction for the remaining beta range.

The generic increasing-subtree extremal principle and independence-sampler arguments are credited to the relevant literature. The proposed new contribution is their sharp, explicit all-size application to Haar-to-Yule correction, with equality cases and algorithmic consequences. See [SOURCES.md](SOURCES.md) for the search and attribution details, and [the scope notes](REPOSITORY_AUDIT.md) for assumptions.

The broader request for useful tropical sampling under general evolutionary topology and branch-length models remains open. The package does not claim a new direct Yule sampler or a distributional identification for Bhatt et al.'s entire Algorithm 2.

## Paper and proof package

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/HaarCorrection/Defs.lean), [tree extremum proof](lean/HaarCorrection/Extremal.lean), and [finite probability arguments](lean/HaarCorrection/Probability.lean).
- [Independent Challenge](lean/palomar/HaarCorrection/Challenge.lean) and [matching Solution](lean/palomar/HaarCorrection/Solution.lean).
- [Palomar archive](palomar-submission.zip), [submission instructions](SUBMISSION.md), and [metadata](lean/palomar/HaarCorrection/formalization.yaml).
- [Exact checks](checks/verify.py) and [rational cost calculator](checks/correction_costs.py).

The formal finite-law interface explicitly assumes the cited normalized labelled Haar and Yule mass formulas. It does not assume an extremum, acceptance probability, or stationarity. The code proves the ratio identity from the formulas, the tree extremum, and the correction statements. For the stronger importance corollary, the classical labelled-caterpillar count is an additional explicit background hypothesis. The paper states the same boundaries.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The rational tests enumerate binary shapes, evaluate proposal and target laws with labelled multiplicities, compare the rejection envelope and iterate the full finite Markov kernel. They check extremizers, total variation and invalid inputs.

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 lean/scripts/sync_submission.py
python3 checks/correction_costs.py 4 10 20
python3 checks/build_archive.py
```

The paper's Section 4 gives the theorem correspondence. All numbered new mathematical claims have matching targets, with the stated classical interfaces. The geometric waiting-time expectation, asymptotic-notation interpretation, stochastic model realizations, and executable refinement are separately identified background boundaries.

[Apache-2.0](LICENSE).
