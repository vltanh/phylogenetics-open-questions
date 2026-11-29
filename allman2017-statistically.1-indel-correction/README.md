# Exact count contrasts for a finite insertion–deletion channel

Question **`allman2017-statistically.1`**, from Allman, Rhodes and Sullivant
([2017](https://doi.org/10.1089/cmb.2015.0216)): derive rigorous model-based k-mer
corrections using an explicit indel process.

**Result: a partial answer for an observed ancestor–descendant channel.** For an
independent uniform ancestral sequence, independent symmetric substitutions,
Bernoulli deletions and at most one uniform insertion per ancestral position,
overlapping one- and two-mer count contrasts give exact observable moments and
an explicit, unique inverse for all nonsaturated parameters. Insertions and
deletions may have arbitrary probabilities; no small-rate approximation is used.

The proposed result is in [the paper](docs/paper.pdf), with [LaTeX](docs/paper.tex),
a source-reviewed Lean draft and an independent Palomar Challenge/Solution.
**Lean has not been compiled.** Kernel verification, Comparator, NanoDa and human
peer review remain pending. No Palomar submission or acceptance is claimed.

## Formula and observation regime

Map uniform DNA to signs by `A,C → +1`, `G,T → −1`, or work directly in the
two-state symmetric model. Let `F_k(S)` be the sum of products of the signs in
every overlapping k-mer; this is a fixed linear contrast of its count vector.
Let `p` be survival, `ρ` substitution correlation, `u` the probability of one
inserted letter, and `m ≥ 2` the observed ancestor's length. Then

```
a = E[F_1(X) F_1(Y)] / m       = pρ
b = E[F_2(X) F_2(Y)] / (m − 1) = (pρ)²(1 − u)
r = E[length(Y)] / m           = p + u

h = b / a²
u = 1 − h
p = r − 1 + h
ρ = a / p
```

The exact feasible region is `a > 0`, `0 ≤ b ≤ a²` and
`a ≤ r − 1 + b/a² ≤ 1`. It includes `u = 1`, where `b = 0`.
The expected values average over the random ancestor and the mutation channel.
They are **not conditional formulas for an arbitrary fixed input sequence**.

Population moments can be estimated from independent replicated, observed
ancestor–descendant loci. This package does not prove single-sequence consistency,
unknown-ancestor leaf-to-leaf distance estimation, tree-metric additivity, or a
general indel-model solution. A bounded Bernoulli insertion channel is not TKF91.

## Why created adjacencies do not bias the formula

The proof uses the actual finite product probability distribution. After
conditioning on an indel history, an original sign that occurs in exactly one
window has mean zero; an inserted sign without an original partner does too.
Thus only exactly homologous windows survive the expectation. The formal generic
window theorem permits any fixed finite indel history independent of the letters
and substitution multipliers. For two-mers in the stated
channel, consecutive original sites form a descendant bigram exactly when both
survive and the possible insertion between them is absent. All other observed
adjacencies cancel exactly in the cross-moment.

The Lean proof includes the raw count-vector identity, weighted active-slot
count identity, finite-distribution orthogonality, adjacency characterization,
history averaging, inverse and complete feasible-region characterization.
The formal output sequence is represented by ordered active slots. Refinement
to an emitted Lean `List`/`String` is not formalized; the independent checks
compare this representation with ordinary overlapping counts in emitted strings.

## Prior work and selection

[Daskalakis and Roch (2013)](https://doi.org/10.1214/12-AAP852) already use centered
block correlations for reconstruction with indels. The first-order centered
correlation is established; the proposed contribution here is the exact
overlapping two-mer cancellation and simultaneous inverse for this finite channel.

[Hera et al., WABI 2025](https://doi.org/10.4230/LIPIcs.WABI.2025.16) and its
[2026 journal version](https://doi.org/10.1186/s13015-026-00299-9) already give
indel-rate estimators in a different model. Their theoretical counts refer to
ancestral spans with prescribed mutation histories; their 2026 inversion uses
nonuniform base composition. We do not claim to be the first indel-rate
estimators. Our exact observables, uniform-random-ancestor expectation, and
bounded insertion model distinguish the present result. The conditional
orthogonality argument is classical; its application and inversion require
further novelty and human review.

[Fan, Legried and Roch (2022)](https://doi.org/10.1214/22-AAP1805) explain why
fixed-k count data require care: a correct population expectation does not imply
consistent reconstruction from one arbitrarily long sequence.

The question had no draft directory or matching PR in the checked repository
snapshot. See [source audit and remaining work](docs/source-audit.md).

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/audit.py
cd docs
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```

The exact enumeration passed **82 channel parameter cases**, **56,914 weighted
emitted-string outcomes**, **33,825 slot/string identities**, **1,872 inverse
parameter triples**, and **2,312 feasible/infeasible moment triples**. It counts
the actual overlapping words in emitted strings before comparing with formulas.
All arithmetic is rational. Results are in [checks/results.json](checks/results.json).
See the [verification record](docs/VERIFICATION.md) for the completed checks and
the precise boundary of formal coverage.

`python3 checks/estimate.py pairs.tsv` is a small streaming moment-estimator
prototype for independent replicated observed ancestor–descendant DNA pairs.
The TSV requires `ancestor` and `descendant` columns and a common ancestor length
of at least two. It reports infeasible empirical moments explicitly and does not
silently truncate them to the parameter space. Finite-sample accuracy and
practical phylogenetic performance are not established.

For later kernel verification, with Lean and Mathlib pinned to `v4.37.0-rc1`:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/IndelMoments/comparator.json
```

Those Lean commands are provided for the next verification stage and have not
been executed in this work. `lean/scripts/build_submission.py` produces a
deterministic source archive after the static audit passes. The project path for
Palomar is `allman2017-statistically.1-indel-correction/lean`.
The prepared [submission archive](submission/indel-moments-palomar.zip) includes
the paper and complete project, with its checksum in `submission/SHA256SUMS`.

## Layout

| Path | Contents |
| --- | --- |
| `docs/` | Paper, source audit and scope record |
| `lean/IndelMoments/Defs.lean` | Actual finite distributions, windows and observed counts |
| `lean/IndelMoments/Fourier.lean` | Finite independence and the conditional sequence/statistic bridge |
| `lean/IndelMoments/Channel.lean` | Active-slot count bridge and exact indel moments |
| `lean/IndelMoments/Recovery.lean` | Exact inverse and feasible moment region |
| `lean/palomar/IndelMoments/` | Independent Challenge, Solution, Comparator and v0.4 metadata |
| `checks/` | Exact emitted-string enumeration and estimator prototype |

The-Anh Vu-Le directed the work. OpenAI Codex wrote the proposed proof, manuscript,
Lean draft and checks. Source review by a separate agent does not constitute Lean
kernel verification. Apache-2.0, following the repository license.
