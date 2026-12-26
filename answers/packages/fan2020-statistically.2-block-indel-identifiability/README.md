# Finite ancestral mixtures under bounded-fragment indel dynamics

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal model assumes a stochastic transition function with the backward equation, composition and continuity conditions, finite local events and finitely supported initial differences. Existence of that chain is separate. This is identification from the entire descendant distribution for a known transition law and time. It does not give a stable inverse on arbitrary signed laws or a practical reconstruction sample bound.

Question: **`fan2020-statistically.2`**. Original question status: **Partial**.

## Result

A known continuous-time string process identifies every finitely supported
ancestral probability law from its whole descendant-string distribution at any
known finite time, provided:

- Each current state has finitely many event outcomes.
- An event increases string length by at most a fixed finite number `B`.
- The total event rate at a string `x` is at most `C(1 + |x|)`.
- Its stochastic transition function has the usual Chapman–Kolmogorov and
  backward Kolmogorov properties.

The actual theorem is stronger: the transition operator is injective on all
finite signed initial measures. Unknown finite mixture supports and weights are
therefore identifiable, after combining repeated ancestral states. Events may
depend on the entire current string; reversibility and bounded total rates are
unnecessary. Deletions may be as long as the current string.

A genuine block example inserts `01` at every gap, deletes individual letters
and consecutive triples, and replaces `0` by `1`. Its rates grow without bound
with string length, and a one-way generator edge rules out reversibility with
a positive measure on all states. The result consequently reaches beyond the
bounded-rate and reversible cases already treated by Fan–Roch (2018).

## Proof and exact boundary

Finite generator expansions of an initial signed packet have size at most
`M + k B` and variation at most

\[
\operatorname{var}(v)(2C)^k\prod_{j<k}(1+M+jB)
\leq \operatorname{var}(v)[2C(M+B+1)]^k k!.
\]

The finite backward equation gives the complete derivative ladder. If an
evolved signed law vanishes, Chapman–Kolmogorov makes it vanish at all later
times. Taylor's theorem and the factorial bound extend this zero interval
backwards in finitely many steps; right continuity then recovers the initial
law. These steps are proved in the Lean source; analyticity and injectivity
are not assumptions in its transition-function interface.

The standard path-space construction/nonexplosion argument and the published
Fan–Roch tree-consistency theorem are cited background outside the new formal
targets. See [COVERAGE.md](COVERAGE.md) for every target and boundary.

## Why this remains Partial

The original authors ask for constructive techniques extending their efficient
TKF91 inference. This package proves an identifiable class and supplies a
terminating finite-candidate separation procedure using credited adaptive
uniformization. It gives no polynomial-time or practical conditioning bound,
no efficient decoder over all unknown-length strings, and no joint inference
of rates, elapsed time, or tree. Unbounded insertion-length laws and latent
fragment models that are not Markov on the observed string remain open.

The observation is the full unaligned string, not just length or fixed word
counts. Identifiability concerns the population law, not exact recovery from
one descendant sample.

## Contents

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Research and prior-work audit](RESEARCH.md), including the parked older
  alignment-sampling route and excluded repository attempts.
- [Formal coverage](COVERAGE.md) and [verification notes](VERIFICATION.md).
- `lean/BlockIndel/`: definitions and complete proposed proof scripts.
- `lean/palomar/BlockIndel/`: independent Challenge, exact Solution targets,
  Comparator settings, and formalization metadata.
- `checks/verify.py`: exact rational event/expansion checks and certified
  descendant-law separation examples, plus source synchronization checks.

## Reproduce the checks

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
python3 lean/scripts/sync_challenge_defs.py --check
```

The [exact certificates](checks/results.json) test generator states, signed expansions and separation of ancestral mixtures. The library and Solution contain no admissions.

## Attribution

Fan–Roch's [2020 paper](https://doi.org/10.1007/s11538-020-00693-3) supplies the
question; their [2018 paper](https://doi.org/10.1214/18-EJP165) supplies the
previous identifiability classes and the general consistency theorem.
The continuation method is classical, including
[Nelson's analytic vectors](https://doi.org/10.2307/1970331).
[Van Moorsel–Sanders (1994)](https://doi.org/10.1080/15326349408807313) supplies
adaptive uniformization; it is not claimed as a new algorithm here.

[Local verification](PALOMAR.md) lists the project, Comparator configuration and commands. The [manifest](MANIFEST.json) records the contents of the [archive](submission.zip).
