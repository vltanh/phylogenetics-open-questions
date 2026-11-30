# Exact complete ancestral reconstruction in the homogeneous binary model

**Catalogue question:** `gascuel2014.2` — **Partial**.
**Theorems for the stated model:** **Claimed**.
**Lean:** mathematically and source reviewed, **uncompiled**. No kernel, Comparator, or NanoDa verification is claimed.

For any rooted binary tree with `n` observed leaves, a uniform binary root state, and the same independent edge-flip probability `p ∈ [0, 1/2]` on every edge, we characterize the optimal probability of recovering **every internal vertex state, including the hidden degree-two root**. The same value governs joint recovery of all edge endpoint-change indicators.

The exact value is independent of tree shape:

\[
P_1=1,\qquad P_2=1-p,\qquad
P_n=(1-p)^2P_{n-1}+2p(1-p)^3P_{n-2}.
\]

This gives an exact evaluator using `O(log n)` rational arithmetic operations. Bit costs grow with the exact output; this is not a constant-bit-cost claim.

For arbitrary changing tree shapes and parameters:

- If `n p_n² → λ < ∞`, then optimal success tends to `exp(−5λ)`.
- Optimal success tends to one **if and only if** `n p_n² → 0`.
- Optimal success tends to zero **if and only if** `n p_n² → ∞`.
- For `0 ≤ p ≤ 1/10`, the explicit error is `|log P_n + 5 n p²| ≤ 20 n p³ + 3 p`.

The target is the full vector of vertex states or edge **endpoint disagreements**. It does not include unobserved substitution counts or event times along edges. Accuracy is averaged over generated leaf data, not conditioned on a fixed observed pattern. MAP ties are counted correctly: a decoder selects one history; multiplying by the number of maximizers would overstate success.

## Prior work and what is claimed

[Gascuel and Steel (2014)](https://doi.org/10.1093/sysbio/syu010), p. 432, ask for stronger theory of complete ancestral reconstruction and state-change locations. [Steel (1993), Theorem 7.1](https://doi.org/10.1016/0166-218X(90)90058-K), already gives the topology-independent binary parsimony enumeration. The MAP/parsimony connection is classical; [Steel and Penny (2000)](https://doi.org/10.1093/oxfordjournals.molbev.a026364) credit Goldman (1990). [Steel and Penny (2005), Proposition 9.5.1](https://doi.org/10.1093/acprof:oso/9780199297306.003.0009), already provides a sufficient rare-change scale in an unrooted, reference-leaf model.

Those ingredients are credited and re-proved as needed. The claimed contribution is the **exact complete-history Bayes accuracy, the sharp constant five, and both threshold converses**, for the entire homogeneous binary class. The audit found no earlier statement of this consequence in the checked primary literature or repository. Absence in a search does not prove priority; this remains a research draft.

The broad question is **Partial** because heterogeneous edge channels, larger alphabets, nonuniform root priors, selected-edge losses, and continuous-time event histories remain outside the result. The unrooted reference-leaf convention differs from the hidden-root convention used here.

## Contents

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Draft manuscript and source |
| [COVERAGE.md](COVERAGE.md) | Exact manuscript/Lean correspondence and boundaries |
| [docs/selection-audit.md](docs/selection-audit.md) | Repository history, all-state PR, and primary-literature audit |
| [docs/research-ledger.md](docs/research-ledger.md) | Established results, discarded routes, and remaining questions |
| [docs/verification.md](docs/verification.md) | Exact check counts and independent reviews |
| [src/accuracy.py](src/accuracy.py) | Exact matrix evaluator and numerical logarithm evaluator |
| [lean/CompleteHistory](lean/CompleteHistory) | Proof sources, from actual assignments through asymptotic laws |
| [lean/palomar/CompleteHistory](lean/palomar/CompleteHistory) | Independent Challenge, Solution, comparator, v0.4 metadata |
| [SUBMISSION.md](SUBMISSION.md) | Submission package and commands |

## Reproduce the checks

From this question directory, use Python 3. The exact mathematical checks use
only its standard library; `verify_package.py` additionally requires `jsonschema`:

```sh
python3 checks/verify.py
python3 checks/independent_review.py --compact
python3 lean/scripts/sync_targets.py --check
python3 checks/verify_package.py
python3 src/accuracy.py 3 1/10
python3 src/accuracy.py 1000000000000 1/1000000 --log
```

The exact first example is `2187/2500`. The second reports a high-precision numerical logarithm near `−4.999985`.

The independent checker enumerates 857,898 complete assignments on all 48 unordered rooted shapes through eight leaves. It compares 336 exact rational Bayes successes, including 25,690 tied positive-mass observations. Separate implementation checks compare 1,280 matrix evaluations against the recurrence and verify four exact polynomial certificates.

Lean compilation is intentionally omitted as requested. `sync_targets.py --check` only checks source synchronization and admissions; it does not elaborate or verify Lean proofs. The complete package contains commands for later kernel/Comparator checks, without claiming they have run.

## Continuation: all root priors

[Nonuniform-root addendum](docs/prior-extension.md) proves an exact five-state O(n)-arithmetic expected-complete-history MAP evaluator on every rooted binary shape, plus the same sharp `exp(-5 lambda)` threshold **uniformly over arbitrary root priors**. Its root-prior-specific finite accuracy can depend on tree shape. Run `python3 checks/prior_verify.py` to reproduce the independent exact checks. The original 43-target Palomar archive remains the uniform-prior baseline and does not yet include the addendum targets.
