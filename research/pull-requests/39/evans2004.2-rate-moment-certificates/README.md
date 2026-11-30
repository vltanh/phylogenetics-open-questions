# Sharp two-moment certificates for a phylogenetic Laplace readout

**Question:** `evans2004.2` (Evans–Warnow, 2004). **Status: partial research draft.**

This package characterizes exactly what **one Laplace correlation** and a supplied
upper bound on the rate law's second moment imply about a divergence time. It
covers finite rate mixtures with any number of categories. It does not identify
the rate law or the complete joint tree distribution.

## Results

Let the nonnegative site rate satisfy `E[R] = 1`, `E[R²] ≤ M`, with `M ≥ 1`, and
write `L(t) = E[exp(-tR)]`. For a correlation `0 < c < 1`, set
`A = -log(c)` and `z = 1 - M(1-c)`.

| Supplied information | Exact possible exponent distances |
| --- | --- |
| Nonnegative rates, `z > 0` | `[A, -log(z)/M]` |
| Nonnegative rates, `z ≤ 0` | `[A, ∞)` |
| Strictly positive rates, `M > 1`, `z > 0` | `[A, -log(z)/M)` |
| Strictly positive rates, `M > 1`, `z ≤ 0` | `[A, ∞)` |
| `M = 1` | `{A}` |

Every feasible correlation is attained using at most three categories. The
nonnegative upper extremizer puts mass `1/M` at rate `M` and the rest at rate
zero. Strictly positive two-rate laws approach this boundary with exactly the
same first two moments, but cannot attain it when `M > 1` and `t > 0`.

With absolute correlation error at most `ε`, time `t` is feasible precisely when

```
t ≥ 0,
exp(-t) ≤ observed + ε,
observed - ε ≤ 1 - 1/M + exp(-Mt)/M.
```

On `[0,T]`, inversion for a fixed law obeys
`|s-t| ≤ exp(MT) |L(s)-L(t)|`. The maximal local inverse condition number is
**exactly `exp(MT)`**, attained by the extremal nonnegative law. Observation error
and an externally justified transform-error bound add before this factor.

The two-moment transform envelope is classical, including Eckberg (1977). This
package supplies a self-contained Lean proof draft and constructive inverse
certificates; it does not claim the classical bound as a new discovery.

## Deliverables and verification

- `docs/paper.tex` and `docs/paper.pdf`: matching manuscript and theorem-to-code map.
- `lean/RateMoment/`: canonical definitions, bound proofs, explicit extremizers,
  and inverse-region proofs.
- `lean/palomar/RateMoment/`: independent Challenge/Solution, comparator settings,
  and v0.4 `formalization.yaml`.
- `checks/infer.py`: exact-rational endpoint enclosures, including noisy data and
  endpoint inclusion flags.
- `checks/verify.py`: exact witness identities and independent high-precision
  regression checks; `checks/results.json` records the results.
- `checks/VERIFICATION.md`: what was checked and what remains unrun.

**Lean compilation and the Palomar comparator were not run.** These are reviewed
proof-source drafts, not kernel-verified proofs. No proof holes or extra axioms
occur in the library or supplied Solution. Only the independent Challenge has
intentional placeholders. A source comparison checks exact statement and
definition synchronization.

```sh
python checks/infer.py --correlation 4/5 --moment-bound 2 --positive
python checks/infer.py --correlation 4/5 --moment-bound 2 --error 1/100
python checks/verify.py
python lean/scripts/sync_challenge.py --check
```

The CLI uses fractions, Taylor enclosures, and interval bisection. Returned
finite endpoints are rational brackets. The reference implementation is not a
formally verified refinement of Lean. `mpmath` is used only by the independent
regression checks, not by the endpoint solver.

For subsequent kernel verification:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean `v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. The Palomar configuration
contains 13 independent targets and enables NanoDa. Preparation is not a claim
of submission or acceptance.

## Relation to the source and remaining work

Evans and Warnow discuss the **functional inverse** of a Laplace transform,
solving `L(t)=c`. Their source example has known ancestral state, and its
root-to-outgroup contrast reads `L(2(σ+1))`. Under the additional mean-one
normalization, our interval becomes a certificate for `σ=t/2-1`, intersected
with the permitted range. Other observed patterns can further constrain it.

The second-moment bound is an assumption supplied to the algorithm. Deriving a
useful bound from the same joint phylogenetic observations, identifying an
unrestricted rate law, and characterizing full-tree fibres remain open here.
The formal statements cover arbitrary finite mixtures; general probability
measures are not included in the Lean draft. The explicit nonuniform-inversion
counterfamily allows an invariant atom and is not advertised as a separate
strictly-positive-class theorem.

Sources: [Evans–Warnow (2004)](https://doi.org/10.1109/TCBB.2004.34),
[author preprint](https://www.stat.berkeley.edu/users/evans/668.pdf),
[Eckberg (1977)](https://doi.org/10.1287/moor.2.2.135).

Prepared with OpenAI Codex / GPT-6 Astra Pro, with a separate agent's mathematical
review. No independent human review, original-author endorsement, or exhaustive
priority claim is asserted.

## Submission archive

[`submission.zip`](submission.zip) contains the manuscript PDF and source, the
pinned Lean project, Palomar Challenge/Solution/configuration/metadata, checks,
license and per-file SHA-256 manifest. Its checksum is in
[`submission.sha256`](submission.sha256). This is a prepared review package;
Palomar submission and kernel/comparator acceptance have not occurred.
