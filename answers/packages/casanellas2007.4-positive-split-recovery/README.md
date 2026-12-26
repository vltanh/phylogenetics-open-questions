# Positive split spectra: a literature answer to `casanellas2007.4`

**Partial literature answer to `casanellas2007.4`.** The positive group-based recovery theorem is classical.

Casanellas and Fernández-Sánchez (2007) suggest recovering model parameters through phylogenetic invariants. Classical Fourier/Hadamard reconstruction, Matsen (2009, Propositions 3.3–3.4), and later algebraic likelihood work already answer this in positive group-based models. Allman–Rhodes (2004) cover a broader general-Markov setting under technical conditions. See [the source audit](docs/LITERATURE.md) for the precise historical scope.

The paper and Lean proofs treat arbitrary finite Boolean cubes. The package includes an independent Challenge, a standalone Solution, metadata, the comparator configuration and checks.

## Result

On the Boolean cube of size `N=2^d`, let `W` be the concrete Walsh transform and define

`Q(t)(x) = exp((W(t)(0) - W(t)(x))/2)`.

For `t(0)=0`, the exact inverse is

`I(q)(0)=0`, and `I(q)(s)=-(2/N) W(log(q))(s)` for `s != 0`.

Lean proves both inverse identities, uniqueness, and exact membership for any supplied allowed split set, with optional nonpositive log-parameter constraints. The model is connected to an explicit probability distribution of independent binary flips on masks, with probability `(1-exp(u))/2`. The recovered parameter at a mask is the sum of its channel logs. Repeated masks give an aggregate. Distinct masks recover individual channels. An independent three-channel encoding gives the standard continuous-time K3P interpretation, and all four K3P stochasticity inequalities are retained.

Lean proves nonnegativity, unit mass, Fourier factorization and parameter recovery for the finite flip model. Tree-to-mask encoding and the continuous-time matrix-exponential interpretation are cited background.

## Deliverables and verification

- [Paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Lean library](lean/PositiveSplitRecovery/Main.lean) and [exact coverage map](docs/COVERAGE.md).
- [Independent Challenge](lean/palomar/PositiveSplitRecovery/Challenge.lean) and [standalone Solution](lean/palomar/PositiveSplitRecovery/Solution.lean).
- [Reference inverse evaluator](checks/recover.py), working from a full positive spectrum table.
- [Exact checks](checks/verify.py) of hidden assignments, inverse coordinates, Walsh transforms and K3P admissibility.
- Deterministic `submission.zip`, payload manifest, comparator configuration, metadata and axiom audit.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Only the Challenge contains target placeholders.

The full-table evaluator takes `O(N log N)` real operations, where `N` is exponential in taxon count. It is a transparent verification tool, not a claim to a scalable statistical estimator. Published sparse marginal inverses are usually preferable on a known tree.

## Reproduction

```sh
python checks/verify.py
python checks/source_check.py
python lean/scripts/sync_challenge.py --check
python checks/package.py --verify
```

## Local Lean checks

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PositiveSplitRecovery/comparator.json
```

See [SUBMISSION.md](SUBMISSION.md) for handoff details. Only deliberate Challenge targets contain placeholders.

## Remaining scope

The result requires positive Fourier parameters and a supplied split encoding. Singular spectra, arbitrary discrete-time matrices, rate mixtures, non-group-based models, finite-sample stability and tree compatibility lie outside the formalization.

Research directed by The-Anh Vu-Le. Distributed under Apache-2.0.
