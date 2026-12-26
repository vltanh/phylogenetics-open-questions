# Positive split spectra: a literature answer to `casanellas2007.4`

**Status: Partial; the positive group-based recovery result is already in the literature. No new recovery theorem is claimed.**

Casanellas and Fernández-Sánchez (2007) suggest recovering model parameters through phylogenetic invariants. Classical Fourier/Hadamard reconstruction, Matsen (2009, Propositions 3.3–3.4), and later algebraic likelihood work already answer this in positive group-based models. Allman–Rhodes (2004) cover a broader general-Markov setting under technical conditions. See [the source audit](docs/LITERATURE.md) for the precise historical scope.

This directory provides a constructive, uniform-in-taxon-count account and an independent proof draft. It follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper in `docs`, a pinned Lean project, independent Palomar Challenge/Solution targets, metadata and comparator configuration, and reproducible checks.

## Result

On the Boolean cube of size `N=2^d`, let `W` be the concrete Walsh transform and define

`Q(t)(x) = exp((W(t)(0) - W(t)(x))/2)`.

For `t(0)=0`, the exact inverse is

`I(q)(0)=0`, and `I(q)(s)=-(2/N) W(log(q))(s)` for `s != 0`.

The draft proves both inverse identities, uniqueness, and exact membership for any supplied allowed split set, with optional nonpositive log-parameter constraints. The model is connected to an explicit probability distribution: independent binary flips on masks, with probability `(1-exp(u))/2`. The recovered parameter at a mask is the sum of its channel logs. Repeated masks are handled explicitly; distinct masks recover individual channels. An independent three-channel encoding gives the standard continuous-time K3P interpretation, and all four K3P stochasticity inequalities are retained.

The finite probability construction, its nonnegativity and mass, its Fourier factorization, and its recovery are in Lean itself. Tree-to-mask encoding and the conventional matrix-exponential interpretation are described and credited as background; the Lean project has no tree graph datatype or CTMC theorem. All numbered mathematical claims in the paper have matching proof-source declarations.

## Deliverables and verification

- [Five-page paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Lean library](lean/PositiveSplitRecovery/Main.lean) and [exact coverage map](docs/COVERAGE.md).
- **22** independent Challenge/Solution targets.
- [Reference inverse evaluator](checks/recover.py), working from a full positive spectrum table.
- [Independent checks](checks/verify.py): **2,343 instances**, **96,172 hidden assignments**, **17,793 exact inverse coordinates**, **60,408 Walsh coordinates**, and **512 K3P checks**.
- Deterministic `submission.zip`, payload manifest, strict comparator configuration, metadata, and prepared axiom-audit commands.

**Lean status: source-reviewed, uncompiled draft.** No Lean elaboration/build, kernel check, executed transitive axiom audit, Comparator, NanoDa, external Palomar submission, or independent human review has occurred. Challenge placeholders are intentional; the library and Solution contain no admitted proofs or new axiom declarations.

The full-table evaluator takes `O(N log N)` real operations, where `N` is exponential in taxon count. It is a transparent verification tool, not a claim to a scalable statistical estimator. Published sparse marginal inverses are usually preferable on a known tree.

## Reproduction

```sh
python checks/verify.py
python checks/source_check.py
python lean/scripts/sync_challenge.py --check
python checks/package.py --verify
```

After provisioning the pinned dependencies, later kernel verification can use:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PositiveSplitRecovery/comparator.json
```

See [SUBMISSION.md](SUBMISSION.md) for handoff details. Only deliberate Challenge targets contain placeholders.

## Remaining scope

The package does not cover singular or negative Fourier parameters, arbitrary discrete-time matrices, rate mixtures, non-group-based models, stable finite-sample estimation, topology compatibility testing, or a tree/CTMC formalization. These are limitations of this package, not claims that every such topic is open. The older generic request should not be presented as a new positive-domain recovery problem.

The-Anh Vu-Le directed the work. OpenAI Codex generated the source, manuscript, checks, and packaging; a coordinating agent reviewed the algebra and source structure. No source author was contacted. Apache-2.0.
