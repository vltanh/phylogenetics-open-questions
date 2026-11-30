# Certified component messages for best-tree network likelihood

**Question:** `jin2006.1` (Jin, Nakhleh, Snir and Tuller, 2006).  
**Result status: Partial.** The full efficient-inference question remains open.  
**Proof status:** mathematically and source reviewed; Lean drafts are uncompiled.

The best-tree criterion fixes one displayed-tree switching before summing ancestral
states. Maximizing separately at each possible component-root state can produce
a conditional message that belongs to no actual switching.

## Results

- A complete validity criterion: the one-message envelope is exact for a context
  iff one switching maximizes every positive-weight state. It is exact for all
  nonnegative contexts iff a componentwise greatest feasible message exists.
- An actual three-leaf JC69 gall, with all ordinary substitution probabilities
  `3/8`, instantaneous HGT, and inheritance probabilities `25/39, 14/39`, has
  local envelope error factor **417/400**.
- For **every number m >= 2 of reticulations**, grafting m such galls into a
  binary scaffold gives a level-1 network on 3m taxa. The relaxed score divided
  by the true best switching score is at least **(8295/8176)^m**. All probabilities
  are fixed independently of m; no limiting or zero ordinary branch is needed.
- An exact feasible-message recurrence, with a safe dominance rule, repairs the
  order of operations. The reference implementation retains whole feasible vectors.

Read the [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).

## What this establishes about the source

Jin et al. give a generic biconnected-component running-time expression but do
not spell out the mixed sum/max message recurrence. This package refutes the
**explicit statewise-max, one-message interpretation**, not an undocumented
implementation and not every algorithm with that running time. Their weighted
best-tree objective and instantaneous-transfer convention are retained.

Existing work is credited. NetRAX (2022) already provides important practical
runtime advances. Set-valued marginal-MAP propagation is classical; it is not
claimed as a new general algorithm. The neighboring request `jin2006.2` to model
site dependence with HMMs was answered by NET-HMM (2009). See
[SOURCE_AUDIT.md](SOURCE_AUDIT.md) for exact source locations and exclusions.

## Layout

| Path | Contents |
| --- | --- |
| `docs/` | Manuscript PDF and LaTeX |
| `lean/BlobLikelihood/` | Definitions and complete proof drafts |
| `lean/palomar/BlobLikelihood/` | Independent Challenge/Solution, Comparator config and v0.4 metadata |
| `lean/scripts/` | Deterministic source synchronization, static audit, optional axiom-audit commands |
| `checks/verify.py` | Exact rational implementation and independent graph checks |
| `submission/` | Deterministic archive and hashes |

## Reproduction

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_and_audit.py
python scripts/package_submission.py
```

The exact checks cover 23 explicit binary HGT DAGs, 550 displayed switchings,
all binary scaffold shapes through five galls, both exact and dominance-pruned
tables, and longer six-, seven-, and eight-gall combs. These finite checks support
the implementation; the proof scripts and paper give the unrestricted induction.

The static audit compares all copied definitions, all 13 target signatures, and
the independent Solution proof-source replay. It checks that the library and
Solution have no admitted goals or newly declared axioms. It does not elaborate
Lean terms or inspect kernel dependencies.

For verification in a Lean-enabled environment, run `lake build` from `lean/`
and then `lake env lean scripts/Audit.lean`. The pinned compiler is
`v4.37.0-rc1`; Mathlib is pinned by the manifest to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Run the official Comparator in its documented sandboxed environment using
`palomar/BlobLikelihood/comparator.json` and this Lean project directory.
Those compiler, kernel, Comparator, and NanoDa runs have **not** been performed.

## Formal scope and remaining work

The finite ancestral-state definition, exact JC messages, context criterion,
recursive scaffold likelihood, exponential inequality, and feasible-table equality
match the manuscript. The formal representation is recursive binary-scaffold
syntax with the actual gall probability formula. The separately implemented DAG
construction and graph-pruning refinement are checked computationally; no separate
graph-isomorphism or general biconnected-decomposition library is claimed.

General efficient optimization of networks and branch parameters, polynomial bounds
on frontier sizes, and production benchmarks remain open here. The package is
prepared for Palomar submission; no submission or acceptance is claimed.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6 Astra Pro) developed the
construction, wrote the proofs and package, and performed source and arithmetic
review; a separate supervising agent reviewed the proof/model correspondence.
External human review remains pending. Apache-2.0; see [LICENSE](LICENSE).
