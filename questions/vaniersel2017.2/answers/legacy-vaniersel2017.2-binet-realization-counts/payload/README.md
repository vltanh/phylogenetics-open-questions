# Structural decompositions towards counting binet realizations

**Question:** `vaniersel2017.2`. **Status: partial research checkpoint.**

The original question asks for the number of binary level-1 networks displaying a dense compatible binet collection. This directory records substantial structural work and an experimental counter. It does **not** claim a complete solution of that question.

## What is established in the draft

The [paper](docs/paper.pdf) and [Lean source](lean/BinetCounts/Main.lean) cover the same structural statements:

- Inverse parallel flattening/expansion, with frontier atoms equal to connected components of the actual reticulate-binet relation under distinct labels.
- Inverse reduced serial encoding/decoding, including preservation of the complete pair signature.
- Absence of complete oriented cuts in the specified atomic pieces.
- Explicit fresh-leaf insertion/deletion and location recovery, joint injectivity, preservation of canonical orientation, and actual tree/forest-pair slot counts.
- A root-cut bijection and finite cardinality recurrence for independently specified decorated bracketings.

These results use the published root-component grammar, with its pair relation explicitly defined. They do not silently assume the new global counting result as a hypothesis.

The Lean draft is **source-reviewed and uncompiled**. Solution and proof modules have no intentional holes or added axioms. No kernel acceptance or successful Palomar run is claimed. See [ALIGNMENT.md](ALIGNMENT.md) and [STATUS.md](STATUS.md).

## Remaining counting step

The global prescribed-signature fibre still needs to be transported to independent decorations of the canonical series-parallel profile decomposition. The current validity pullback tests a whole decoded object; it does not prove independent validity of its factors. Full deletion surjectivity for canonical tree and forest-pair assemblies, including the side-swap quotient, is also missing.

[Research notes](docs/research-notes.pdf) preserve the proposed cubic-arithmetic recurrence, coefficients, uniqueness criterion and sampler with every global result labelled **proposed**. They are outside the submission paper and Palomar theorem scope.

## Run the experimental implementation

Python 3.10 or later; standard library only:

```bash
python solver.py examples/one-reticulation.json --samples 2 --seed 17
python checks/verify.py
python checks/graph_bridge.py
python checks/package_audit.py
```

An input supplies `taxa` and exactly one `binets` row `[a,b,"T"]` or `[a,b,"R"]` per unordered pair. `R` means `R(a;b)`, with the second taxon below the reticulation. The example has a candidate count of 24. The output explicitly labels the global algorithm experimental.

The independent grammar enumeration checks every fibre through five taxa: 1, 3, 36, 723 and 20,280 networks. It checks all three-state pair assignments through four taxa, including incompatible ones. A separate checker builds actual DAGs and performs lowest-stable-ancestor restrictions, agreeing with the grammar on 4,449 observations. These finite checks do not establish the unproved all-size counting claim.

## Palomar layout

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

| Location | Contents |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Structural submission draft only |
| `docs/research-notes.tex`, `docs/research-notes.pdf` | Proposed extensions and retained proof sketches |
| `lean/BinetCounts/` | Model definitions and structural proof source |
| `lean/palomar/BinetCounts/Challenge.lean` | Independent copied definitions and 22 structural targets |
| `lean/palomar/BinetCounts/Solution.lean` | Identical targets with proof-source witnesses |
| `lean/palomar/BinetCounts/comparator.json` | Exact target list and permitted standard axioms |
| `lean/palomar/BinetCounts/formalization.yaml` | Metadata with explicit uncompiled/partial scope |
| `lean/scripts/Audit.lean` | Runtime axiom audit to run after compilation |
| `lean/scripts/sync_challenge_defs.py` | Reproducible definition and target copying |

The deterministic [source archive](palomar-submission.zip) includes both manuscripts, the complete structural project and SHA-256 hashes for every member. Archive integrity and member hashes were checked. It excludes build logs, auxiliary files and Python caches.

Toolchain and Mathlib are pinned to `v4.37.0-rc1`, with the reference manifest. Package preparation is complete for these structural targets. Before an actual submission is accepted, a compiler/comparator run must establish that the draft elaborates and has only the permitted axioms. Those runs were not performed.

```bash
python lean/scripts/sync_challenge_defs.py --check
python checks/package_audit.py
python checks/make_submission.py
# Optional later, not performed for this checkpoint:
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Sources and credits

The question is from [van Iersel et al. (2017)](https://doi.org/10.1007/s11538-017-0275-4); the root grammar is from [Bouvel, Gambette and Mansouri (2020), §5.1](https://arxiv.org/abs/1909.10460v3). [SOURCE_AUDIT.md](SOURCE_AUDIT.md) records conventions and novelty limits.

The-Anh Vu-Le directed the research. OpenAI Codex agents developed the arguments, files and implementation. No human specialist review or original-author endorsement is claimed.
