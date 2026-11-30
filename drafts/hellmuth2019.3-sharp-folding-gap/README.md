# A sharp parsimony gap for terminal-arc folding of event-labeled gene trees

**Result status: Partial.** The sharp hybrid-vertex gap of the specified folding construction is established in the draft. Other optimization criteria and a complete characterization of construction outputs remain open.

**Question:** `hellmuth2019.3` — quantitative hybrid-vertex optimality of the network produced from an event-labeled gene tree via the source's MUL-tree and terminal-arc folding construction.

**Result:** For every species count s ≥ 3, a binary well-behaved input with exactly two genes per species has a binary folded output with s hybrid vertices, while the optimum over all finite multi-arc-free reconciling species networks is exactly one. The universal positive-optimum approximation factor s and additive gap s−1 are therefore sharp. This advances the hybrid-vertex part of the question for the specific construction of Hellmuth–Huber–Moulton; it does not settle every property or every folding choice in the outlook question.

## Files

- `docs/paper.pdf`, `docs/paper.tex`: five-page manuscript and editable source.
- `lean/FoldingGap/`: literal graph/tree definitions and complete proof drafts.
- `lean/palomar/FoldingGap/`: standalone Challenge, Solution, Comparator configuration and formalization metadata.
- `lean/scripts/Audit.lean`: kernel-axiom audit entry point for a future compiled run.
- `lean/scripts/sync_challenge_defs.py`: exact shared-definition synchronization.
- `checks/verify.py`, `checks/results.json`: independent finite graph and full-Q² reconciliation checks.
- `checks/source_audit.md`: exact source scope, literature/duplication review and proof correspondence.
- `checks/static_audit.json`: deterministic package-source checks, explicitly distinct from compilation.
- `submission/palomar-submission.zip`: submission source bundle; see `submission/README.md`.

## Verification status

**Source-reviewed proof draft; Lean compilation was deliberately not run.** The library and Solution contain no `sorry`, `admit`, custom axioms, opaque proof placeholders or native decision shortcuts. The standalone Challenge contains the two expected theorem placeholders. Shared definitions and statement headers are checked byte-for-byte. This is not a claim of kernel verification, a successful Comparator/Nanoda run, or human review.

The mathematical construction and full source reconciliation definition were independently reviewed by a second agent. In particular, the proof retains both same-child alternatives allowed by the source's Q² definition; it proves that self-separation is impossible when every vertex has at most one parent. Thus the lower bound is not conditional on a substituted triplet-consistency model.

The independent Python checker passed for 3 through 15 species. It builds actual gene occurrences, performs the source's terminal-arc fold and monochromatic cleanup, checks the degree/acyclicity conditions, searches full binary Q² reconciliations for both networks, and rejects every rooted binary tree on the three base species. Finite tests do not establish the arbitrary-size theorem.

## Reproduce non-compilation checks

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/static_audit.py
```

Run these commands from this directory. The pinned Lean project uses Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. No dependencies are vendored.

For a later kernel verification, from `lean/` use `lake build` and `lake env lean scripts/Audit.lean`, then run Palomar Comparator using the supplied configuration. Those commands have **not** been executed for this draft.

## Source and scope

Marc Hellmuth, Katharina T. Huber and Vincent Moulton, *Reconciling Event-Labeled Gene Trees with MUL-trees and Species Networks*, Journal of Mathematical Biology 79 (2019), 1885–1925, [DOI](https://doi.org/10.1007/s00285-019-01414-8). The exact algorithms are Definitions 5, 7 and 10; Propositions 3–4 provide feasibility of the cleaned output. Full general source algorithms are cited interfaces, not newly formalized generic procedures. Our concrete folded family is given explicitly; the manuscript identifies it with the algorithm output. The general terminal-hybrid graph bound is fully stated and proved in the draft code.

The metric is the number of hybrid vertices. It agrees with indegree excess on the binary witnesses. Optimization is over multi-arc-free networks, matching the formal graph validity predicate. No temporal-consistency restriction is imposed because the source question does not impose one.

Prepared 29 November 2026 with AI assistance. Original-author endorsement has not been requested. Apache-2.0, matching the reference project.
