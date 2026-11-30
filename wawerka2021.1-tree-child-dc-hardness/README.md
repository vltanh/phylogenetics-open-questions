# Tree-child optimal displayed trees under deep-coalescence cost

**Question:** `wawerka2021.1`, also catalogued as `wawerka2022.1`.

**Draft result.** The optimal-displayed-tree decision problem for the deep-coalescence formula of Wawerka et al. is NP-complete even on binary temporal normal tree-child species networks with contemporaneous leaves. The binary gene tree contains every network species and may repeat species labels, as the original definition permits.

The reduction is from unweighted three-terminal cut. Each nonterminal graph vertex uses two reticulations. Every coloring is realized by a switching, and every switching satisfies the exact decision equivalence, with at least three integer cost units separating a no-coloring from the threshold. For a graph with `n` nonterminals and `m` edges, the constructed network has `6nm + 48m + 38n + 31` vertices; the gene tree has `6nm + 51m + 34n + 30` leaves.

The proof constructs the network and contracted switching tree explicitly. It proves the actual gene-tree score identity; this correspondence is not an assumption of an abstract certificate.

## Scope and status

This is a research draft with an independently reviewed mathematical argument and a source-reviewed Lean draft. **Lean has not been compiled or kernel checked.** No Comparator execution, external Palomar submission, or acceptance is claimed. Source review and finite exact checks are the verification performed here.

The result uses multi-copy gene trees and the signed integer cost in equation (1) of the source. It does not resolve the singly labeled gene-tree restriction. It concerns one displayed species tree chosen globally, not independent lineage routing through a network. The published switching characterization and the NP-completeness of unweighted three-terminal cut are credited background results; the Lean project formalizes the new finite reduction, not a machine-level definition of NP-completeness.

## Files

- `docs/paper.pdf`, `docs/paper.tex`: six-page manuscript and editable source.
- `docs/PROOF_REVIEW.md`: detailed construction and arithmetic for review.
- `lean/TreeChildDCHardness/`: concrete definitions and complete draft proofs.
- `lean/palomar/TreeChildDCHardness/`: independent Challenge, Solution, Comparator configuration, and formalization metadata.
- `SOURCE_AUDIT.md`: source semantics, prior-work check, and remaining novelty qualification.
- `VERIFICATION.md`: exact validation and formalization boundary.
- `SUBMISSION.md`: package layout and submission preparation.
- `submission.zip`, `MANIFEST.sha256`: reproducible archive and file checksums.

## Reproduce the performed checks

From this directory:

```sh
python3 checks/verify.py
python3 checks/check_sources.py
python3 checks/package.py
python3 checks/package.py --check
```

The exact checker validates 700 literal switchings from 82 graph instances. It checks binary degrees, reachability, tree-child structure, the temporal certificate, absence of shortcut arcs, all species paths and depth increments, the actual gene-tree DC score, every threshold, the gap, and all output counts. Small cases are exhaustive; larger examples stress repeated edges and loops.

The pinned environment follows the reference layout: Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. When formal compilation is desired, run `lake build` in `lean/`, followed by `lake env lean scripts/Audit.lean` and the Comparator with the supplied configuration. None of these Lean commands was executed in this work.

The mathematical proof and formal source were created by OpenAI Codex at the maintainer's request. No independent human review is claimed. The next certification step is successful elaboration and kernel/comparator checking; the next research step is specialist novelty review and the separate singly labeled case.
