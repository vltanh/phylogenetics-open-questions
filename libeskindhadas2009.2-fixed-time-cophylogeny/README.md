# Fixed event times do not make reticulate cophylogeny tractable

**Question:** `libeskindhadas2009.2` (2009), the stronger-hardness question for
reconciling a reticulate parasite with a reticulate host.

**Draft result:** feasibility in the source event-map model is NP-complete even
when the host has a fixed planted binary topology with **12 vertices, 16 arcs, five
reticulations and one tip**, the parasite is binary, every event in both
networks has a singleton time window, and all parasite tips map to the single
host tip. The reduction gives an exact bijection between proper
three-colourings of a nonempty loopless four-regular graph and feasible association maps. Every
feasible map in the constructed family uses **no host switch**.

The result answers the source's proposed stronger-hardness direction. It is a
research claim pending specialist review, with a complete **source-reviewed,
uncompiled Lean draft**. No kernel verification, executed axiom audit,
Comparator/NanoDa execution, human review or external submission is claimed.

## Why this is the relevant gap

Libeskind-Hadas and Charleston (2009, Theorem 1) gave a polynomial algorithm for
fixed host event times when the parasite is a tree. Their Theorem 2 allowed
host time windows of size two. This construction fixes **all host and parasite
times** and makes parasite reticulation responsible for the difficulty. The
source permits singleton parasite windows, independent simultaneous events,
and many parasite tips associated with one host tip.

The host's numerical times depend on input size only to provide enough time
slots in its initial stem. Its topology and relative layer order are fixed.
The source model's single-child no-switch rule propagates a colour through a
variable's merger chain; distinct first host arcs at a codivergence enforce
unequal endpoint colours. Duplication at test vertices is impossible because
their prescribed times coincide with the available host-arc endpoints.

This is a **feasibility** theorem. It does not pretend that an infeasible
instance has a finite optimum, nor does it claim an approximation hardness
result on a promise of feasible inputs.

## Contents

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- `lean/FixedTimeCophylogeny/`: host graph and reachability, literal parasite
  adjacency and incidence wiring, singleton times, source local rules, and
  the encode/decode proofs.
- `lean/palomar/FixedTimeCophylogeny/Challenge.lean`: independent definitions,
  importing only Mathlib, and 19 deliberately unproved challenge targets.
- `lean/palomar/FixedTimeCophylogeny/Solution.lean`: identical target statements
  proved from the library; no proof placeholders.
- `formalization.yaml`, Comparator configuration, pinned Lean/Mathlib project,
  and an axiom-audit script.
- `checks/verify.py`: literal graph constructor and independent generic event
  CSP checker, including graph validity and exact association-map counts.
- `SOURCE_AUDIT.md` and `VERIFICATION.md`: source fidelity, priorities, remaining
  review and the exact checks performed.
- `submission.zip`: reproducible complete package; `MANIFEST.sha256` records
  its contents.

## Proof correspondence

| Paper | Lean entry points |
|---|---|
| Literal host and colour-test table | `reachability_is_closure`, `host_binary`, `host_reticulation_count`, `fork_table`, `timed_iff_allowed` |
| Literal parasite is binary and rooted | `parents_spec`, `children_spec`, `parents_nodup`, `children_nodup`, `parasite_binary_degrees`, `root_reaches_every_node`, `parasite_arcs_increase` |
| Size, actual reticulation count and admissible event-time range | `incidence_size`, `parasite_node_count`, `parasite_reticulation_count`, `admissible_time_bound` |
| Source local rules equal the working predicate | `event_semantics_specialization` |
| Exact encoding and inverse | `encode_feasible`, `decode_proper`, `encode_decode`, `decode_encode`, `reconstructionEquiv` |
| Every feasible actual arc stays | `feasible_all_arcs_stay` |
| Main reduction | `source_feasibility_iff_coloring`, `source_association_map_bijection` |

The standard NP-completeness of graph three-colourability is cited background,
not an extra Lean axiom. The paper's complexity lift uses the explicit linear
construction and polynomial finite verification; the Lean targets certify the
mathematical reduction and graph/event semantics, rather than a Turing-machine
complexity library. This is not a promise of successful Lean elaboration.

## Reproduce

```sh
python checks/verify.py
python checks/package.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The first two commands were run. The last two are provided for subsequent
compilation and kernel review and have **not** been run for this draft.
Comparator settings are in
`lean/palomar/FixedTimeCophylogeny/comparator.json`; use them with an installed
Palomar comparator in its standard sandbox.

To regenerate the PDF, run `pdflatex` twice on `docs/paper.tex` with
`-output-directory=docs`. The five-page PDF was rendered and visually reviewed.
The package generator should be rerun after any source, metadata or PDF edit.
