# Enumerating constrained minimum-episode location maps

This directory develops a **partial algorithmic extension** of catalogue question
[`doyon2008.4`](https://doi.org/10.1007/978-3-540-87989-3_1), repeated as
[`doyon2009.4`](https://doi.org/10.1089/cmb.2009.0095): exploration of reconciliations
with multiple gene duplications.

For the discrete interval minimum-episode (ME) model, it gives polynomial-delay,
polynomial-space enumeration of **all optimal or budget-bounded location maps of
fixed duplication events**. The species tree, event designations and duplication
forest are fixed; their sizes, degrees and number of gene families are unrestricted.
Different episode partitions of the same location map are not different outputs.

The key step is an exact normalization of arbitrary coordinate constraints. Pinning
an event can break the monotone-endpoint hypothesis of existing ME algorithms.
Replacing every lower bound by the join of descendant bounds, and every upper
bound by the meet of ancestor bounds, restores that hypothesis without changing
any feasible map or its score. Prefix self-reduction then uses the existing
optimizer as an exact completion oracle. The same interface computes every
event's possible locations without enumerating the full family. Those supports
can have gaps.

## Deliverables and status

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex), with ten numbered
  results and full proofs.
- [Lean definitions](lean/EpisodeMaps/Defs.lean) and eighteen matching proof targets
  in [Normalize](lean/EpisodeMaps/Normalize.lean), [Search](lean/EpisodeMaps/Search.lean)
  and [Examples](lean/EpisodeMaps/Examples.lean).
- [Executable enumerator](checks/solve.py), independent finite verification and
  recorded [results](checks/verification.json).
- [Palomar preparation guide](SUBMISSION.md), Challenge, Solution, comparator
  configuration, metadata, dependency lock, archive and SHA-256 manifests.
- [Scope and proof audit](docs/AUDIT.md) and [prior-work assessment](docs/LITERATURE.md).

**The Lean files are source-reviewed drafts, not kernel-verified proofs.** No Lean
compilation, axiom audit, Comparator, NanoDa or Palomar acceptance has been run.
The proof modules contain no `sorry`, `admit`, new axioms or `native_decide`.
Only the statement-only Challenge has eighteen intentional placeholders.

The formally drafted mathematical core is exact order normalization, pinning and
budget preservation, explicitly oracle-relative search correctness and disjoint
branches, plus output-size and support examples. The finite tree lattice
construction, cited optimizer, Python refinement and complexity accounting are
paper-level arguments with their boundaries stated explicitly. The broader
catalogue question remains open.

## Why this is not a new optimizer

Minimum ME was already treated by
[Bansal and Eulenstein (2008)](https://doi.org/10.1093/bioinformatics/btn150),
[Luo et al. (2011)](https://doi.org/10.1109/TCBB.2009.52) and
[Paszek and Górecki (2018)](https://doi.org/10.1109/TCBB.2017.2706679).
The implementation uses the discrete monotone-interval greedy algorithm of
[Czabarka, Székely and Vision, Theorem 3.1 and Section 4](https://arxiv.org/abs/1209.5699).
The extension here is constrained completion and exhaustive location-map
exploration, not rediscovery of minimization. Standard order closure and prefix
self-reduction are credited as methods; the specific bridge is that pinned ME
instances remain in the optimizer's input class after exact normalization.

## Run the algorithm

From this directory, using Python 3.10 or later and only its standard library:

```sh
python3 checks/solve.py checks/example.json
python3 checks/solve.py checks/example.json --budget 3 --limit 100
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
python3 lean/scripts/check_package.py
```

The input JSON contains four arrays:

| Field | Meaning |
| --- | --- |
| `species_parent` | Rooted species tree, with root 0 having parent -1; every other parent precedes its child. |
| `gene_parent` | Duplication forest; -1 marks a root, otherwise the nearest duplication ancestor precedes its child. |
| `lower` | Deepest allowed species vertex for each event. |
| `upper` | Highest allowed species vertex for each event. |

Every domain is the inclusive vertical path from `lower[d]` to `upper[d]`.
A valid map preserves the descendant/ancestor order. The ME score is the sum,
over occupied species vertices, of the longest same-location ancestor chain.
The JSON output reports one optimum witness, exact possibility supports and the
requested prefix of the lexicographic output list. `--budget` includes every map
at or below that score; without it, only optimum maps are generated. `--limit`
limits printed results and reports whether more exist. The Python generator itself
has no output-count limit. These are possibility supports, not probabilities.

The example has anchors at the endpoints of a three-site path and three independent
free events. It has optimum two and eight optimum maps; each free event's support
is the two endpoints, excluding the middle site.

## Validation performed

The independent checker literally enumerates every map in each of 972 small
instances, including 142 infeasible ones. It checks the greedy optimum and witness,
1,660 budgeted enumerations, 3,660 support sets and 1,488 constrained prefixes,
as well as normalization and the stated oracle-call delay bound. An explicit family
has exactly `2^q` optimum maps for every tested `q = 0,...,8`. The literal checker
computes ancestry, validity and cost independently of the optimizer. These finite
checks support the implementation; they do not replace the mathematical proof or
Lean elaboration.

## Remaining questions

This work does not supply exact counting or uniform sampling in the unrestricted
ME model. It also does not treat optional event types, the different GD rule,
species-tree inference, weighted losses, or continuous episode times. A full formal
algorithm theorem additionally requires a concrete finite-tree lattice instance,
a verified optimizer and an iterator/refinement/resource proof. No catalogue row
is changed to solved by this directory.

## Rebuild and package

A standard TeX installation can regenerate the PDF with two runs of `pdflatex
paper.tex` from `docs/`. Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the
reference layout. Optional future compilation and comparator commands are in
[SUBMISSION.md](SUBMISSION.md). They have not been run for this draft.

After changing any package file, run the static checks and then:

```sh
python3 checks/package.py
sha256sum -c manifest.sha256
sha256sum -c submission.sha256
```

The archive is self-contained apart from the pinned Lean/Mathlib dependencies and
the cited external optimizer theorem. It does not import repository-wide helpers.

The-Anh Vu-Le directed the work. OpenAI Codex research agents prepared the
mathematics, source review, implementation and draft formalization. Original
source authors have not been contacted and no endorsement is implied.
