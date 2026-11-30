# Decisiveness in single-exponential time in the number of loci

**Result status: Claimed.** The draft gives a deterministic O*(4^k) decision algorithm, answering the requested improvement over the doubly exponential locus-parameter bound. The inaccessible full 2022 journal version remains a disclosed priority-check limitation.

This label records coverage of the catalogue question. The Lean source is reviewed and uncompiled; kernel acceptance, external expert review and Palomar submission remain pending.

**Question:** [`parvini2020.4`](https://doi.org/10.1007/978-3-030-57821-3_17).
Parvini, Braught and Fernández-Baca asked whether their
`O*(2.8^(2^k))` algorithm for `k` loci could be improved.

**Draft result:** deterministic **`O*(4^k)`** time and polynomial working
space for arbitrary coverage patterns. The algorithm returns a four-part
partition witnessing non-decisiveness when one exists. It does not expand
loci into quartets and imposes no bound on the number of taxa or locus sizes.

The general theorem handles surjective no-rainbow `q`-coloring of a hypergraph
with `k` edges, arbitrary edge sizes, and arbitrary allowed-color lists at
vertices, in `q^k` times a polynomial in the input size and `q`. For fixed
`q = 4`, this resolves the stated asymptotic improvement question, subject to
review of this draft and bibliographic priority. The exponential base is not
claimed optimal.

## Why the algorithm works

Choose one omitted color for each locus. There are exactly `q^k` choices.
Each choice leaves a list of permitted colors at every taxon. Reject if a
list is empty. Otherwise, match every color to a distinct taxon that permits
it. A successful matching guarantees that every color appears; assign any
permitted color to the remaining taxa. Hall's theorem gives an equivalent
finite inequality test and a certificate for failed branches.

The original authors' ILP already uses omitted-color variables. The new
argument eliminates the remaining assignment variables with a polynomial
matching computation and derives the single-exponential locus bound.
The complete argument and source audit are in [the paper](docs/paper.pdf).

## Status and exact scope

- Complete hand proof and Lean proof **drafts** are present.
- A separate agent audited the mathematics, Lean source, and stated scope.
- The library and Solution contain no `sorry`, `admit`, or added axioms.
- **Lean compilation, kernel checking, axiom replay, and the Palomar
  Comparator have not been run.** No claim of machine verification is made.
- The independent Python checker passes **16,287 cases**: 13,886 coloring
  instances plus 2,401 matching-versus-Hall comparisons.
- The paper uses Steel–Sanderson's published equivalence between tree
  uniqueness and the four-way partition property. That older theorem is not
  newly formalized here. The new formal target is the actual partition
  property on arbitrary finite incidence data.
- The Python implementation is not extracted from Lean. Its control flow and
  mathematical operation count are reviewed, not verified in a machine-cost
  semantics. The Lean file proves the feasibility characterization and exact
  finite enumeration counts used by the running-time argument.
- The package is prepared for Palomar checks and submission; **it has not
  been submitted**. Any checker errors must be resolved before describing it
  as kernel verified or submitting it as verified work.

## Paper-to-Lean alignment

| Paper | Declaration in `LocusColor` | Scope |
|---|---|---|
| Lemma 2.1 | `noRainbow_iff_missing` | Exact omitted-color certificate |
| Lemma 2.2 | `surjective_palette_iff` | Actual surjective assignment and distinct representatives |
| Theorem 2.3 | `feasible_iff_candidate` | Full arbitrary-list and arbitrary-locus characterization |
| Corollary 2.4 | `decisive_iff_all_fail` | Four-way partition criterion |
| Proposition 3.1 | `missing_map_count`, `hall_subset_count`, `four_color_work_bound` | Enumeration and arithmetic; implementation loop count in the paper |
| Proposition 3.2 | `candidate_failure_iff` | Empty palette or Hall defect |

The Challenge imports only Mathlib and repeats the definitions literally.
The Solution repeats the same statements and applies the library proofs.
No file imports the Challenge into the solution dependency graph.

## Reproduce

```sh
python checks/verify.py
python checks/solver.py checks/example.json
python lean/scripts/sync_challenge_defs.py --check
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

The solver accepts JSON with `n`, `loci`, optional `q` (default 4), and
optional `lists` (one allowed-color bit mask per taxon). It emits a coloring
or reports infeasibility. Empty and repeated loci are permitted. Color names
are `0, ..., q-1`.

Pending formal verification commands:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LocusColor/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the reference layout.
The Palomar project path is `parvini2020.4-single-exponential-loci/lean`.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and full proof.
- `docs/selection.md`: selection decisions and limits of the source audit.
- `docs/AUDIT.md`: independent agent review.
- `checks/solver.py`: constructive exact solver.
- `checks/verify.py`, `checks/results.json`: independent computational checks.
- `lean/LocusColor/Defs.lean`, `Main.lean`: definitions and proof draft.
- `lean/palomar/LocusColor/`: independent statements, solution, comparator
  configuration, and registry metadata.
- `lean/scripts/`: definition/signature checks and pending axiom audit.

## Credits and remaining work

The-Anh Vu-Le directed the task. OpenAI Codex developed and audited the
mathematics, source, and manuscript. No independent human review is claimed.
Next steps are compiler/Comparator checking, fuller bibliographic review,
improving or lower-bounding the base, and empirical evaluation against the
existing SAT/ILP implementations. License: Apache-2.0, as in the repository.
