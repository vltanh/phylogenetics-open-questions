# Unique minimal cograph sandwiches

**Question:** `habib2013.1`, Habib and Stacho (2013), Section 9.
**Result:** a polynomial algorithm for the **labelled cograph, inclusion-minimal** case,
with two distinct minimal completions returned when uniqueness fails. The interval-graph
part of the catalogue question remains open here.

The general theorem is simple and applies to every finite-set sandwich family: its unique
minimal member exists exactly when the intersection of all feasible members is feasible.
This gives a uniqueness algorithm for every graph class with polynomial sandwich
feasibility and recognition. The existing cograph feasibility algorithms are cited background.
The contribution is the uniqueness criterion, its exact oracle reduction, and constructive
ambiguity witnesses; priority has not been independently established.

## Algorithm and bounds

Let `L` be the required edge set, `U` the allowed set, and `q = |U \ L|`.

1. Test whether any completion exists.
2. For each optional edge `e`, test whether a completion exists with `e` forbidden. An edge
   is forced exactly when that query fails.
3. Form the graph of forced edges. If it is a cograph, it is the unique minimal completion.
4. Otherwise, construct a minimal completion by feasibility-preserving deletion. It contains
   an unforced edge. Exclude that edge and repeat, obtaining a second minimal completion.

Classification uses at most **`q+1` feasibility queries plus one recognition test**.
Constructing two minimal witnesses uses at most **`3q+1` queries plus recognition**.
If recognition is supplied by querying equal bounds, add one oracle query. The supplied
implementation uses a classical union/join cograph oracle in `O(n^3)` time, giving a coarse
total bound `O((q+1)n^3)`, at most `O(n^5)`.

Minimality is with respect to inclusion. The result does not assert uniqueness among
minimum-cardinality completions or uniqueness up to vertex relabelling.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact paper/Lean map](docs/theorem-map.md).
- [Source and selection record](docs/research-log.md), including an older target ruled out
  because it was solved in published work.
- [Executable cograph solver](tools/cograph_sandwich.py).
- [Independent exhaustive checks](checks/verify.py) and [results](checks/results.json).
- [Lean source](lean/SandwichUniqueness/Main.lean) and
  [Palomar files](lean/palomar/SandwichUniqueness/).
- [Submission archive](submission.zip), reproducible with `tools/build_submission.py`.

## Verification level

The mathematical argument and Lean sources have received agent source review.
The implementation and Solution files contain no proof holes or custom axiom declarations.
The standalone Challenge has 22 deliberate statement placeholders. Copied definitions and
all 22 Challenge/Solution signatures are checked for exact source agreement.

The pinned Lean build and axiom audit passed for all 22 Solution targets. The packaged
axiom audit also checked 125 library and Solution declarations. The formalization proves
correctness and query counts relative to an existence oracle. The polynomial cograph
feasibility theorem is cited background, and the Python prototype has independent tests.
Comparator and NanoDa remain unrun.

Independent enumeration checks every labelled sandwich through five vertices: **59,810
instances**, including **10,140** with multiple minimal completions. It verifies the cograph
oracle, all classifications, forced cores, both minimal witnesses, and call bounds. It also
checks the four-cycle example where direct single-edge deletion gets stuck although the
empty graph is the unique minimal completion.

## Run

```sh
python3 tools/cograph_sandwich.py checks/path4.json
python3 tools/cograph_sandwich.py checks/cycle4.json
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 tools/build_submission.py --check
```

Vertices are the integers `0,...,n-1`. JSON inputs contain `n`, `required`, and optionally
`allowed`; omitting `allowed` permits every edge. The `--no-witnesses` option requests only
classification and the forced core.

To reproduce the Lean checks and run Comparator:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SandwichUniqueness/comparator.json
```

Lean is pinned to `v4.37.0-rc1`; the lockfile pins Mathlib and its dependencies.
The permitted axiom set is `propext`, `Quot.sound`, and `Classical.choice`.
The Palomar project path is `habib2013.1-cograph-sandwich-uniqueness/lean`.
The package is prepared for submission; no submission or independent human review is claimed.

Rebuild the manuscript by running `pdflatex -interaction=nonstopmode -halt-on-error paper.tex`
twice from `docs/` with a standard TeX installation.
The final PDF has been rendered and visually inspected.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument, code, proof draft,
and manuscript, with separate root-agent review. Apache-2.0; see [LICENSE](LICENSE).
