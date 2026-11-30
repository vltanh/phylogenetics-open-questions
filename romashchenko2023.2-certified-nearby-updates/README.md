# Certified nearby-matrix phylo-k-mer updates

**Question:** `romashchenko2023.2` — update a node's phylo-k-mer list from a
nearby node's probability matrix instead of enumerating it from scratch.

**Result: Claimed. Formal verification: Partial.** The package supplies an
exact update algorithm, a useful stability certificate, and an exponential
output obstruction under an arbitrarily small one-column change. The Lean
proof is a source-reviewed, uncompiled draft; kernel verification is pending.

## What the algorithm reuses

Prepare one **fixed anchor index** for matrix `P`. It retains each window's
positive occurrences and scores, plus the rejected prefix frontier from
its enumeration. The frontier partitions all missing words into disjoint
blocks. Each block stores its exact old maximum score; blocks are sorted
by that bound.

For a target matrix `Q`:

1. Rescore existing positive occurrences using only changed columns.
2. Form the product `R` of columnwise upper likelihood ratios on old positive
   support. Binary search selects only frontier blocks with
   `R * old_maximum > epsilon`; equality is safely excluded.
3. Search these blocks for target-positive entrants on old positive support.
4. Use a separate two-state suffix-max search for words whose old score was
   zero. This handles support expansion without division by zero.
5. Aggregate exact per-window scores by maximum, including winner changes.

The searches use at most `A + 1 + sigma*k*E` prefix probes, where `A` is the
number of risky frontier blocks and `E` is the number of new occurrences.
Existing words are rescored in `O(d)` arithmetic operations each for `d`
changed columns in their window. A checkable bound can exclude all entrants.

The retained occurrence/frontier index is **additional state** beyond a
database containing only maximum scores. Index preparation, frontier sorting
and storage are charged separately. Repeated calls use the same anchor;
re-anchoring requires preparing another index. Fraction and integer operations
have operand-dependent bit costs. The executable compares all matrix entries
and copies the anchor's global database, even for an unchanged target.

## Strength and limitation

For a stable family with `k=128`, the anchor has 129 positive words and 8,128
frontier records. A one-column update rescales 129 scores, selects zero
frontier blocks and makes one rejected root probe. Cold prefix enumeration
makes 16,513 probes. The one-time index construction and storage are explicit;
this is not a universal speed comparison with divide-and-conquer or IPK.

Conversely, a uniform binary matrix with threshold `2^-k` has an empty list.
Changing only the first column by any positive rational `delta < 1/2` creates
exactly `2^(k-1)` entrants. Matrix proximity alone cannot guarantee a small
explicit update.

## Deliverables

- [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex):
  self-contained algorithm, proofs, cost model and correspondence table.
- [`src/nearby_updates.py`](src/nearby_updates.py): exact standard-library
  implementation supporting repeated targets from one anchor.
- [`checks/verify.py`](checks/verify.py), [`checks/results.json`](checks/results.json):
  literal-product oracle, frontier partitions, support births, changing
  maximizing windows and finite-work checks.
- [`lean/NearbyUpdates/`](lean/NearbyUpdates/): explicit finite words,
  suffix dynamic program, search, frontier, complete updater and lower bound.
- [`lean/palomar/NearbyUpdates/`](lean/palomar/NearbyUpdates/): independent
  Challenge/Solution, Comparator and official v0.4 metadata.
- [`SOURCES.md`](SOURCES.md), [`VERIFICATION.md`](VERIFICATION.md): source
  audit, executed checks and limits of verification.

## Reproduce

```sh
python3 checks/verify.py
python3 src/nearby_updates.py checks/example.json --windows
python3 lean/scripts/sync_targets.py --check
cd docs
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

Input JSON contains `alphabet`, `anchor`, `targets`, `k`, and `epsilon`.
Each matrix is a list of probability columns. Rational strings such as
`"1/3"` preserve exactness. All targets must match anchor dimensions. Thresholds
are strict; zeros, ties, unary alphabets and `k` larger than the alignment
are handled. The Python API is `AnchorIndex(...).update(..., keep_windows=True)`.

## Formal scope and Palomar handoff

The 48 supplied targets include `frontier_partition`, `frontier_disjoint`,
`enumerate_probability`, `common_entries_exact`, `update_exact`,
`total_entrant_probe_bound`, `updated_maximum_score` and `exponential_changes`.
The updater does not assume its own correctness or an oracle's completeness.
Both positive and negative search outputs are explicitly defined and proved.

Lean/Mathlib is pinned to `v4.37.0-rc1`, Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Challenge definitions and signatures
are copied exactly from canonical sources. Its placeholders are intentional.
Solution supplies the complete proof source and imports only Mathlib. The
static synchronization checker does not elaborate Lean.

Downstream commands, **not run in this session**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/NearbyUpdates/comparator.json
```

Submission project path:
`romashchenko2023.2-certified-nearby-updates/lean`.
No external Palomar submission or acceptance is claimed. Python refinement,
machine bit costs, biological benchmarks and IPK integration remain outside
the formalized result.

## Credits

The-Anh Vu-Le directed the research. ChatGPT agents developed the paper,
implementation and Lean draft. No independent human review is claimed.
Romashchenko, Linard, Rivals and Pardi posed the original question. General
prefix enumeration, dynamic programming and likelihood-ratio bounds are
credited as established techniques.
