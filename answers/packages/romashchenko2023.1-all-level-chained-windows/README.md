# All-level chained windows for exact phylo-k-mer enumeration

**Question:** `romashchenko2023.1` — extend chained-window reuse to every
recursion level in *Computing Phylo-k-Mers* (2023).

**Result status: Claimed.** The algorithm answers the all-level reuse
question for arbitrary positive `k`, odd and even splits, zero entries and
exact threshold ties. All 54 Lean targets passed the axiom audit and the
sandboxed Comparator with Lean's default kernel.

## Result

Normalize each column by its maximum. A root window's normalized threshold
is then unchanged as it passes to every recursive descendant. Form exactly
the shared midpoint-recursion graph, compute each interval's minimum demand
in decreasing length, and enumerate it once in increasing length.

- Each cached list is **exactly the union** of the lists requested by the
  original recursion contexts; no extra local word is materialized.
- The downward and upward computations return exactly the original
  strict-threshold, maximum-over-windows phylo-k-mer database.
- The graph has at most `2*m*H(k)` nodes, where `H(1)=1` and
  `H(k)=1+H(ceil(k/2))`; hence `O(m*(1+log k))` interval evaluations.
- Sorted cache prefixes avoid copying lists for individual parents.
  Threshold product joins are output-sensitive, and reference counts
  release caches after their last consumer.
- An exact block mode limits the graph to blocks of root windows, trading
  repeated computation for less cache memory.

The interval count measures interval evaluations. Total runtime and memory
also depend on word production, scheduling and operand-dependent bit costs.
Python uses exact rational arithmetic and base-alphabet integer words. A bucket
schedule can avoid the key sort used by the Python implementation.

## Deliverables

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex):
  self-contained proof, cost analysis, assumptions and formal correspondence.
- [`src/chained_windows.py`](src/chained_windows.py): standard-library exact
  implementation with optional per-window output and block mode.
- [`checks/verify.py`](checks/verify.py): independent raw-product oracle,
  original recursion-context enumeration, graph and block checks.
- [`lean/ChainedWindows/Defs.lean`](lean/ChainedWindows/Defs.lean) and
  [`Main.lean`](lean/ChainedWindows/Main.lean): the actual words, probability
  scores, midpoint descendants, propagated minima and table computations.
- [`lean/palomar/ChainedWindows/`](lean/palomar/ChainedWindows/): independent
  Challenge/Solution, Comparator configuration and v0.4 metadata.
- [`SOURCES.md`](SOURCES.md): exact source question, literature/software
  screening and prior-repository exclusion evidence.
- [`VERIFICATION.md`](VERIFICATION.md): precise checks and unverified boundary.

## Reproduce

```sh
python3 checks/verify.py
python3 src/chained_windows.py checks/example.json --windows
python3 src/chained_windows.py checks/example.json --windows --block-size 2
python3 lean/scripts/sync_targets.py --check
cd docs
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

Input JSON contains `alphabet`, `columns`, `k` and `epsilon`; columns are
probability distributions, and rational strings such as `"1/3"` preserve
exactness. Positions are zero-based. A `k` larger than the alignment returns
an empty database. Invalid distributions and negative thresholds are rejected.

## Formal scope and Palomar handoff

The current 54 independent targets include `propagated_probability_correct`,
which composes a proved downward demand computation with the explicit upward
table fill; `raw_call_normalized`, which formalizes the original recursive
threshold propagation; and `all_level_node_bound`, the finite `2*m*H(k)` bound.
No target assumes correctness of the enumerator or of its cache contents.

Lean and Mathlib are pinned to `v4.37.0-rc1`; Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Challenge definitions and all target
signatures are copied exactly from canonical sources. The Solution repeats
the complete proofs under the Challenge namespace and imports only Mathlib.
The checked Solution depends only on `propext`, `Quot.sound` and
`Classical.choice`. See the [verification record](VERIFICATION.md) for the
local Comparator configuration and proof scope.

To reproduce the build and axiom audit:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Submission project path:
`romashchenko2023.1-all-level-chained-windows/lean`.
No external Palomar submission or acceptance is claimed.

## Credits

The-Anh Vu-Le directed the research. ChatGPT agents developed the proof,
implementation, paper and Lean development. No human line-by-line review or
exhaustive novelty certification is claimed. The source algorithm and
question are credited to Romashchenko, Linard, Rivals and Pardi.
