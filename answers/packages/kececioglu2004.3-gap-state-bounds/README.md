# Exact gap-state counts and probabilistic bounds for aligning alignments

Partial answer to `kececioglu2004.3`. The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Kececioglu and Starrett asked why exact profile alignment keeps small shape lists
under dominance pruning, even when the row count grows. This package identifies
an exact structural count and proves deterministic and probabilistic bounds.

## Results

For a fixed pair of input prefixes, let `r` and `s` count the distinct **positive
last-letter column indices** among their rows. The exact number of realizable
raw ending shapes is the Delannoy number

```
D(0,s) = D(r,0) = 1
D(r+1,s+1) = D(r,s+1) + D(r+1,s) + D(r,s).
```

The proof retains the original column-merge semantics, removes only columns
without a final-letter anchor, and decodes the actual row blocks. Rows with no
letter share one fixed initial block; they are not extra movable anchors.

- **Sharp gap cap.** Trailing gap runs bounded by `G,H` give at most
  `D(G+1,H+1)` shapes per cell, regardless of row counts or prefix lengths.
  Unary staircase profiles attain the bound for every `G,H`. For `G=H=4`, the
  cap is **1,683**. Bounding every gap run makes this hold at every cell.
- **Explicit random-profile moments.** Sample each column from independent
  gap indicators with probability `q<1`, conditioned on the column being
  nonempty, and sample columns independently. If `R` is the number of anchors
  and `L` is a suffix-window length, then for `b≥1`,
  `E[b^R] ≤ b^L (1+(b−1)q^L)^k`.
  The proof derives the conditional probabilities and handles their dependent
  row events explicitly.
- **All natural state moments.** For independent profiles and `x,y≥1` with
  `x+y+1≤xy`, the `p`th raw-state moment is bounded by the product of those
  formulas with bases `x^p,y^p`. The same bound applies to any pruned sublist.
  Finite dyadic certificates give polynomial growth in row counts for fixed gap
  probabilities and moment order, uniformly in prefix lengths.
- **An executable state-budget tool.** `checks/bounds.py` reads two FASTA
  alignments and returns exact raw counts per cell in aggregate, their maximum,
  and their squared-count sum. These are state budgets, not measured runtime.

The published simulation generator specifies gaps whose lengths differ by at
most one. Its stated 35% spacer and 10% startup densities therefore fit the
bounded-run analysis, as the generator is described. The historical generator
code has not been inspected. The observed threshold near ten rows and the exact
distribution after dominance pruning remain open here.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean project](lean/) with literal shape, row-block, and finite probability
  semantics. See [paper correspondence](STATEMENTS.md).
- Independent [Palomar Challenge/Solution](lean/palomar/GapShapes/), comparator
  configuration, pinned dependencies, and v0.4 metadata.
- [Research and literature audit](RESEARCH.md), [status](STATUS.md), and
  [verification record](VERIFICATION.md).
- Deterministic `submission.zip` and [local verification](SUBMISSION.md).

## Run the useful tool and independent checks

```sh
python3 checks/bounds.py left.fasta right.fasta
python3 checks/bounds.py checks/staircase.fasta checks/staircase.fasta
python3 checks/verify_shapes.py
python3 checks/moment_verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
```

The merge checker enumerates column interleavings and compares their decoded row blocks with the exact count. The rational checker tests conditional probabilities, joint tails and moment inequalities.

## Scope

The count concerns raw states. It bounds the retained lists from above. Determining their distribution under dominance pruning and modeling correlated biological gaps remain open. The algorithmic interpretation uses the published dynamic program. The C++ implementation and Python utility lie outside the Lean theorem.

The ordered partitions, the original algorithm and its correctness, the worst case Delannoy count and the fixed block order are prior work. See [the research notes](RESEARCH.md).

## License

Apache-2.0.
