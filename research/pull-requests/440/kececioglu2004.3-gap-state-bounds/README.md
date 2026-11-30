# Exact gap-state counts and probabilistic bounds for aligning alignments

**Catalogue question:** `kececioglu2004.3` (2004). **Overall result: Partial.**
The precise theorems below are research claims supported by complete,
source-reviewed Lean proof drafts. **Lean has not been compiled or kernel-checked.**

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
  semantics; [paper correspondence](STATEMENTS.md).
- Independent [Palomar Challenge/Solution](lean/palomar/GapShapes/), comparator
  configuration, pinned dependencies, and v0.4 metadata.
- [Research and literature audit](RESEARCH.md), [status](STATUS.md), and
  [verification record](VERIFICATION.md).
- Deterministic `submission.zip` and [submission instructions](SUBMISSION.md).

## Run the useful tool and independent checks

```sh
python3 checks/bounds.py left.fasta right.fasta
python3 checks/bounds.py checks/staircase.fasta checks/staircase.fasta
python3 checks/verify_shapes.py
python3 checks/moment_verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
```

The exact literal-merge check covers 8,256 profile pairs and 364,480 merges,
including empty-row and null-column cases. Additional tests cover sharp gap
families and recent-window bounds. Separate rational checks cover 144 finite
probability laws, 3,024 joint tails, 576 moment identities/inequalities, and
17,028 last-column/window bridges. These are independent finite checks;
the general statements are proved in the manuscript and drafted in Lean.

## What remains

This does not fully solve the source's expected dominance-pruning question.
It gives upper bounds applicable to the retained lists, without a formula for
their distribution, an exact constant ceiling under arbitrary random gaps,
or a biological model of correlated gaps. The algorithmic interpretation uses
the published dynamic program; there is no refinement of its C++ implementation
or of the supplied Python utility to Lean.

The ordered-partition states, the original exact algorithm and its correctness,
the original worst-case Delannoy count, and the fixed within-profile block order
are credited prior work. Nearby fixed-gap hardness and metric Gap-0-1 PTAS
results found while screening older questions are documented in `RESEARCH.md`;
they are not presented as new results.

## Provenance and license

The-Anh Vu-Le directed the research. OpenAI agents developed and
independently reviewed the mathematical arguments, draft formalization,
computations and manuscript. No independent human review or publication-priority
certification is claimed. Apache-2.0, as in the parent repository.
