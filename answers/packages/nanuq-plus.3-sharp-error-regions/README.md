# Sharp error budgets for quartet reticulation signals

For a single quartet under a three-state stochastic channel, the least per-topology error cap compatible with a true tree is the gap between the two smallest observed concordance factors. For the cut locus it is the smaller adjacent gap. A coordinate error bound of radius η reduces each threshold by 2η, with a floor of zero.

The paper classifies all stochastic channels preserving either locus, including singular channels. Ten explicit probes suffice. Estimating the error cap from sequence data and calibrating whole-network tests remain open.

## Evaluate the examples

    python3 checks/error_regions.py 1/2 3/10 1/5 --epsilon 1/10 --eta 1/100
    python3 checks/classify_channels.py 1/2 0 1/2 1/2 1/2 0 0 1/2 1/2

The first example has population margins of 1/10 and box-corrected margins of 2/25. The second preserves the cut locus and supplies a finite-length witness that its tree locus is distorted.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean, NanoDa and verified Con-Ron accepted all 24 original targets. The proofs cover the exact attainable region, both sharp margins and their uncertainty corrections, the positive four-cycle inverse, the complete classifier and the sharp error cutoffs.

    cd lean
    lake build

[Palomar metadata](lean/palomar/QuartetErrors/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
