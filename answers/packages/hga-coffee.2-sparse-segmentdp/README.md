# Sparse SegmentDP and parallel replay for HGA-COFFEE

This is a partial answer to `hga-coffee.2`. The reference program implements
parallel genetic search with the HGA-COFFEE crossover, conditional
ConsistencyShuffle and independent SegmentDP stages. Given the same old
population and indexed random inputs, its dense serial and sparse
parallel modes admit the same population in the same order and stop at
the same trial.

SegmentDP uses only supported library pairs inside the chosen window.
A sparse maximum-weight chain computes the same traceback, including
ties and skip order, as the dense recurrence with a fixed tie rule.
The global weighted COFFEE score is updated by subtracting the old
window components and adding the new window components.

The original Fig. 5 tournament description guides the reference.
The paper specifies the chosen crossover cuts, row padding, shuffle
eligibility, stopping rules and ties. The program begins with a
supplied pairwise library and starting population. Historical
executable equivalence, library/initialization reproduction and
BAliBASE timings remain unverified. [Liu et al., Eq. (1), Figs. 2–5
and p. 472](https://doi.org/10.1007/11527503_56)

## Run

Python 3.10+ and the standard library suffice.

```sh
python checks/hga.py --workers 4 --batch 8
python checks/hga.py --dense --workers 1 --batch 1
python checks/verify.py
python checks/benchmark.py
```

Without `--input`, the program generates a synthetic test library and
starting population. To specify a problem, use a JSON object with the
following fields.

- `lengths` gives each ungapped sequence length.
- `library` contains entries `[i,j,weight,[[a,b],...]]` for zero-based
  row IDs with `i<j`, a nonnegative rational weight, and a strictly
  increasing list of supported one-based residue pairs. A weight may
  be a rational string such as `"3/7"`.
- `population` contains alignments, each a list of rows of equal width.
  A row contains its sequence's one-based residue index or 0 for a
  gap. Each row must use all its residues in order. Population
  matrices must be distinct. All-gap columns are removed before scoring.

`--generations` sets the maximum count of completed generations.
`--budget` caps proposal trials per generation and reports partial
completion if it runs out. `--seed` controls the trial-indexed random
inputs. Results include canonical alignment rows, exact fitness,
committed stage and trial numbers, and the number of generated trials.
A process-parallel run can generate a few extra trials in its last
batch while preserving the stopping trial.

In the included synthetic benchmark the median for 40 local windows
fell from 0.432 to 0.039 seconds. A full generation fell from 0.187 to
0.106 seconds using four workers, with the same committed population
at trial 18. These are measurements of this workload. [Raw timings](checks/benchmark-result.json)

## Artifacts

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Prior-work audit](SOURCE_AUDIT.md)
- [SegmentDP and COFFEE code](checks/scoring.py) and [parallel reference](checks/hga.py)
- [Independent checks](checks/verify.py)
- [Draft Lean definitions](lean/ParallelCoffee/Defs.lean) and [statements](lean/ParallelCoffee/Main.lean)
- [Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Nine theorem proofs have
explicit `sorry` holes. Lean compilation and Comparator are deferred.

Li-fang Liu, Hong-wei Huo and Bao-shu Wang proposed the question.
The-Anh Vu-Le directed the work. OpenAI Codex developed the
mathematics, implementation, independent checks and Lean draft.
