# Finding centers and medians of strings at small edit distance

[Hexagon preprint](https://hexagonmath.org/abs/2701.00766v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00766v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Could each input string have come from a single word by at most $r$ insertions, deletions or substitutions? The deterministic center search takes $(r+2)^{O(r)}N^{O(1)}$ time for encoded input size $N$, even if the alphabet is part of the input. One may prescribe the answer length.

If a trial shares the profile of a shortest script to a solution, a failed comparison reveals a short list of positions, segments or letters containing a correct choice. Within a periodic segment, a whole group of edits can move without increasing the cost on a row whose own edits are far from that group's original position.

A length constraint gives the common supersequence and subsequence tests. A small sublist preserves the number of failed tests up to a cutoff for every proposed center. Minimizing the sum of distances gives a different alphabet dependence. With the maximum distance at an optimum as parameter, Median String is fixed-parameter tractable on fixed alphabets and W[1]-hard on growing alphabets.

## Formal statements

[Definitions](lean/EditRadius/Model.lean) · [Center](lean/EditRadius/Main.lean) · [Median](lean/EditRadius/Median.lean) · [Clique reduction](lean/EditRadius/Hardness.lean) · [Challenge](lean/palomar/EditRadius/Challenge.lean) · [Solution](lean/palomar/EditRadius/Solution.lean) · [Comparator](lean/palomar/EditRadius/comparator.json) · [Metadata](lean/palomar/EditRadius/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/d0197b50b7f57d6372b5962294c4ea7f14beaf4b)

Lean proves correctness and explicit bounds on the searches, including the comparison of moving groups, the sublist theorem and the median rounding argument. The [formal audit](docs/REPORT.md) distinguishes finite state bounds from the implementation and time analysis in the article.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The checks use the standard library. The [center search](checks/center.py) and [insertion search](checks/solver.py) are tested against exhaustive oracles. The checks include long periodic and nonperiodic examples, [integer rounding and strict rows](checks/exact.py), [sublists and binary obstructions](checks/sample.py) and the [Clique encoding](checks/median.py). The rounding tests examine parts of the median algorithm on finite instances.

```sh
python3 -B checks/verify.py
python3 -B checks/exact.py
python3 -B checks/sample.py
python3 -B checks/insertions.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" EditRadius.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/EditRadius/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose EditRadius
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798817982 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
