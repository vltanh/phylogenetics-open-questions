# Slow interchange and rapid regrafting on the same phylogenetic posterior

[Hexagon preprint](https://hexagonmath.org/abs/2701.00592v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00592v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Can an interchange chain mix slowly where subtree pruning and regrafting mixes rapidly? In a sitewise mixture of short Jukes–Cantor trees, a tree of very small posterior mass still beats every interchange neighbor. A single leaf move takes it to the mode. This separates the worst-case mixing times on the same fitted single-tree posterior.

The example uses five taxa and extends to larger trees by replacing a leaf with a common comb. The SPR heat bath mixes in $O(n^3)$ transitions. Proposing one uniform regraft and applying the Metropolis rule gives $O(n^4)$. These bounds count steps. They do not estimate the cost of evaluating one posterior weight.

## Formal statements

[Site and chain definitions](lean/NNISPRGap/Model.lean) · [Five taxa](lean/NNISPRGap/Concrete.lean) · [Fixed tree size](lean/NNISPRGap/MainResult.lean) · [Growing trees](lean/NNISPRGap/Polynomial.lean) · [Challenge](lean/palomar/NNISPRGap/Challenge.lean) · [Solution](lean/palomar/NNISPRGap/Solution.lean) · [Comparator](lean/palomar/NNISPRGap/comparator.json) · [Metadata](lean/palomar/NNISPRGap/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/187d12bb2e21de9632dda2590f82cf76b8372422)

The five-taxon theorem starts from the split columns and the probabilities of the possible cuts. For general $n$, the paper supplies the combinatorial witnesses used by the formal probability and mixing theorems. The [formal audit](docs/REPORT.md) specifies the interface.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The checks use the standard library. They compare split and graph representations of tree moves, compute exact site probabilities by assignments and pruning, check the clade projection and test detailed balance for a uniform regraft.

```sh
python3 -B checks/verify.py
python3 -B checks/verify_independent.py
python3 -B checks/increments.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" NNISPRGap.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/NNISPRGap/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose NNISPRGap
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798809490 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
