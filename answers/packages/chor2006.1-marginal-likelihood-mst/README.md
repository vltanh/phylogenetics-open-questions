# Approximating phylogenetic likelihood by Steiner trees

[Hexagon preprint](https://hexagonmath.org/abs/2701.00468v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00468v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Chor and Tuller asked for a constant approximation to the minimum negative log likelihood over phylogenies and branch probabilities. Foroughmand-Araabi and Goliaei gave a constant via ancestral assignments. A direct reduction for marginal likelihood transfers a deterministic graph Steiner factor $\beta$ with arbitrarily small additive error in that factor. In particular, the published graph algorithm of Byrka, Grandoni, Rothvoß and Sanità gives $\log 4+\varepsilon$.

The charges on a fitted tree sum to its modified loss and cover every marginal restriction. This permits a graph solution to use part of a fitted component. The reduction handles binary pattern counts, symmetric models with the alphabet size given in binary and arbitrary doubly stochastic transitions on a fixed alphabet. Fitting only pairs gives a minimum spanning tree with sharp factor $2(1-1/m)$ for modified loss in the symmetric model.

## Formal statements

[Tree messages](lean/LikelihoodMST/Defs.lean) · [Allocation](lean/LikelihoodMST/Allocation.lean) · [Transfer and fitted tree](lean/LikelihoodMST/Main.lean) · [Challenge](lean/palomar/LikelihoodMST/Challenge.lean) · [Solution](lean/palomar/LikelihoodMST/Solution.lean) · [Comparator](lean/palomar/LikelihoodMST/comparator.json) · [Metadata](lean/palomar/LikelihoodMST/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/0875af34ba22b45fee9690c69e00dfd42659a50e)

The formal proof derives the allocation and verifies the cost comparison under explicit cover, fitting and decoding conditions. The symmetric spanning-tree result derives the circular order and path laws and takes a minimum connected edge set and a realization of its fitted products. Graph construction, the weighted cover, algorithmic complexity and the sharpness examples are proved in the article. See the [formal audit](docs/REPORT.md) for the precise scope.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The checks use the standard library. The [solver](checks/solver.py) implements the fitted spanning tree of Theorem C. Pass a JSON file with an array of equal-length integer sequences under `rows`, the alphabet size under `states` and optional integer pattern multiplicities under `counts`. The output gives the leaf vertices and the rational transition parameters. The graph reduction is a theoretical algorithm. Its checks examine the allocation, the probability grid, the covering argument and decoding on finite trees.

```sh
python3 -B checks/verify.py
python3 -B checks/verify_independent.py
python3 -B checks/verify_allocation.py
python3 -B checks/verify_mesh.py
python3 -B checks/verify_decoding.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" LikelihoodMST.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/LikelihoodMST/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose LikelihoodMST
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798799016 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
