# Absolute fast convergence of continuous phylogenetic likelihood

[Hexagon preprint](https://hexagonmath.org/abs/2701.00345v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00345v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Tandy Warnow asked whether maximum likelihood is absolute fast converging. On binary Jukes–Cantor trees, a polynomial number of sites suffices even though the search ranges over all positive real lengths. The polynomial can depend on the true branch bounds. The estimator needs neither bound.

Connecting the leaves on each side by short paths lets the proof protect individual splits despite arbitrarily short neighboring branches. At a multifurcation exact maximization can force a false split. The strict consensus of nearly optimal trees recovers every sufficiently long split and reports no false ones with high probability. At fixed tree size this rule is consistent at every tree with positive finite lengths exactly when the log-likelihood tolerance diverges and grows sublinearly in the number of sites.

## Formal statements

[Model](lean/ContinuousLikelihood/Model.lean) · [Rooted sides](lean/ContinuousLikelihood/Branches.lean) · [Challenge](lean/palomar/ContinuousLikelihood/Challenge.lean) · [Solution](lean/palomar/ContinuousLikelihood/Solution.lean) · [Comparator](lean/palomar/ContinuousLikelihood/comparator.json) · [Metadata](lean/palomar/ContinuousLikelihood/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/3696c69b2b563ae22f30b28188b606a85f7e25c1)

The comparison targets include `ContinuousLikelihoodChallenge.continuous_recovery`, `protected_edges`, `fixed_size_fit` and `mixture_obstruction`. The library proves the split test, quartet separation, the rounding and likelihood estimates, and finite bounds for consensus and local alternatives. It takes the independent draw representation and pair factorizations of the tree laws as explicit input. The passage from Markov trees to these conditions, the specialization to branch bounds and the fixed-size limit argument are in the article.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The checks enumerate labelled trees, including multifurcations, and test split witnesses and strict consensus. Rational calculations check the determinant contrasts, row rounding, likelihood estimates, star mixture and sampling moments.

```sh
python3 -B checks/verify.py
python3 -B checks/independent.py
python3 -B checks/splits.py
python3 -B checks/star.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" ContinuousLikelihood.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/ContinuousLikelihood/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose ContinuousLikelihood
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798790269 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
