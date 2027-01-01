# The census reconstruction conjecture of Mossel and Peres

[Hexagon preprint](https://hexagonmath.org/abs/2701.00532v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00532v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Does a generation still reveal its ancestor when all we know is how often each state occurs? Mossel and Peres asked about spectral equality on a regular branching tree. With a finite irreducible channel, the total variation distance between any pair of root-conditioned census laws tends to zero. At equality the maximum distance has order $n^{-1/2}$ at depth $n$.

For an arbitrary finite channel, take any nonempty closed irreducible class $R$. Forgetting for all starting states holds exactly when every eigenvalue $z$ of its restriction other than one satisfies $b|z|^2\le1$ and the complementary submatrix $Q$ satisfies $b\rho(Q)\le1$. The latter test rules out the survival of descendants outside the class.

## Formal statements

[Broadcast process](lean/CriticalCensus/Model.lean) · [Limiting criterion](lean/CriticalCensus/Criterion.lean) · [Distance profile](lean/CriticalCensus/Application.lean) · [Finite channels](lean/CriticalCensus/Classification.lean) · [Challenge](lean/palomar/CriticalCensus/Challenge.lean) · [Solution](lean/palomar/CriticalCensus/Solution.lean) · [Comparator](lean/palomar/CriticalCensus/comparator.json) · [Metadata](lean/palomar/CriticalCensus/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/203422ad4b810a2eec98ad6b48a171a8fda1b607)

The proof starts with independent draws from the rows of a stochastic matrix. Its analytic argument includes the lattice estimate, Gaussian smoothing and the fixed-pair lower bound. The [formal audit](docs/REPORT.md) explains the representation of the spectral and limiting conditions.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The finite checks require only the Python standard library. They compare census convolution to direct enumeration, compute exact moments and support constraints for defective channels, and compare survival and census distances for transient and closed classes.

```sh
python3 -B checks/verify.py
python3 -B checks/independent.py
python3 -B checks/channel_checks.py
python3 -B checks/transient.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" CriticalCensus.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/CriticalCensus/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose CriticalCensus
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798805577 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
