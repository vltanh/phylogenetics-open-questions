# Inconsistency of ASTRAL-Pro with correct rooting and tagging

[Hexagon preprint](https://hexagonmath.org/abs/2612.12525v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.12525v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof guide](CLAIM_MAP.md) · [Sources and priority](SOURCE_AUDIT.md) · [Credits](docs/CREDITS.md)

[Conjecture 1 of Parsons, Liu, Dua, Markin and Molloy](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2) concerns exact maximization of the ASTRAL-Pro objective under DLCoal. The conjecture fails even with a common population size, contemporaneous tips and the true roots and tags. The result applies to the per-locus score of [Zhang et al.](https://doi.org/10.1093/molbev/msaa139) and to counting every accepted copy choice separately. The behavior of a search or rooting heuristic is a separate question.

## The wrong split

Take the species tree $((A,B),(C,D))$ with cherries $A=\{a,a'\}$ and $C=\{c,c'\}$ and singletons $B=\{b\}$ and $D=\{d\}$. The branches leaving the root have length $s=2t^3$, the stems of the cherries have length $t$ and their pendant edges have length $t^3$. The pendant edges to $b,d$ have length $t+t^3$. Fix positive duplication and pair coalescence rates and a nonnegative loss rate. For every sufficiently small fixed $t>0$, the tree keeping the cherries and grouping $AC\mid BD$ uniquely maximizes the expected score. Almost surely it eventually wins uniquely as the number of independent families grows.

On a quartet of representatives, the sister of a selected species can change a tag and disqualify a vote. When both cherries experience a duplication, the interaction of the two sisters creates a bias of order $t^2$. The resolving signal on the true central edge is of order $t^3$.

## When the true tree wins

At fixed rates and number of species, a binary species tree of sufficiently small height $H$ is recovered if each unrooted internal edge has duration at least $CH^2$. The quadratic order is sharp. On the example above, varying $s$ over $(0,t]$ gives a unique transition between the wrong and true optima. At equality both maximize the population score and each wins the sample comparison with limiting probability one half. Combining votes by anchor gives the lower critical length.

## Formal statements

[Definitions](lean/LocusQuartets/Defs.lean) · [Challenge](lean/palomar/LocusQuartets/Challenge.lean) · [Solution](lean/palomar/LocusQuartets/Solution.lean) · [Comparator](lean/palomar/LocusQuartets/comparator.json) · [Metadata](lean/palomar/LocusQuartets/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/1b28ee626e0efdc051f0d2a0beaa891ded322bf7)

The principal comparisons in `LocusQuartetsChallenge` are `wrong_optimum`, `recovery` and `transition`. The [proof guide](CLAIM_MAP.md) describes their probability hypotheses, the library statements for tagged trees, and the link to DLCoal established in the paper. The [Lean archive](submission.zip) is self-contained apart from pinned dependencies. The [source archive](palomar-source.zip) includes the paper, proofs, documentation and tests.

## Reproduction

Use Python 3.11 or later. The exact checks require only the standard library. The [source audit](SOURCE_AUDIT.md) gives instructions for testing the native ASTER scorer.

```sh
python3 -B checks/verify.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" locus-quartets.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/LocusQuartets/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose LocusQuartets
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
