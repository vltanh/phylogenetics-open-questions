# Four taxa identify the GTR model with gamma rates and invariant sites

[Hexagon preprint](https://hexagonmath.org/abs/2701.00464v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00464v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

A full quartet identifies the unrooted tree, branch lengths, stationary composition, normalized reversible generator, continuous gamma shape and invariant fraction. The result holds for every alphabet with at least three states. It allows repeated eigenvalues, stars and zero pendants when distances between distinct leaves are positive. The two site classes share a composition. In the equal-input subfamily the invariant class may have a different composition.

The key observations are moments at sums of path lengths. The required addition identities rule out a different gamma shape or invariant fraction. Equidistant stars can agree on every triple marginal at distinct parameters. A resolved binary-state quartet can fail even with the full law.

## Formal statements

[Definitions](lean/ReversibleGamma/Defs.lean) · [Integrated moments](lean/ReversibleGamma/Moment.lean) · [Pair recovery](lean/ReversibleGamma/Pairs.lean) · [Challenge](lean/palomar/ReversibleGamma/Challenge.lean) · [Solution](lean/palomar/ReversibleGamma/Solution.lean) · [Comparator](lean/palomar/ReversibleGamma/comparator.json) · [Metadata](lean/palomar/ReversibleGamma/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/03c67d5464ebd964e8bde8102462066216a98e24)

The equal-input proof starts at the site-pattern law. The general reversible proof is modular. The library proves spectral, geometric and analytic steps. The choice of an eigenbasis for a generator, projection of exceptional moments, assembly of cases and reconstruction of a tree from its distances are on paper. The [proof guide](CLAIM_MAP.md) identifies the exact inputs and conclusions.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The exact boundary checks use the standard library. For spectral pruning, quadrature and estimation examples install NumPy, SciPy and mpmath. The checks exercise [equal-input fitting](checks/infer_quartet.py), [tree assembly](checks/infer_tree.py) and [continuous reversible fitting](checks/infer_reversible.py). The fitters accept aligned DNA FASTA. The quartet fitters also accept CSV with columns `pattern,count`. Run each with `--help` for options. A numerical optimum found by a local search has no guarantee of global optimality.

```sh
python3 -B checks/boundary.py
python3 -B checks/check_inference.py
python3 -B checks/check_reversible.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" ReversibleGamma.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/ReversibleGamma/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose ReversibleGamma
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798793621 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
