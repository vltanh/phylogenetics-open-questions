# Counterexamples to Aldous's group-elimination conjecture

[Hexagon preprint](https://hexagonmath.org/abs/2612.12089v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.12089v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof guide](CLAIM_MAP.md) · [Credits](docs/CREDITS.md)

In [Conjecture 2](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf#page=9), David Aldous asked whether exchangeability and group elimination single out the Yule, uniform and comb models. The group is fixed before the tree is sampled. Conditioning on that group being a clade must preserve the entire labelled tree law on the complement.

Give each rooted binary tree on $n\ge2$ labels with root child sizes $a,b$ mass $8ab/(2^n n!)$. This law satisfies group elimination, has full support and lies outside Aldous's list. Given a proper clade, the interior is uniform and independent of the exterior. A uniform order with a marker gives a different solution supported on bicombs.

For exchangeable sampling-consistent families with independent children drawn from a common sampling-consistent law, the classical models and these counterexamples exhaust the possibilities. Pair tests suffice in this class. Under Markov branching only the classical models survive. In both settings, eight is the sharp minimum sample size for determination of finite prefixes. Without these structural hypotheses a perturbation of Yule can pass the pair tests through eight leaves and fail a four-leaf group test there.

The general classification and the implication from pair tests at all sizes to group elimination remain open. The mean number of cherries under pair elimination is bounded exactly for the comb and marked laws. In every other case it grows at least logarithmically.

## Formal statements

[Model](lean/Bicomb/Model.lean) · [Challenge](lean/palomar/Bicomb/Challenge.lean) · [Solution](lean/palomar/Bicomb/Solution.lean) · [Comparator](lean/palomar/Bicomb/comparator.json) · [Metadata](lean/palomar/Bicomb/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/4d004b1d8eb2c6a89b28a7858131a95cf0016aa0)

The principal statement is `BicombChallenge.product_counterexample`. The project uses the [splitting rules](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/aldous1996.2-group-elimination/README.md) from the adjacent package. The standalone [Lean archive](submission.zip) includes that library. The [source archive](palomar-source.zip) includes the paper, checks, documentation and standalone project. [Published background](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/aldous1996.2-published-elimination-and-bicombs/README.md) gives the source conventions and earlier results.

## Reproduction

Use Python 3.11 or later. The algebra scripts use the pinned version of SymPy. From this package, run the following commands in a Python environment with the dependencies installed.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/enumerate.py
python3 -B checks/independent.py
python3 -B checks/laws.py
python3 -B checks/algebra.py
python3 -B checks/children.py
python3 -B checks/finite.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

The enumeration scripts use labelled orders, hierarchies and permutations. They test the clade event and the resulting joint masses directly. The algebra scripts verify the split recursions, eliminations and obstruction certificates. The [kernel calculations](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/aldous1996.2-group-elimination/README.md#reproduction) are separate.

For the isolated comparison, extract `submission.zip` to a fresh directory. The project pins Lean in `lean-toolchain` and Mathlib in `lake-manifest.json`. The sandboxed comparator uses bubblewrap. Run from this package on Linux.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" bicomb.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  lake env lake comparator --config=palomar/Bicomb/comparator.json
  lake env leanchecker --verbose Bicomb
)
python3 -B checks/replay.py "$work"
```

The replay script checks the Con-Ron executable against its pinned SHA-256 digest. Set `--con-ron PATH` if the verified binary is elsewhere. The script exports the Challenge and Solution separately and compares them under the Lean kernel, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution import no proof from it.

To typeset the paper in the same environment, run pdfLaTeX until references stabilize. The repository PDF uses the TeX Live 2026 pdfTeX engine with a fixed build epoch.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798612208 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```
