# Statistical information in exact Hamming counts on a phylogenetic tree

[Hexagon preprint](https://hexagonmath.org/abs/2701.00286v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00286v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md) · [Proof guide](CLAIM_MAP.md) · [Formal audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Sébastien Roch raised the possibility of smaller sequence-length constants for likelihood methods. With fixed positive branch bounds, the full alignment and the exact Hamming matrix have the same optimal coefficient of $\log n$ for topology reconstruction under the symmetric model. For the family of all unrooted binary trees with lengths in the given interval this holds at every prescribed confidence strictly between zero and one.

Pairwise counts determine a Gram matrix. With high probability the binary vectors in its column space identify every site's partition. A uniform choice of letter names and site order simulates the full observation with exponentially small error. The simulation extends to sublinear sequence length on binary trees with a positive lower bound on internal lengths alone. The efficiency of specific distance algorithms and the optimal numerical coefficients remain open.

## Formal statements

[Model](lean/HammingPartitions/Model.lean) · [Trees](lean/HammingPartitions/TreeModel.lean) · [Challenge](lean/palomar/HammingPartitions/Challenge.lean) · [Solution](lean/palomar/HammingPartitions/Solution.lean) · [Comparator](lean/palomar/HammingPartitions/comparator.json) · [Metadata](lean/palomar/HammingPartitions/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/0c98a769170a5e95f9e72fc09eeb028cc860126b)

The principal comparison targets are `HammingPartitionsChallenge.tree_experiment` and `HammingPartitionsChallenge.internal_experiment`. They prove finite identification and risk bounds for edge paths. The proof follows the mathematical argument. For prescribed confidence the asymptotic game theorem uses the simulation of the larger tree as a hypothesis. Its graph construction and topology restriction, the decoder runtime, the star example and the use of the risk bound for optimal coefficients are paper arguments. The [formal audit](docs/REPORT.md) gives the detailed correspondence.

The [Lean archive](submission.zip) contains a standalone Lake project. The [source archive](palomar-source.zip) includes the article and checks. Both are deterministic.

## Reproduction

Use Python 3.11 or later. The [decoder](checks/decode.py) uses exact rational elimination. The tests check site partitions, asymmetric input frequencies, a star with ambiguous counts, marked-edge sampling and anchor conditioning.

```sh
python3 -B checks/verify.py
python3 -B checks/finite.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
```

For an isolated comparison, run from this directory on Linux with elan and bubblewrap installed. The project pins the Lean toolchain and Mathlib. Limiting the thread count reduces memory use during kernel replay.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" hamming-partitions.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  export LEAN_NUM_THREADS=4
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  LEAN_NUM_THREADS=2 lake env lake comparator --config=palomar/HammingPartitions/comparator.json
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose HammingPartitions
)
LEAN_NUM_THREADS=2 python3 -B checks/replay.py "$work"
```

The replay script verifies the digest of Con-Ron. Supply `--con-ron PATH` if needed. It exports the Challenge and Solution separately and compares them with Lean, Nanoda and verified Con-Ron. The Challenge contains statement templates. The library and Solution do not import it.

The PDF uses pdfTeX from TeX Live 2026. For a reproducible build in that environment, run the following commands.

```sh
cd docs
export TZ=UTC SOURCE_DATE_EPOCH=1798784604 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
