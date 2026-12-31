# Pair elimination for Markov branching cladograms

[Hexagon preprint](https://hexagonmath.org/abs/2612.12089v2) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.12089v2) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof guide](CLAIM_MAP.md) · [Credits](docs/CREDITS.md)

For an exchangeable, sampling-consistent Markov branching family, conditioning a specified pair to be a cherry preserves the survivor law at every size exactly for the comb, uniform and Yule families. For every $N\ge 8$, the tests through $N$ force agreement through $N$ with a member of this list. A strictly positive splitting rule passes every group test through seven leaves but disagrees with the list on four leaves and fails a pair test at eight.

Aldous's [Conjecture 2](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf#page=9) allows dependencies beyond Markov branching. The [labelled tree formalization](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/aldous1996.2-two-comb-counterexample/README.md) gives counterexamples, constructs tree laws from splitting weights, and connects the pattern identities to conditional distributions on actual trees. Section 6 of the paper proves the classification here. Section 7 allows a different common law for the children.

## Formal statements

[Definitions](lean/GroupElimination/Defs.lean) · [Challenge](lean/palomar/GroupElimination/Challenge.lean) · [Solution](lean/palomar/GroupElimination/Solution.lean) · [Comparator](lean/palomar/GroupElimination/comparator.json) · [Metadata](lean/palomar/GroupElimination/formalization.yaml) · [Standalone project](https://github.com/vltanh/phylogenetics-open-questions/tree/4b887820bfa5a63045cf4b6b286caa78d51a245e)

The splitting probabilities describe a prescribed unordered partition. In particular `split W 2 2` is the probability of a single labelled balanced quartet, which is a third of the probability of the balanced shape. The Pascal table records `W.q i j` at child sizes $i+1,j+1$.

## Reproduction

Use Python 3.11 or later. The finite checks traverse tree shapes and verify polynomial identities by exact arithmetic. The [standalone Lean project](submission.zip) includes the library, statement templates, proofs and comparator. From this package, run the following commands on Linux.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/verify.py
python3 -B checks/moments.py
python3 -B checks/package.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" splitting.XXXXXXXX)
unzip -q submission.zip -d "$work"
(
  cd "$work"
  lake exe cache get
  lake build
  lake env lean scripts/Audit.lean
  lake env lake comparator --config=palomar/GroupElimination/comparator.json
  lake env leanchecker --verbose GroupElimination
)
python3 -B checks/replay.py "$work"
```

The sandboxed comparator uses bubblewrap. The replay script uses the Lean kernel, Nanoda and Con-Ron in verified mode on fresh exports. It accepts `--con-ron PATH` and checks the binary digest. The project pins Lean and Mathlib in `lean-toolchain` and `lake-manifest.json`. For typesetting see the [paper build instructions](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/aldous1996.2-two-comb-counterexample/README.md#reproduction).
