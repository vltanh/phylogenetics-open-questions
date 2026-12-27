# Exact integration of shared reticulation probabilities

For Jin et al.’s all-tree score, independent fresh reticulation probabilities reduce exactly to their means. Sharing changes the observable law through rectangular moments. A sharp error bound uses the joint parent counts, and a Jukes–Cantor network can be distinguished from a tree with the same one-site law. Every product prior admits an exact grid with at most ⌊d/2⌋+1 nodes for a coordinate used at d sites. Under local column independence this grid is minimal even among signed joint formulas. Bucket elimination bounds the cost by the scope width. For fresh independent draws the expected best-tree score lies between the best-tree and all-tree scores at the means.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Sources](docs/SOURCES.md)

## Model

A site sums over independent parent choices conditional on a vector of inheritance probabilities. A shared probability allows new switches at each use. Observations at different sites are conditionally independent. The data law can have dependent sites after integration. The best-tree criterion maximizes over switches and need not be a probability law.

## Reproduction

From the package root, use Python 3.10 or later and the Lean toolchain in `lean/lean-toolchain`. Comparator requires Lean's export tool, NanoDa and verified con-ron.

```sh
python3 -B checks/verify.py
python3 -B checks/discrimination.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The discrimination table has columns for block length, Beta(4,4), uniform, Beta(1/2,1/2), the endpoint law and elapsed seconds for the row. Probabilities use rational arithmetic. Timings depend on the computer.

In the catalogue package, verify the distribution before regenerating the PDF.

```sh
sha256sum -c MANIFEST.sha256
(cd submission && sha256sum -c palomar-source.sha256)
python3 -B checks/package.py
```

The archive contains the sources, the paper, the proof map and the executable checks. The manifest and submission directory are distribution files. The Lean library and `Solution` contain the proofs. The separate `Challenge` contains statement placeholders.
