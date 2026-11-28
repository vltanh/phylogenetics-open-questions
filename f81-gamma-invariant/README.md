# Four taxa identify F81 with gamma rates and invariant sites

A quartet identifies its unrooted split, all five branch lengths, the equilibrium frequencies, the shape of a continuous gamma rate distribution and the fraction of invariant sites. The result includes star quartets, equal branch lengths and a zero invariant fraction. With a separate composition for invariant sites, that composition is identifiable whenever the class has positive mass.

For any larger tree, one full quartet marginal together with one fixed discordant state-pair probability for each taxon pair suffices. Positive finite pendant lengths and at least four states with positive variable-site frequency are assumed. The gamma rate scale is fixed. Two equilateral tripods with identical full pattern laws show that four taxa are necessary for a global guarantee.

[Draft paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Proof and verification

| File | Contents |
| --- | --- |
| [Quartet.lean](Quartet.lean) | Real-variable proof of the two rectangle identities' rigidity and recovery from seven quartet readings. |
| [Patterns.lean](Patterns.lean) | Reconstruction of partition weights, split, frequencies and metric parameters from the labeled quartet pattern law. Main theorem `F81.siteLaw_injective`. |
| [Model.lean](Model.lean) | Gamma density integral, path-union and partition-table checks, exact three-taxon moment collision. |
| [Invariant.lean](Invariant.lean) | Separate invariant composition and arbitrary-size distance-matrix recovery. Main theorems `F81.separateLaw_injective` and `F81.quartet_and_pairs`. |

The paper derives the marginalized model from independent equal-input edge transitions conditional on the shared site rate. It proves tree reconstruction from the recovered distances, identification of an F81 point against stationary GTR competitors with shared class frequencies, and strong consistency of near-maximum-likelihood fits in the equal-input family. These tree-metric, spectral and asymptotic arguments are in the paper.

## Build

Run from this directory with the toolchain in `lean-toolchain` (Lean 4.19.0). The manifest pins mathlib and its dependencies.

```sh
lake exe cache get
lake build
```

To rebuild the PDF, run `pdflatex paper.tex` twice from `paper/` using a standard TeX Live installation.
